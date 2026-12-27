import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s38781 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211583) (lf 118758396592166) (lf 57349)) (node (lf 87045020344130017658339344) (lf 10201022488) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 141300197744817) (lf 15033172026) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676963) (lf 16442982432) (lf 15906676963) (lf 15906676963))) (node (node (lf 10268778629) (lf 3441003) (lf 8781560010671462629438) (lf 10268778629)) (node (lf 11208532105) (lf 1116992771199516700) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 136352864600136) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833839) (lf 2007134) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1812127763) (lf 1080958477897957420) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 109962706092076) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1080981566769725526) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 855758701360300040) (lf 2039929) (lf 2039929))) (node (node (lf 84122774184073) (lf 15301640199) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307680295) (lf 981884780365168694) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586635) (lf 1130534357481406472) (lf 6107586635) (lf 6107586635)) (node (lf 3326223) (lf 87970996813846) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3211591) (lf 130853293113386) (lf 1597573)) (node (lf 1335331) (lf 123155503644696) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 123153758814266) (lf 6644359235) (lf 6644359235)) (node (lf 16577781959) (lf 1130512369127571492) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887580933094851559428) (lf 3375481) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 90068884478223274941366282) (lf 15033171996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270277) (lf 126458199326806) (lf 14564270277) (lf 14564270277)) (node (lf 202317723467824) (lf 1130514570432561222) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 29139004465171) (lf 1080963975187660854) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124835161333678124) (lf 1026915281496997932) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232641470535) (lf 119855224012890) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007229) (lf 82472767504396) (lf 2007229) (lf 2007229))) (node (node (lf 32437539397651) (lf 1106046) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161174) (lf 9150449851752004452406) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690034767) (lf 1130494775867523092) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244315) (lf 87971265249306) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3162451) (lf 118760007204926) (lf 2483134469)) (node (lf 55528894275619) (lf 1008889886529028120) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495683) (lf 119859653066816) (lf 13490495683) (lf 13490495683)) (node (lf 1974501) (lf 1130500274902138922) (lf 1974501) (lf 1974501))) (node (node (lf 1302667) (lf 3539327) (lf 1302667) (lf 1302667)) (node (lf 1351104630041640972) (lf 125352782102556) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13624713357) (lf 136354475212896) (lf 13624713357) (lf 13624713357)) (node (lf 2056439) (lf 138004682096734) (lf 2056439) (lf 2056439))) (node (node (lf 84022336846697872777953286) (lf 12885426183) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686353) (lf 900818886352912436) (lf 16174686353) (lf 16174686353)) (node (lf 1108003719927611542) (lf 1117019159881777254) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3187075) (lf 7453340366678639755276) (lf 3187075) (lf 3187075))) (node (node (lf 1946378253) (lf 1080987063388209159) (lf 1946378253) (lf 1946378253)) (node (lf 35738356244527) (lf 8043744286519220420662) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510338081) (lf 16442900502) (lf 6510338081) (lf 6510338081)) (node (lf 3227943) (lf 7453232291282698944544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3277151) (lf 130855440597066) (lf 73735)) (node (lf 125906229436549) (lf 963864884028997660) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 8855464081656258527296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177901) (lf 134701986218032) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473609) (lf 98959536390155) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486540) (lf 7379517379178834346028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989319) (lf 16644030584) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 7231862342004387381256) (lf 8121147495) (lf 8121147495))) (node (node (lf 1253401) (lf 109960491778120) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 125356405981236) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 1130496974085505032) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211529) (lf 96766955749396) (lf 3211529) (lf 3211529))) (node (node (lf 10805829787) (lf 83571339657240) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372719) (lf 12885426234) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806339) (lf 1130494776270176282) (lf 6778806339) (lf 6778806339)) (node (lf 3309873) (lf 118758262374436) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548869) (lf 3350935) (lf 7453376409769309945894) (lf 548869)) (node (lf 123705863954585) (lf 83571339903000) (lf 123705863954585) (lf 123705863954585)) (node (lf 869299194305052832) (lf 16107044922) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9003074083391570215076) (lf 1130514567882424352) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13490135177) (lf 3285391) (lf 7969885260326791331908) (lf 13490135177)) (node (lf 1368201) (lf 7114014748) (lf 1368201) (lf 1368201)) (node (lf 44535120453641) (lf 9150566955237920948296) (lf 44535120453641) (lf 44535120453641)) (node (lf 110620845065368920025317422) (lf 1130511271360757822) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403094675) (lf 12080701492) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 117659287601196) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 1008926170412744794) (lf 6107586579) (lf 6107586579)) (node (lf 25233924184) (lf 7453367386077380771848) (lf 25233924184) (lf 25233924184))) (node (node (lf 119307280507017) (lf 15436144742) (lf 119307280507017) (lf 119307280507017)) (node (lf 65424633159703) (lf 100062672142390) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 7453277321781414592534) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3342663) (lf 111062486171696) (lf 1204363)) (node (lf 6644129827) (lf 131951596797976) (lf 6644129827) (lf 6644129827)) (node (lf 14161584323) (lf 1080990361923141690) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1130534359360454692) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11610988677) (lf 3473785) (lf 11610988677) (lf 11610988677)) (node (lf 783720904639398026) (lf 16107044892) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972888033719779464) (lf 14362329174) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1153054011731837104) (lf 1130534361642156102) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10182728842672787832836) (lf 109955995090951) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11216124835161333661712) (lf 1035922480751755308) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038939215151126) (lf 9150612004428334268512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 7010456379322219577356) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 1008923973335646294) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576050203) (lf 900819988146356278) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 16845537300) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 7453232287984164061210) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 111063828348996) (lf 4630814725)) (node (lf 55528894275589) (lf 8855464059666025971736) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543813) (lf 12885770304) (lf 15369543813) (lf 15369543813)) (node (lf 2040049) (lf 1130511270018580522) (lf 2040049) (lf 2040049))) (node (node (lf 1433735) (lf 819738704125280280) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 8456585244) (lf 97318390292621) (lf 97318390292621)) (node (lf 13557596300) (lf 131956697071716) (lf 13557596300) (lf 13557596300)) (node (lf 2056419) (lf 7453115184498247565320) (lf 2056419) (lf 2056419))) (node (node (lf 100615582834835) (lf 963875882433953856) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691421747) (lf 1080962874132086836) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 1117024657439916144) (lf 53332287348761) (lf 53332287348761)) (node (lf 3252619) (lf 82473304375316) (lf 3252619) (lf 3252619))) (node (node (lf 1946329101) (lf 131948912394247) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956087) (lf 8265123229802647207990) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288929) (lf 1130511268676403222) (lf 6510288929) (lf 6510288929)) (node (lf 3162411) (lf 10738073632) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3375461) (lf 14496284760) (lf 1122439)) (node (lf 56628540203047) (lf 819754091852234780) (lf 56628540203047) (lf 56628540203047)) (node (lf 118210990497987) (lf 1035933475868033088) (lf 118210990497987) (lf 118210990497987)) (node (lf 1957999) (lf 138000521216048) (lf 1957999) (lf 1957999))) (node (node (lf 5436219409) (lf 109955994845191) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 864785690750566444) (lf 3288719403) (lf 3288719403)) (node (lf 16040714443) (lf 8855419057754612645974) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 7969759126551875895304) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768329) (lf 109959619084299) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 136351522422836) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930377) (lf 16845438984) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 111060607123476) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 9150359763266782461976) (lf 12819095707) (lf 12819095707)) (node (lf 105565935550622) (lf 1035933474257109050) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181459523) (lf 16845586458) (lf 7181459523) (lf 7181459523)) (node (lf 3473717) (lf 7453367401470543560740) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3473729) (lf 972868784883367974) (lf 286739)) (node (lf 123708011454617) (lf 864774698452910104) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231053472) (lf 1008923970718318650) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 65428391780391) (lf 1130534359092019232) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 352267) (lf 3408241) (lf 972886377069412422) (lf 352267)) (node (lf 1450121) (lf 105560230330396) (lf 1450121) (lf 1450121)) (node (lf 48933166948361) (lf 1035937873914544200) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317645164718) (lf 138001460740158) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013723795) (lf 98964502642695) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1026940568922259546) (lf 14430134419) (lf 14430134419)) (node (lf 2056411) (lf 7969885227341442498568) (lf 2056411) (lf 2056411))) (node (node (lf 119307817394313) (lf 16107233392) (lf 119307817394313) (lf 119307817394313)) (node (lf 11437512780695877238806) (lf 7379562420672666271798) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 137453652033690) (lf 16442818572) (lf 137453652033690) (lf 137453652033690)) (node (lf 3277079) (lf 10066984982) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597603) (lf 3293515) (lf 7453340386469849055280) (lf 1597603)) (node (lf 15235063971) (lf 8265105198911463276568) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 8456585274) (lf 15235342531) (lf 15235342531)) (node (lf 15504023753) (lf 16845684774) (lf 15504023753) (lf 15504023753))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 95668988559498) (lf 1026940568519524380) (lf 95668988559498) (lf 95668988559498)) (node (lf 12175256455500754599946) (lf 14630600794) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 134704670638160) (lf 811059) (lf 811059))) (node (node (lf 810731505810817156) (lf 119852807700487) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132504104607919) (lf 1080958477025542188) (lf 132504104607919) (lf 132504104607919)) (node (lf 135804250415303) (lf 1080987063388291168) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018097) (lf 7453223273088327909388) (lf 17249018097) (lf 17249018097))) (node (node (lf 119857371897994) (lf 117656804900950) (lf 119857371897994) (lf 119857371897994)) (node (lf 1414164371814563866) (lf 119858981978166) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364418591) (lf 1103500665894404116) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178789) (lf 111061009776666) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3227993) (lf 111063962566726) (lf 13221568645)) (node (lf 12148056227) (lf 1116976278525526040) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 8486466149786613104704) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076604459) (lf 1130522265135022122) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 963853892201398296) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 810742494819418156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 131956831289446) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 7453160220494521352200) (lf 1859763) (lf 1859763))) (node (node (lf 118209782161559) (lf 13422362631) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959873587) (lf 8486367063997741006900) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1103464381204840456) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326211) (lf 7453178241490100633620) (lf 3326211) (lf 3326211))) (node (node (lf 4228128799) (lf 136348771008632) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705591) (lf 1008906380545622070) (lf 69823216705591) (lf 69823216705591)) (node (lf 17181712600) (lf 134700241387542) (lf 17181712600) (lf 17181712600)) (node (lf 3309867) (lf 7453376406470775062560) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3539301) (lf 8781532989073698357310) (lf 1122313)) (node (lf 10847144912193109417990) (lf 1116991671687872540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127008023044291) (lf 1116998269160849472) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929839) (lf 16443277380) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715081) (lf 1138716) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 1008900880973905964) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 8855446079352376918102) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 108860778528776) (lf 7986667575) (lf 7986667575))) (node (node (lf 48930482233365) (lf 14362435670) (lf 48930482233365) (lf 48930482233365)) (node (lf 99517816152213) (lf 9150593965840568942644) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905540248) (lf 1130512367248523272) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260685) (lf 130851816718356) (lf 3260685) (lf 3260685))) (node (node (lf 35736342749209) (lf 819738698957897752) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 105561572507706) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1130514567479771162) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 7453250308979743342630) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 108863060230186) (lf 1106053)) (node (lf 1008911880453079192) (lf 7896107267041817853976) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5033730115) (lf 119853881704506) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 16443015204) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1400971) (lf 3359091) (lf 972888576495386698) (lf 1400971)) (node (lf 58827831877675) (lf 109958276907036) (lf 58827831877675) (lf 58827831877675)) (node (lf 110514274869385) (lf 1080973870188331080) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 138001863278660) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 900819985864507403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 11543756844) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 8855473103149164445786) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 8781623031379431981064) (lf 2105589) (lf 2105589))) (node (node (lf 972865490711134344) (lf 16644104312) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642742935) (lf 8265006136212335362102) (lf 105015642742935) (lf 105015642742935)) (node (lf 745501) (lf 1130514566540247052) (lf 745501) (lf 745501)) (node (lf 3424537) (lf 7305766419586253045782) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3244369) (lf 972874282844225584) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 963853891597418520) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715075) (lf 8486403099391829803072) (lf 55530236715075) (lf 55530236715075)) (node (lf 1974503) (lf 137999850012710) (lf 1974503) (lf 1974503))) (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 123152416636956) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698537163) (lf 125359358771296) (lf 14698537163) (lf 14698537163)) (node (lf 2056437) (lf 134704670687320) (lf 2056437) (lf 2056437))) (node (node (lf 98966046916740) (lf 9329000506) (lf 98966046916740) (lf 98966046916740)) (node (lf 132504104607917) (lf 100067638165556) (lf 132504104607917) (lf 132504104607917)) (node (lf 972895731106496662) (lf 125352782151780) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17248952513) (lf 111060070252556) (lf 17248952513) (lf 17248952513))) (node (node (lf 18143888236557) (lf 119856096428122) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058221) (lf 12214681654) (lf 12685058221) (lf 12685058221)) (node (lf 105785658223678075989245982) (lf 1130493676490096662) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309861) (lf 130852219371546) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3195229) (lf 130855172161606) (lf 11074183301)) (node (lf 12148056197) (lf 819749693805658140) (lf 12148056197) (lf 12148056197)) (node (lf 56630151012419) (lf 981890280339488832) (lf 56630151012419) (lf 56630151012419)) (node (lf 1630363545428901930) (lf 16845766704) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 2214731789) (lf 1080947482513244184) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 8855247897879028072492) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 16643981418) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 87970057289736) (lf 2007269) (lf 2007269))) (node (node (lf 7895918115861830975622) (lf 1026930675263766600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12148170915) (lf 900818889976905780) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210438467608) (lf 1103472077786349576) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3514795) (lf 90169885884436) (lf 3514795) (lf 3514795))) (node (node (lf 6375596059) (lf 864774695634042904) (lf 6375596059) (lf 6375596059)) (node (lf 96111964126363120197550110) (lf 100064014712886) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140752589619360) (lf 137998776385558) (lf 140752589619360) (lf 140752589619360)) (node (lf 3522861) (lf 7453232293481722200100) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9740205138888510980100) (lf 3457383) (lf 891817186132803646) (lf 9740205138888510980100)) (node (lf 15503646887) (lf 900819985864507420) (lf 15503646887) (lf 15503646887)) (node (lf 8486466154191170060422) (lf 125357748158536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574799) (lf 16845979722) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 981879282806915079) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 7379562415175108132908) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540187664) (lf 9150621006130030886998) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577781975) (lf 9127575560) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573011789929414664) (lf 15033171975) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098977826827436180) (lf 1080962875072053300) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454455960) (lf 137997836746760) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211535) (lf 909808493958610964) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293661) (lf 8412535036313332006936) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926222913568) (lf 1117002666804314170) (lf 175926222913568) (lf 175926222913568)) (node (lf 55531981545509) (lf 1130493677161185312) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440955) (lf 107763280150566) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3244351) (lf 11140841510) (lf 90117)) (node (lf 87046200935750735069642768) (lf 963853888912834584) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197744801) (lf 15301640250) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789637) (lf 16845635616) (lf 15369789637) (lf 15369789637))) (node (node (lf 13490004101) (lf 3457387) (lf 972881979022901310) (lf 13490004101)) (node (lf 1368229) (lf 100064014286876) (lf 1368229) (lf 1368229)) (node (lf 48933166964805) (lf 13422805064) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324303) (lf 2056286) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3422773267) (lf 1116987274916986924) (lf 3422773267) (lf 3422773267)) (node (lf 16040468655) (lf 8486403088396713525292) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 1117010363788755030) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 7969849198544423469064) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307280507029) (lf 15301927012) (lf 119307280507029) (lf 119307280507029)) (node (lf 30239992635415) (lf 1008906378532044854) (lf 30239992635415) (lf 30239992635415)) (node (lf 6107586587) (lf 1130485979237498892) (lf 6107586587) (lf 6107586587)) (node (lf 3178773) (lf 7453223278585886048278) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3227975) (lf 8781505956480817807402) (lf 1204359)) (node (lf 2617548835) (lf 125354526933016) (lf 2617548835) (lf 2617548835)) (node (lf 5570650179) (lf 125351439925306) (lf 5570650179) (lf 5570650179)) (node (lf 15503777959) (lf 1130514568150859812) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532267570048622602) (lf 15301640220) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502109321) (lf 14362165334) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194289) (lf 138001997496390) (lf 16175194289) (lf 16175194289))) (node (node (lf 29139004497941) (lf 1116992772206690358) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 1035922479409578028) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 47834326425623) (lf 9150666044325327929434) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941693) (lf 7453160222693544607756) (lf 1941693) (lf 1941693))) (node (node (lf 50031738724379) (lf 1032203) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986125593821334) (lf 109963377180726) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701915) (lf 1130496974890811412) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277083) (lf 7010483408616565243930) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3195219) (lf 12751454270) (lf 4630618117)) (node (lf 29140078338053) (lf 8855446045267516456984) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543875) (lf 123158187999296) (lf 15369543875) (lf 15369543875)) (node (lf 2040037) (lf 16443064362) (lf 2040037) (lf 2040037))) (node (node (lf 1433739) (lf 100064618266635) (lf 1433739) (lf 1433739)) (node (lf 1351106279510409228) (lf 126450951569436) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15906463885) (lf 15033417824) (lf 15906463885) (lf 15906463885)) (node (lf 2023651) (lf 6051162634893771505672) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 12886007872) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607889) (lf 12080070708) (lf 132504104607889) (lf 132504104607889)) (node (lf 1777753) (lf 1117024657037197418) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8781505939988143390732) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 1117015860944044039) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823350956091) (lf 8486466144289054965814) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 16845553686) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 104464342564896) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3318163) (lf 14496235600) (lf 188423)) (node (lf 8412526040113556504708) (lf 94565113888796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 1026926276613275712) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941733) (lf 138000521101360) (lf 1941733) (lf 1941733))) (node (node (lf 5435957257) (lf 100059182235655) (lf 5435957257) (lf 5435957257)) (node (lf 8707709974640019669132) (lf 100067101294636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731143) (lf 8265123247394833252438) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 91268592222216) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619768341) (lf 1080973870792310856) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 126455917625396) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709622509721) (lf 1103478674856214536) (lf 123709622509721) (lf 123709622509721)) (node (lf 3227913) (lf 104463537258516) (lf 3227913) (lf 3227913))) (node (node (lf 10805829783) (lf 94568200896536) (lf 10805829783) (lf 10805829783)) (node (lf 106115691372703) (lf 981890277923356730) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 1130496975293464602) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 130852890460196) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286727) (lf 3375425) (lf 7969885243834116915238) (lf 286727)) (node (lf 123708011454623) (lf 7379562404179991855128) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027620231151792) (lf 16643981370) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892455) (lf 137999447359520) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3309935) (lf 972885277557784644) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 136347495383068) (lf 11879620745) (lf 11879620745)) (node (lf 48933166964745) (lf 981894678385999944) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361578709332299202606) (lf 1130512370872401982) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013707411) (lf 12080021515) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 119858310889516) (lf 12819226791) (lf 12819226791)) (node (lf 12470404365078690807826) (lf 8855446081551400173658) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130777) (lf 7969876220142187741192) (lf 16712130777) (lf 16712130777))) (node (node (lf 88520954912905) (lf 15435874315) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437260579116744491030) (lf 1080963973643714614) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 50033349713947) (lf 1130494775330652172) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 104463671476246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335435) (lf 3162443) (lf 11811815472) (lf 1335435)) (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 126452293746746) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 1130496976098770982) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774698310208405636) (lf 3506553) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 783720904639398026) (lf 16643981340) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 123159932829786) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 138002265931850) (lf 974947) (lf 974947))) (node (node (lf 10182836931262867980292) (lf 109955995090955) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879702701) (lf 1080958476085968940) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 1026943868799320160) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1720444884563640414) (lf 7453178237092054122508) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590831888008332066826) (lf 1008923970718318603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32439015923739) (lf 9150485880549023481910) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451415) (lf 1130507970007253012) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211553) (lf 7453250302382673575962) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 13153992772) (lf 9463472261)) (node (lf 10773132750418740527108) (lf 1026904286380720152) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026930679425286276) (lf 131954281152576) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1974473) (lf 1130512369530224682) (lf 1974473) (lf 1974473))) (node (node (lf 1695879) (lf 10201653272) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 131949851967516) (lf 103915460059301) (lf 103915460059301)) (node (lf 15839346828) (lf 136354743648356) (lf 15839346828) (lf 15839346828)) (node (lf 2056403) (lf 81372987424776) (lf 2056403) (lf 2056403))) (node (node (lf 118207768879251) (lf 105560230330375) (lf 118207768879251) (lf 118207768879251)) (node (lf 3959857203) (lf 98964502691892) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 1103458883646619656) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 7305586274501646270484) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 131950724382826) (lf 1302559) (lf 1302559)) (node (lf 69823350956079) (lf 8486484158687564480566) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510223393) (lf 1103490770423824406) (lf 6510223393) (lf 6510223393)) (node (lf 3195179) (lf 118757993938976) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3391845) (lf 130856380121176) (lf 1237127)) (node (lf 10846928735012479320070) (lf 98959939239964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118211393167559) (lf 1080969471202246720) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856929895) (lf 1130534360165761072) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9731940489) (lf 229383) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 900814488306401324) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 9150566962934502342742) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 96766150443016) (lf 8523800631) (lf 8523800631))) (node (node (lf 48930482233367) (lf 14362001415) (lf 48930482233367) (lf 48930482233367)) (node (lf 169328347742228) (lf 12080627764) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709622395033) (lf 1130507969201946632) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178765) (lf 9932767252) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 6715425574329711493144) (lf 12819095703) (lf 12819095703)) (node (lf 105565935485086) (lf 105560230330426) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504023779) (lf 1130507970409906202) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 7453376408669798318116) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 972868785286086694) (lf 548883)) (node (lf 123708011454609) (lf 8855301930079440338968) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620096835744) (lf 117656200593466) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 61029808136231) (lf 1130494776941264932) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 3441009) (lf 972888576092667978) (lf 614411)) (node (lf 96768164659336) (lf 1116998268757737500) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852041) (lf 1080973869248757832) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957436039342) (lf 1130534361105285182) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 14161207443) (lf 864791188308672523) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 11543593004) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 9150612001129799385178) (lf 14698569923) (lf 14698569923)) (node (lf 2105595) (lf 8781541966586139164680) (lf 2105595) (lf 2105595))) (node (node (lf 720660063086346376) (lf 16107044875) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11437512784544503480342) (lf 105565330604086) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 137453651968154) (lf 16845471756) (lf 137453651968154) (lf 137453651968154)) (node (lf 3293463) (lf 118757322850326) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 8781505959779352690736) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 8412679151501408124952) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 131949851967546) (lf 14161633475) (lf 14161633475)) (node (lf 1892581) (lf 1130507971215212582) (lf 1892581) (lf 1892581))) (node (node (lf 385055) (lf 3416479) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 1035947767908483100) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063694858) (lf 131956025983066) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 679987) (lf 138003205521488) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 119855827861562) (lf 83572884127876) (lf 83572884127876)) (node (lf 12953460909) (lf 1116987274044571692) (lf 12953460909) (lf 12953460909)) (node (lf 119311441649815) (lf 1080987064327864416) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018081) (lf 91268860657676) (lf 17249018081) (lf 17249018081))) (node (node (lf 119857170497674) (lf 1008926172627337306) (lf 119857170497674) (lf 119857170497674)) (node (lf 1414162721943142426) (lf 123157516910646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 1130534358286712852) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 10335420442) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 13288210502) (lf 10000375941)) (node (lf 125906229436579) (lf 83571340296216) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630151028807) (lf 963875880487796800) (lf 56630151028807) (lf 56630151028807)) (node (lf 58830516477995) (lf 138000118562858) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7600842271574581133446) (lf 1026904287253135384) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511117) (lf 7379508371979579588652) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465227) (lf 136354877866086) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7969669054559328321544) (lf 1728691) (lf 1728691))) (node (node (lf 118209782145171) (lf 13422878792) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691405347) (lf 109963242962996) (lf 3691405347) (lf 3691405347)) (node (lf 53332287234073) (lf 1130485978969063432) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 87970862596116) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 774702701744455704) (lf 6375612447) (lf 6375612447)) (node (lf 69823216705583) (lf 1026920779055136822) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101264032) (lf 137998776270870) (lf 15101264032) (lf 15101264032)) (node (lf 3391789) (lf 909815091028377632) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852274697) (lf 3359079) (lf 7453376422963449479230) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 98964502642716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 117661166649416) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574823) (lf 16443293766) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11879456905) (lf 136348502523932) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 94565114003500) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192777) (lf 9150593984532266614870) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130791) (lf 111059801817096) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945329673) (lf 14630469639) (lf 48929945329673) (lf 48929945329673)) (node (lf 103915996881045) (lf 1008905281033994292) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570648) (lf 1103492968507588616) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3293453) (lf 7453340371076686266388) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293663) (lf 7084369463003828371480) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 13422362682) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 137999044706330) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 96768163708966) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 111062083518506) (lf 1138821)) (node (lf 1008911880453079184) (lf 8265042148516679974936) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5570601027) (lf 1080983764853276730) (lf 5570601027) (lf 5570601027)) (node (lf 15504007367) (lf 16845668388) (lf 15504007367) (lf 15504007367))) (node (node (lf 1663115) (lf 3391859) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 1117002666804314140) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564270279) (lf 119861129461846) (lf 14564270279) (lf 14564270279)) (node (lf 62129856716849) (lf 1103500669115629636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 12214919222) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 981879283881033772) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775721031) (lf 1035947769519194202) (lf 52232775721031) (lf 52232775721031)) (node (lf 2105581) (lf 81373255860236) (lf 2105581) (lf 2105581))) (node (node (lf 972865490711117960) (lf 16643981323) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135802505322647) (lf 8412580088802280210486) (lf 135802505322647) (lf 135802505322647)) (node (lf 794653) (lf 137998105182220) (lf 794653) (lf 794653)) (node (lf 3490073) (lf 7453340372176197894166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483101701) (lf 3260753) (lf 108864402407486) (lf 2483101701)) (node (lf 1351717) (lf 8265123213309972791320) (lf 1351717) (lf 1351717)) (node (lf 55530236715013) (lf 900825485704495168) (lf 55530236715013) (lf 55530236715013)) (node (lf 2040039) (lf 1130522264866586662) (lf 2040039) (lf 2040039))) (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 123153758814236) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 126458870415456) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 138003205570648) (lf 2007267) (lf 2007267))) (node (node (lf 98966248267908) (lf 131950724382778) (lf 98966248267908) (lf 98966248267908)) (node (lf 132503030833297) (lf 8264961099116549947444) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108004270019068054) (lf 1080990361923174502) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17248821441) (lf 9395896332) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214830107) (lf 119855828156506) (lf 2214830107) (lf 2214830107)) (node (lf 105565801316524) (lf 131953610063926) (lf 105565801316524) (lf 105565801316524)) (node (lf 1843297) (lf 1130494776001740822) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 8781505947684724785178) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13556645962) (lf 13221666949)) (node (lf 15369412773) (lf 94561892663324) (lf 15369412773) (lf 15369412773)) (node (lf 56630687883331) (lf 1008911876761583680) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630361895557480490) (lf 1130507971886301232) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288473613) (lf 1116976279532273688) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 810742499382820908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302214727) (lf 1032298) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 7453205256490795139080) (lf 2007221) (lf 2007221))) (node (node (lf 7896026202252887867526) (lf 1026930675532202056) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 103972048137830297584074776) (lf 1130493675550572552) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3547567) (lf 91269397528596) (lf 3547567) (lf 3547567))) (node (node (lf 4228112407) (lf 10200776728) (lf 4228112407) (lf 4228112407)) (node (lf 96114251527134608856825886) (lf 1080963974583681078) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1859683) (lf 1130534358420930582) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 108862657576996) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205143286557491204) (lf 3539303) (lf 909831583702794302) (lf 9740205143286557491204)) (node (lf 127005875298467) (lf 12214255644) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489772093574) (lf 126457259802696) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574767) (lf 2007120) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 981879286095626284) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 105564659515436) (lf 7449600047) (lf 7449600047)) (node (lf 12396716473473078771728) (lf 1035945570495938646) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781943) (lf 130851011411976) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573015638421454856) (lf 15033491552) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9002857884217955877012) (lf 900819985864540214) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1794139) (lf 1103500665089097736) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 909808494898135060) (lf 3244303) (lf 3244303))) (node (node (lf 35736342700049) (lf 819738702179123224) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691421873) (lf 109959619084346) (lf 106115691421873) (lf 106115691421873)) (node (lf 195719848542276) (lf 1130494776672829472) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473723) (lf 108862791794726) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 130853024677926) (lf 155653)) (node (lf 87046201075363972919787536) (lf 981868287690752024) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557105825) (lf 15435874362) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676933) (lf 1130507970812559392) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268844169) (lf 3539307) (lf 104459913527358) (lf 10268844169)) (node (lf 11879637129) (lf 105557411708956) (lf 11879637129) (lf 11879637129)) (node (lf 40136939708425) (lf 8265105225299742343240) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324271) (lf 16443621486) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5570256915) (lf 900818886352863239) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 900814490588217388) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 8412724223781565628506) (lf 5839151123) (lf 5839151123)) (node (lf 25233924214) (lf 855758702299824136) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954929289) (lf 15301640203) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638307581975) (lf 1026920777309962294) (lf 34638307581975) (lf 34638307581975)) (node (lf 6107521051) (lf 1130488178260787212) (lf 6107521051) (lf 6107521051)) (node (lf 3195157) (lf 91269531746326) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3260743) (lf 972870984309342250) (lf 1335431)) (node (lf 2885984291) (lf 126454038577176) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 125352782102586) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 137999715794980) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9887652997286160605194) (lf 3424633) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 90068884532267569981440010) (lf 15435874332) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490495625) (lf 131955757547606) (lf 13490495625) (lf 13490495625)) (node (lf 16175177905) (lf 1103500669249847366) (lf 16175177905) (lf 16175177905))) (node (node (lf 29139004465157) (lf 100064014286859) (lf 29139004465157) (lf 29139004465157)) (node (lf 91882494649641645491191824) (lf 8855473077860397006892) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65427317907527) (lf 1080983765792981082) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153058959936815292) (lf 6272586616372495335436) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 50031738740763) (lf 1138814) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989974220062870) (lf 8043681236124437119030) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 69825498701911) (lf 1130500273425743892) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293467) (lf 7453205266386399789082) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483200005) (lf 3277139) (lf 130854635290686) (lf 2483200005)) (node (lf 55528894341157) (lf 9150593950447406153752) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369576645) (lf 125357211287616) (lf 15369576645) (lf 15369576645)) (node (lf 1876169) (lf 16845717546) (lf 1876169) (lf 1876169))) (node (node (lf 1695883) (lf 83572212072472) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 1080990361923141660) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906414733) (lf 126459138850916) (lf 15906414733) (lf 15906414733)) (node (lf 2023635) (lf 6272523563778688778248) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 12885426187) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 8855301943827497320592) (lf 1008905279020417076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287348809) (lf 131949851967594) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847))) (node (node (lf 2214830101) (lf 1117015861950873696) (lf 2214830101) (lf 2214830101)) (node (lf 35738356211759) (lf 9150548930943806783542) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690018337) (lf 1130507970141470742) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 108862389141536) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3342687) (lf 770128) (lf 319495)) (node (lf 1368103) (lf 1080958476085461020) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1035933474525855808) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676909) (lf 1103500667773452336) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 3892543495) (lf 3288604689) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 819749697295401004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 8412697199984778100822) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 109959619084295) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856932) (lf 12080463924) (lf 169328347856932) (lf 169328347856932)) (node (lf 119311441666201) (lf 1130500272620437512) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260681) (lf 107762072190996) (lf 3260681) (lf 3260681))) (node (node (lf 12819112095) (lf 7895981166252251250712) (lf 12819112095) (lf 12819112095)) (node (lf 864796144030826654) (lf 1008911876090232890) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024067) (lf 1130500273828397082) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 7453340379872779288612) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155659) (lf 3408193) (lf 7969903258232626429990) (lf 155659)) (node (lf 106113677861009) (lf 105563317338136) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231151776) (lf 1032250) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 61029808365607) (lf 1103500666699710496) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 106507) (lf 3342703) (lf 909835981749305414) (lf 106507)) (node (lf 1450149) (lf 8456192028) (lf 1450149) (lf 1450149)) (node (lf 48933703852101) (lf 1035937872572366920) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957436235982) (lf 1130514569895690302) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14161191059) (lf 12080734260) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 9150593986731289870426) (lf 14698602707) (lf 14698602707)) (node (lf 17249018073) (lf 882780300064096264) (lf 17249018073) (lf 17249018073))) (node (node (lf 119307817394325) (lf 868359) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437512784544503578662) (lf 1116992771199549494) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 1130496974353940492) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 108861718052886) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335443) (lf 3195211) (lf 118759067680816) (lf 1335443)) (node (lf 11476967587) (lf 10201579544) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 131948912394298) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 1130500274633703462) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 139271) (lf 3539321) (lf 139271) (lf 139271)) (node (lf 95669055742090) (lf 1032220) (lf 95669055742090) (lf 95669055742090)) (node (lf 58829979639883) (lf 125358956118106) (lf 58829979639883) (lf 58829979639883)) (node (lf 974899) (lf 138002266046538) (lf 974899) (lf 974899))) (node (node (lf 99516071190675) (lf 475143) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460911) (lf 94566456573996) (lf 12953460911) (lf 12953460911)) (node (lf 119311441748167) (lf 8855473106447699329120) (lf 119311441748167) (lf 119311441748167)) (node (lf 1720444884563640382) (lf 87970325725196) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 85232590957989897410068490) (lf 1080981567373705302) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814629418) (lf 900819989488533558) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451407) (lf 1103492969312894996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244321) (lf 7453277323980437848090) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 118760409858116) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 1035911484293300248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 2040009) (lf 1130514568553513002) (lf 2040009) (lf 2040009))) (node (node (lf 1433759) (lf 10200743947) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 136347898544156) (lf 95119232770189) (lf 95119232770189)) (node (lf 129755929673868) (lf 15301853284) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056371) (lf 7453151213295266594824) (lf 2056371) (lf 2056371))) (node (node (lf 100615985504407) (lf 1116998270033264704) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187619) (lf 7379562419573154644020) (lf 3557187619) (lf 3557187619)) (node (lf 48934106505241) (lf 1130480481410842632) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293443) (lf 84672327663636) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 136348770959466) (lf 2214846491) (lf 2214846491)) (node (lf 69823350956063) (lf 981884782781349942) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332287299617) (lf 1130512368188047382) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 7453340377673756033056) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3424613) (lf 7305793463174249873470) (lf 1368199)) (node (lf 10847144907794593103878) (lf 864790088797028380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007486189767) (lf 105561572851776) (lf 127007486189767) (lf 127007486189767)) (node (lf 69826572574827) (lf 16443228222) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10805715085) (lf 1105948) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 11543199788) (lf 4228259887) (lf 4228259887)) (node (lf 130855776895174) (lf 981902374967394390) (lf 130855776895174) (lf 130855776895174)) (node (lf 7986798679) (lf 104462731952136) (lf 7986798679) (lf 7986798679))) (node (node (lf 48929945346057) (lf 14362402902) (lf 48929945346057) (lf 48929945346057)) (node (lf 103915996995749) (lf 963869284760207412) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930329) (lf 1103489669972656136) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195149) (lf 118757188632596) (lf 3195149) (lf 3195149))) (node (node (lf 855771900802187414) (lf 810731499703140376) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 864796144030826654) (lf 1080969471201902650) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 1130511268944838682) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 8781541981979301953572) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 7453277332776530870314) (lf 548899)) (node (lf 864779649745617040) (lf 864774699795087384) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1597507) (lf 1008926169741606970) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 1130496975964553252) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155211) (lf 3457393) (lf 111056983294026) (lf 1155211)) (node (lf 1400875) (lf 105561572507676) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 1117002666804592712) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080995317645164718) (lf 1103490773510832196) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12013756563) (lf 900819985864507399) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 131952938975276) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1026940570264436826) (lf 14698569875) (lf 14698569875)) (node (lf 2056429) (lf 972852292208951304) (lf 2056429) (lf 2056429))) (node (node (lf 972865490711134356) (lf 16107266160) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841255) (lf 7896071254737473241142) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020317460381850) (lf 1130507969470382092) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326231) (lf 10067099670) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1089541) (lf 3178833) (lf 7969885249331675054128) (lf 1089541)) (node (lf 12013887651) (lf 963853890255241240) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 136347898544186) (lf 15235375299) (lf 15235375299)) (node (lf 16712081639) (lf 1130512369261789222) (lf 16712081639) (lf 16712081639))) (node (node (lf 81605370723245044590002182) (lf 3359103) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131685) (lf 119853881704476) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 136354072559706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 16845094992) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 98966248267922) (lf 119856096297018) (lf 98966248267922) (lf 98966248267922)) (node (lf 11879686289) (lf 7084369478396991160372) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 1117015861346893920) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249018049) (lf 7453232280287582666764) (lf 17249018049) (lf 17249018049))) (node (node (lf 981871590588432522) (lf 1035947770123173978) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953559221) (lf 125356540198966) (lf 12953559221) (lf 12953559221)) (node (lf 105785658228184424664121374) (lf 1130488178931875862) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227941) (lf 118757591285786) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 118760544075846) (lf 11074117765)) (node (lf 12148121765) (lf 9150666008041444212760) (lf 12148121765) (lf 12148121765)) (node (lf 56630687899719) (lf 8855401031261475225664) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630363545429098570) (lf 1130534359763107882) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187857) (lf 1035911486239457304) (lf 1187857) (lf 1187857)) (node (lf 130304007577741) (lf 98967589650476) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465223) (lf 15436071014) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 84671522357256) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782210711) (lf 963880277192015879) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840787) (lf 8486403092794760036404) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769369) (lf 1130488177992351752) (lf 66526963769369) (lf 66526963769369)) (node (lf 3449251) (lf 7010483405318030360596) (lf 3449251) (lf 3449251))) (node (node (lf 2080595991) (lf 810731499300290584) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672815) (lf 8855473083357955145782) (lf 69823216672815) (lf 69823216672815)) (node (lf 140752589619360) (lf 1103500666028621846) (lf 140752589619360) (lf 140752589619360)) (node (lf 3440941) (lf 909815091967901728) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9739988966106397196292) (lf 3408231) (lf 891817185193279550) (lf 9739988966106397196292)) (node (lf 12282290339) (lf 100059450884124) (lf 12282290339) (lf 12282290339)) (node (lf 7896134315035445444742) (lf 119860189937736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856897103) (lf 16845946950) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 11879587985) (lf 900814492802809900) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 1080958476085575724) (lf 7449468971) (lf 7449468971)) (node (lf 53331750363153) (lf 1008923972731666518) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130775) (lf 9127460872) (lf 16712130775) (lf 16712130775))) (node (node (lf 48930482233353) (lf 14630838362) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098981675319574692) (lf 8855473082258443518004) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1117012018962432152) (lf 1130514566271811592) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3326221) (lf 8781505944386189901844) (lf 3326221) (lf 3326221))) (node (node (lf 35736342732825) (lf 100065759117336) (lf 35736342732825) (lf 35736342732825)) (node (lf 175926223028272) (lf 981894675969933370) (lf 175926223028272) (lf 175926223028272)) (node (lf 1035953273856082082) (lf 137999044821018) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 7453277330577507614758) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 11409162282) (lf 1204357)) (node (lf 8265006124671624741008) (lf 117657945423896) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5033746499) (lf 119855223881786) (lf 5033746499) (lf 5033746499)) (node (lf 16040911047) (lf 1130507971080994852) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3424627) (lf 1155085) (lf 1155085)) (node (lf 58827831861283) (lf 14362001436) (lf 58827831861283) (lf 58827831861283)) (node (lf 119310502125705) (lf 123159664394326) (lf 119310502125705) (lf 119310502125705)) (node (lf 202317723713616) (lf 138001863393348) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 15944596496403) (lf 12214255627) (lf 15944596496403) (lf 15944596496403)) (node (lf 62126769446929) (lf 1026915280154820652) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775720983) (lf 1080983764853407834) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105533) (lf 7010429357724455305228) (lf 2105533) (lf 2105533))) (node (node (lf 1269787) (lf 16644137080) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 8486367065097252634678) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 191321466421276) (lf 1130485979774369812) (lf 191321466421276) (lf 191321466421276)) (node (lf 3162395) (lf 909809593470238742) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3293521) (lf 111063425695806) (lf 4630585349)) (node (lf 29140078338083) (lf 981868288764755992) (lf 29140078338083) (lf 29140078338083)) (node (lf 1459205866317692932) (lf 900825487046672448) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1892553) (lf 137999850127398) (lf 1892553) (lf 1892553))) (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458404) (lf 1080989262411497500) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981897982089117834) (lf 15033253984) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 1103512765085892696) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 136348770959418) (lf 1237015) (lf 1237015)) (node (lf 12953460881) (lf 8412535051706494795828) (lf 12953460881) (lf 12953460881)) (node (lf 9076770979996205891734) (lf 1117019159479009382) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1157561459784024256) (lf 118756651761676) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 15944730714125) (lf 119856096591962) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 6510338137) (lf 1130496975025029142) (lf 6510338137) (lf 6510338137)) (node (lf 3162407) (lf 7453376403172240179226) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3162463) (lf 118760812511306) (lf 13221798021)) (node (lf 125906229502117) (lf 864785690750451740) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 1008911878103760960) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177957) (lf 1130512369932877872) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 83571944439832) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 819749694074175532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6375989323) (lf 136355548954736) (lf 6375989323) (lf 6375989323)) (node (lf 2023543) (lf 6272631650169745866760) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551489900678) (lf 1035937874518523976) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282388643) (lf 119858847760436) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987383320) (lf 1103473177297993736) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3383707) (lf 7453232284685629177876) (lf 3383707) (lf 3383707))) (node (node (lf 6375596055) (lf 83569997479960) (lf 6375596055) (lf 6375596055)) (node (lf 96114251527134608588390430) (lf 1116992771602710582) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 1130491477735243802) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 111061680865316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205143287027277830) (lf 3359083) (lf 7969903271426765963326) (lf 9740205143287027277830)) (node (lf 8486322024707295297670) (lf 1026920777309929500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 13422641224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324327) (lf 2056272) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8412580083304722071596) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298454544) (lf 1080981565830152278) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577650871) (lf 7231979435594699227144) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573015638421438472) (lf 15033171979) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1098981675319459988) (lf 12214288438) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6376087627) (lf 1130522262853320712) (lf 6376087627) (lf 6376087627)) (node (lf 3260687) (lf 8781559987581718446100) (lf 3260687) (lf 3260687))) (node (node (lf 53328528744465) (lf 819738703521300504) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691421857) (lf 14362001466) (lf 106115691421857) (lf 106115691421857)) (node (lf 195719848542244) (lf 1130496975696117792) (lf 195719848542244) (lf 195719848542244)) (node (lf 3522875) (lf 111061815083046) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 8781505954281794551846) (lf 286725)) (node (lf 106113677910169) (lf 1116976278525132824) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197630113) (lf 868410) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369543845) (lf 1130512368859136032) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490069641) (lf 3244399) (lf 8781623061066245931070) (lf 13490069641)) (node (lf 1450151) (lf 475164) (lf 1450151) (lf 1450151)) (node (lf 48933703852103) (lf 8486466154184659615816) (lf 48933703852103) (lf 48933703852103)) (node (lf 69826438291503) (lf 16846274670) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 12080021511) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 900814491930394668) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 8486511200076538052698) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161176) (lf 8781505937789120135176) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 119307817394327) (lf 15435874311) (lf 119307817394327) (lf 119307817394327)) (node (lf 65425170161703) (lf 1035927976698921014) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909905947) (lf 1130491476795719692) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 96767089967126) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3293511) (lf 108863462883376) (lf 1597575)) (node (lf 2886000675) (lf 10201415704) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 126450951569466) (lf 13624713411) (lf 13624713411)) (node (lf 127008828350631) (lf 137999715909668) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (node (lf 96218878664867) (lf 868380) (lf 96218878664867) (lf 96218878664867)) (node (lf 14564270217) (lf 136353804124246) (lf 14564270217) (lf 14564270217)) (node (lf 17248952497) (lf 138001997611078) (lf 17248952497) (lf 17248952497))) (node (node (lf 83417800140907063963435012) (lf 105557411708939) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333678096) (lf 9150620983040286703660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641372183) (lf 1117012562812010586) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975227967) (lf 84671790792716) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50031738707987) (lf 981902375571374166) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653868811560468630) (lf 8486403093894271664182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701903) (lf 16442884116) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326235) (lf 91269800181786) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630683653) (lf 3342675) (lf 108864805060676) (lf 4630683653)) (node (lf 55528357404677) (lf 1008889887871205400) (lf 55528357404677) (lf 55528357404677)) (node (lf 13490495621) (lf 126456722931776) (lf 13490495621) (lf 13490495621)) (node (lf 16712081609) (lf 1130507971483648042) (lf 16712081609) (lf 16712081609))) (node (node (lf 1302663) (lf 810731504870522904) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 131948912394268) (lf 103915728511147) (lf 103915728511147)) (node (lf 15839346884) (lf 15301689444) (lf 15839346884) (lf 15839346884)) (node (lf 2023603) (lf 76974940848136) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 12886040640) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 98963160514612) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 136347898544234) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 7453376395475658784780) (lf 3227907) (lf 3227907))) (node (node (lf 2214830093) (lf 126450951569415) (lf 2214830093) (lf 2214830093)) (node (lf 35738356211743) (lf 963870384271835190) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332689952801) (lf 1103489670912180246) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 111061412429856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3514795) (lf 15972810832) (lf 581639)) (node (lf 56628540137507) (lf 94566456066076) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768159698950) (lf 8855473088855513284672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1941677) (lf 1130522265537675312) (lf 1941677) (lf 1941677))) (node (node (lf 5436088337) (lf 105557411463175) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 819749698637578284) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 981902373625217110) (lf 13893198023) (lf 13893198023)) (node (lf 8523800679) (lf 7969741112153366380552) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945346069) (lf 109960223506504) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347856916) (lf 131953475846196) (lf 169328347856916) (lf 169328347856916)) (node (lf 136903762043033) (lf 16442785800) (lf 136903762043033) (lf 136903762043033)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 774702705905336344) (lf 10671579287) (lf 10671579287)) (node (lf 105565935550638) (lf 1026926274868150330) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913024035) (lf 16442933274) (lf 6913024035) (lf 6913024035)) (node (lf 3424565) (lf 8781505953182282924068) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286731) (lf 3440961) (lf 909818390502785062) (lf 286731)) (node (lf 123705863905425) (lf 7896071238244798824472) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933595480224) (lf 981902372551442490) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 56631493189671) (lf 137999447474208) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 221195) (lf 3375473) (lf 909835982688829510) (lf 221195)) (node (lf 1351817) (lf 12885426204) (lf 1351817) (lf 1351817)) (node (lf 44535120437257) (lf 8855473093253559795784) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436235950) (lf 138001460625470) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10403111059) (lf 1116991672695062580) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 125355869110316) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1008926171754922074) (lf 14430134467) (lf 14430134467)) (node (lf 1153058410315284696) (lf 7453376393276635529224) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 119307280490633) (lf 868363) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512784544503578646) (lf 100064014319670) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 137453652033738) (lf 1130500272888872972) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227927) (lf 111060741341206) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597587) (lf 3244363) (lf 130853695766576) (lf 1597587)) (node (lf 12013838499) (lf 8043744270026546003992) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 136347495776314) (lf 14161600707) (lf 14161600707)) (node (lf 16175128805) (lf 16443031590) (lf 16175128805) (lf 16175128805))) (node (node (lf 253969) (lf 3187075) (lf 253969) (lf 253969)) (node (lf 94569476931722) (lf 981902372551442460) (lf 94569476931722) (lf 94569476931722)) (node (lf 58829979607107) (lf 126458467762266) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 1130534361910591562) (lf 811091) (lf 811091))) (node (node (lf 99516071190661) (lf 475147) (lf 99516071190661) (lf 99516071190661)) (node (lf 16174686383) (lf 9150666019036560490540) (lf 16174686383) (lf 16174686383)) (node (lf 119311441748119) (lf 1035951068054077536) (lf 119311441748119) (lf 119311441748119)) (node (lf 1720444884563509310) (lf 7010483400919983849484) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 86871821664394) (lf 1117010364392734806) (lf 86871821664394) (lf 86871821664394)) (node (lf 1414164371814629402) (lf 117659958689846) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364418639) (lf 137998642053140) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277089) (lf 108861986488346) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 130855037943876) (lf 11074084997)) (node (lf 10773348927598900822020) (lf 1080947480969691160) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 56629748359235) (lf 12885934144) (lf 56629748359235) (lf 56629748359235)) (node (lf 1117024664420122824) (lf 138000118448170) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1695903) (lf 10201686040) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 6715425585324827770924) (lf 130303739125901) (lf 130303739125901)) (node (lf 15839297676) (lf 15435907174) (lf 15839297676) (lf 15839297676)) (node (lf 1859795) (lf 82472499068936) (lf 1859795) (lf 1859795))) (node (node (lf 118208171548823) (lf 105561572507659) (lf 118208171548823) (lf 118208171548823)) (node (lf 3557187603) (lf 105565196386356) (lf 3557187603) (lf 3557187603)) (node (lf 66526426882073) (lf 1130484879457419272) (lf 66526426882073) (lf 66526426882073)) (node (lf 3318163) (lf 7010456383720266088468) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 1117024658312331376) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 1008906379203444790) (lf 34638576148511) (lf 34638576148511)) (node (lf 141302345441441) (lf 1130514567211335702) (lf 141302345441441) (lf 141302345441441)) (node (lf 3260715) (lf 7969849211738563002400) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 3457381) (lf 882809985938522174) (lf 1630343)) (node (lf 10847144912192639614982) (lf 12080021532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023060679) (lf 1080969472141819968) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929871) (lf 16845881406) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456909) (lf 229387) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 981879282807029804) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 8412724221582542372950) (lf 62127843434569) (lf 62127843434569)) (node (lf 7986798647) (lf 107761266884616) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143619751945) (lf 14362001419) (lf 18143619751945) (lf 18143619751945)) (node (lf 103915996995733) (lf 8412697181293080428596) (lf 103915996995733) (lf 103915996995733)) (node (lf 1117015867454570696) (lf 1103490769484300296) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3244301) (lf 9932881940) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 98966247473176) (lf 1318945) (lf 1318945)) (node (lf 105015575691422) (lf 1116998268757737530) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789603) (lf 1130512368456482842) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 93469628776486) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 104465013653546) (lf 77978150488493595035746308)) (node (lf 1008894837821472912) (lf 109961363914776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4765294659) (lf 1035947767908483130) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 1130500274499485732) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 3482023) (lf 1071967769371213898) (lf 1269899)) (node (lf 58827026571307) (lf 13422362652) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490512069) (lf 109959619362888) (lf 13490512069) (lf 13490512069)) (node (lf 131407076245678) (lf 134703328395332) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14161240211) (lf 900819990092513334) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605713) (lf 136350985551916) (lf 35737416605713) (lf 35737416605713)) (node (lf 981902380672499858) (lf 1035947768177016922) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056381) (lf 972852292611670024) (lf 2056381) (lf 2056381))) (node (node (lf 972861642219094152) (lf 16643981319) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841239) (lf 8043645207327418089526) (lf 105015642841239) (lf 105015642841239)) (node (lf 794715) (lf 1130512367516958732) (lf 794715) (lf 794715)) (node (lf 3408153) (lf 130851950936086) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3211601) (lf 909823888060923952) (lf 872488965)) (node (lf 15235113123) (lf 8855401009271242670104) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 16175128777) (lf 1130514568285077542) (lf 16175128777) (lf 16175128777))) (node (node (lf 1187979) (lf 3383707) (lf 1187979) (lf 1187979)) (node (lf 26941055131661) (lf 119855223881756) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198019) (lf 14630764634) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 138004682096720) (lf 2023669) (lf 2023669))) (node (node (lf 810731505810817156) (lf 126452897726522) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174686381) (lf 7379517383576880857140) (lf 16174686381) (lf 16174686381)) (node (lf 1108004270019068102) (lf 9150621013826612281444) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17248952545) (lf 108861046964236) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143888236565) (lf 119853881704455) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 126456051843126) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424395685918) (lf 1130491477466808342) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260709) (lf 10335535130) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3178845) (lf 13288325190) (lf 13221601413)) (node (lf 15369347237) (lf 1116976278928293912) (lf 15369347237) (lf 15369347237)) (node (lf 47834057990211) (lf 981890278997311552) (lf 47834057990211) (lf 47834057990211)) (node (lf 1630363545429098538) (lf 16443113520) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1140957193) (lf 83572212711448) (lf 1140957193) (lf 1140957193)) (node (lf 103915460010125) (lf 8486313016404165951532) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 16107044970) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 7453178234893030866952) (lf 2040053) (lf 2040053))) (node (node (lf 6715326495144419672198) (lf 1008916274136809479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405043) (lf 9150485879449511854132) (lf 12282405043) (lf 12282405043)) (node (lf 66526426767385) (lf 1130491476527284232) (lf 66526426767385) (lf 66526426767385)) (node (lf 3482023) (lf 7453205263087864905748) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 83566776254488) (lf 4228112411) (lf 4228112411)) (node (lf 69823216672799) (lf 1035927978309894198) (lf 69823216672799) (lf 69823216672799)) (node (lf 17181712544) (lf 1130522263792844822) (lf 17181712544) (lf 17181712544)) (node (lf 3457325) (lf 91270471270436) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760533807327459983364) (lf 3424615) (lf 7969885257028256448574) (lf 79791760533807327459983364)) (node (lf 12282355879) (lf 864791188308672540) (lf 12282355879) (lf 12282355879)) (node (lf 8486430125394151096454) (lf 123158724870216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897071) (lf 16443326538) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 792721505079361672) (lf 11543085063) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228243495) (lf 94566456180780) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 1026938371241181270) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130743) (lf 118756383326216) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573015638421454868) (lf 14630871130) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1098981675319574676) (lf 1035926878798266420) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9150593986187843141784) (lf 134699301863432) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162383) (lf 7453376399873705295892) (lf 3162383) (lf 3162383))) (node (node (lf 53328528777241) (lf 7896026202248525037592) (lf 53328528777241) (lf 53328528777241)) (node (lf 175926223028256) (lf 1035937872303685690) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 1130534358689366042) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 104464745218086) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 118758665027626) (lf 1335429)) (node (lf 1008911880453030032) (lf 119856968712216) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5570617411) (lf 123152416636986) (lf 5570617411) (lf 5570617411)) (node (lf 16040911015) (lf 1130511269615927332) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 3252619) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90067113590792198824411146) (lf 14630469660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512009) (lf 125358687682646) (lf 13490512009) (lf 13490512009)) (node (lf 202317723713584) (lf 1130534361507938372) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 29138736029715) (lf 963870384875814966) (lf 29138736029715) (lf 29138736029715)) (node (lf 11215908654132681342992) (lf 9150611975841031946284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 1117012562409242714) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007277) (lf 7453151215494289850380) (lf 2007277) (lf 2007277))) (node (node (lf 32437673631771) (lf 1032199) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107989974220161190) (lf 864791191127326774) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690034775) (lf 1130491477332590612) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195163) (lf 909809594409762838) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 12751339582) (lf 1409392645)) (node (lf 55528357404707) (lf 8486511163792654336024) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953940559313576148996) (lf 117660629778496) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175112393) (lf 1130534359494672422) (lf 16175112393) (lf 16175112393))) (node (node (lf 1695889) (lf 3506559) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458380) (lf 1117018059967332380) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15906463941) (lf 131956428636256) (lf 15906463941) (lf 15906463941)) (node (lf 2007219) (lf 1130534362850115672) (lf 2007219) (lf 2007219))) (node (node (lf 47832447000599) (lf 900825483422728199) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174817457) (lf 8855256909476329340980) (lf 16174817457) (lf 16174817457)) (node (lf 1108004270018969750) (lf 9150666050922397696102) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3162371) (lf 130851279847436) (lf 3162371) (lf 3162371))) (node (node (lf 1946378261) (lf 1026943867054456839) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244535) (lf 12214845494) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510338129) (lf 1130500273559961622) (lf 6510338129) (lf 6510338129)) (node (lf 3211559) (lf 91270202834976) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3211615) (lf 13556760650) (lf 1105927)) (node (lf 125905692565637) (lf 11543085084) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 1026926275271098432) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974509) (lf 1130514568956166192) (lf 1974509) (lf 1974509))) (node (node (lf 2214731785) (lf 98959536390151) (lf 2214731785) (lf 2214731785)) (node (lf 8707655931444491223180) (lf 7084369473998944649260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449731147) (lf 16107159664) (lf 7449731147) (lf 7449731147)) (node (lf 8523817079) (lf 90169080578056) (lf 8523817079) (lf 8523817079))) (node (node (lf 7896026205551422750854) (lf 109960223342664) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 123157382692916) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 1130494775062216712) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178761) (lf 93468420816916) (lf 3178761) (lf 3178761))) (node (node (lf 6375858207) (lf 1080947480969052184) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 900825483422728250) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 1130493676758532122) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 11006509092) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9731907717) (lf 3391851) (lf 909831584642318398) (lf 9731907717)) (node (lf 11879637157) (lf 1080963973643681820) (lf 11879637157) (lf 11879637157)) (node (lf 1646665) (lf 131954818023496) (lf 1646665) (lf 1646665)) (node (lf 61030076833871) (lf 16443441240) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5570207763) (lf 94567328989228) (lf 5570207763) (lf 5570207763)) (node (lf 11879702695) (lf 864785694911365164) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 7305766411889671651336) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88520954929301) (lf 15033524320) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499191) (lf 963870381587251254) (lf 1499191) (lf 1499191)) (node (lf 6376087579) (lf 137997836861448) (lf 6376087579) (lf 6376087579)) (node (lf 3293455) (lf 84672461881366) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293657) (lf 864774695634288664) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691323553) (lf 14630469690) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603336999258325028) (lf 1130500274231050272) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162431) (lf 11140726822) (lf 3162431) (lf 3162431)))))))
set_option maxRecDepth 524288 in
private def p38781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2448e986c10d9218b417787150e261aa48ec91d10f7a1f043a087490fb61dec8ed869b1d4637cc75a84e303b202d28edcd3b18520a6419151d981220bbc71c8de11c7a136434d81d91a7630a405a82990efe1f8419151d380ca019c71a4e99834a3782056cb311d0e396407480ad0096025417791d31d6a3a647278e39060e475e13691d584420ac28e9ce83015a0bbc74c8e3123a3089c1364e9981d2039405880ad0f8a1d3c4138e7508fe118423284170a36382c74c90c31d65473e32885890965473614c8c28a3971c5c38986cd0d820e8c20983e6a38f10742938466a387184c230519580ca09ac8a082211c820c1c158518b80a2022a0dac09703692cc6185918b03960fbc1cc81cb228e469a592cb2516622caa8c5ce872386462c1709149061646540f283eb07de0e6472c8d9307e2471c8e4c4d909ca3ad2598c67d1661465618587170e26104c1f383eb06fe0e640f48e590122370c1449194a38f024415b80db001547168728ea6a387462c17091491c8947063c78140a37f139472951bd81f204048b48de2a37737bc8728df0a37301d40028140864b0c9405a51b7813e0c7c3b691b591621f728d9d1ad016946a68d480b4a363227c3c74c6798de31ac33e8c66a35f149c6e151ad8f1e46ae44f877aa32b35a403182ef01c2380c6f4919502d204048d4c77d21a605028c5c28323150c963bf83250fc31d3c3f051a7a34a37d40ee8db4a34b07540ec8dd8a3470024230400b85de1c4418f913f0fb6002c03180670e8236f46e687c921ca0a843288dcea327023c0488de2a31b03a40708d78a3170c2c04a918b00da3a1c8c983eb07de0fc41cc918d01a6451c8d18e451b8639646f482f503aa023c2688063227e03a473e51a39cb2467e8cf8e1aa3430254898519f856a39128cec8af0f15464e70d91931cb145b6031916ca337018c01d80df02d2466603a9139816a44e43af51939d0e0c2c04a918b1c8a07940f581cb056a464c07280e91c15465e2938146a3270bd404891930fb61d043bb91959b863a0c03184e50169464e17a83230d3639f28c8c8890f45463e1f383ef03ca104a8c6c7170e2602ec07691269c3f387c6ad84851c41462e11982b0a313182c2335187a1be0c7a8c2c2eb00ca02d489f877b07e21d241f387c106fe09aa8acd1590f79460e0ea8140a3030c7c86f826aa2ff22bc3de517d91621e7a170c7170e2a0b841728099060e45e28bdc2e522f308b41585177915e207a8bac8b10ef145ce0f2830107fe0faa8b8c7a9040545ae080806322d544ae36686c100d601b41d1912aa2df1d043af8074a2db040405a916b8eee1de43bd87410e8a1d243d4879f0f1e080c0d5859f028545a60f49122a2cf01540555165820e055a8b1c26b22c31e448afc8890f8545760a0807522b71e2c8acc8af0ebd455e10081270f5645564588784a2a722dc44c5149813245228a8c74f0f89453e8728540a29b22e443fc8b310fd452e3e280b50e9e1dfa0dac7110369452618382aca28f1c448a2c0970361450e04b81b4a283089c13541b5821e06d289fc31f227b02d489dc7db227322bc3bb51378e2203a418f87db0e821ddc05a84d309aa44b289ac31f0fb61d043bb80b5225e3b02899c28d082544c602980aaa25f1c4427084dd225b3aa48728eaea257031c06483eea25302ec05e83ee912b22f434f87578eae2252893c41307d51d7636f875d0e59449612d90e2a2471c44853c09703690fa636f90a687cf0fa406683e68fe70c3c34b80cf07d51d6e3ad87f2a20344043fa5121a2121d763ae88b4a23f05441d1511d8dc21c0a88dc6df0e5d43ee87d87f4a2331c1c88bc367222b228c3f2c8b30fc9444e36d91128eab22943aa880f07e91d763ae88a10e0d444e1ab8376a2231bdc44e510f8dbe1c1a886c22f0065442e3ae880aa2131bac39751078eba202c1fb510587ee0e3c40587ed916e1fb23f3c7e707ee1d544075103916a440645b87e2a1ff0d241b350fd827e0e3a44ec7350e1f1b5c387479b913a1ad23acc7590f3543ee45b88a0a1f31d543f8838e909322dc42450f7a1e61b5287ac8a70fcd0cc61a1833101a543ce016802f0be943c618e81fb07f143be18282aa8a131424876c43d002e205c457873ea1d71cac34e90e9916a22dc44750e7813208b4165c30705550aa611682cb0551439604d84e7085a12f2871c6db076a0dd2870c1070261437e3de90dd915e1f6a3ffc8af0ffd436e1db8724a1b302fc0678216a1af01bc23b86f908e9435603480f10316022a869c8890f21434603784e7219f11dc866c61b0c421b52118c0c5019600ca117c22f04621b5229cc6f90a7201bc2738476a19701bc2738474a19303c40f181850429145e0868516a18f134c27d50c581e2078c0c28216a18703c403481910946022a860c18d0af12176457885ca17f05fc85ec1070265087e05c80c70435086610f80bb043142ee07a8344a17313dc40f90b7915e20d285ac3030d2914fe29f86c50a7142ce6ba85891afd098639d872484a7143c28886d30d7a0dd41308253006542c618482aca15f1c142fe90ad914621ae459886aa1571b4c3628279074542a636f862d0cd2429e382872d1142429645b88b4a14732fc2a38ca4a1431b9438346718cde19c405a46a186321a8284fc351077e0eb284ec233060a09f284dc3190579) (ReplayFast.packedGroup 6 0x28a8f6c0cf07dd479e38890e51d45476e07280e11aad319e6328c670ce631b28e6c36523574454382518b83d2451a89ec1cf03aa377267ec7cb236a0c8a3a2cb31015a472c0f291471bd23a1c59880ad2396162c1838e450ca21d1426f80931cb20bbc38a87130d5239f4074869b19f9449e15a8d88a1ab013486a5117807201d269cc1d5228e37824dbd1170e09162e36686c103ca0e8c1f740ad96623a1c056858b136e39d43098e309a6338dc3098ea08b17162c3a2476d91621db268fd13d0645221e0748e388e8b2cc4718458b9d0e2cc40f581b5015a162c306888723261c443a290e51cf11d167438613044e019472c82ef1a3e34c415087c90f961d043a287db0f7e45041bf83e707e20c8434d8ea29a633a1c309867f0cd619f472c87150e261c443548ea31a4a30cc07481a52309347e74386131cb20bbc38a8713056a388414786a91d46463426c869b19fa19f414c8c3299fb089c03287111a3a30b469c81a50e8202d43ed877b064e1d241f887c107ce30a61bf91408c1b1c446f08df10c2643946f7458b910e07ac0da80ad1cb22cc474387150e261c44328858b1bc2184c6f78df50c1a1aa468e8d450b56168c67e8d310a661742306c69b1be5162e74388871662162c3288c291c79162e74388870ca207ac0da9193015a39641de860d224e162c15a85851a3d34e63bb87c9016a06941524d1f8e2234843398d1d0c92190468f8d110bfa446c308d0a510d1162e3068611044e019432882ef0e2e1c5438882a10f921f2c3a087450fb61efc8a0837f07ce0fc41908673165a348461882dd04ae162c1d5823b1a7217f48a9c6b522a621a2893ce87110e1944614c5890e2232c2443c1eb036a464c0568e871cb20bbc59887111c56378c03286131c9643948938e4d1ca6137c0ec8589016a1ddc3bc877b0e821d143a487db105a1f04443826b06fe0f9c1f88327138f19cc3358d20910f1c443098e4b21ca393426f89c6815b07ac0da8e871cb20bbc5988711015a439444389b71c56394c6f18e4d09ca024c89380651ca6076461480b5227e1dec1f8874907ce1f041bf8270a24f03a47274c299ca616240ec809300ca0acc61480b501aa038406d8d6123b23632614c09300ca1de43bd87450e9220b43e0826d138f005425849b781320c1c1568c29093e0b840f5806b0e2e1c54389804b01d60a3c04582dd030a0c1c893488783d602b40da8e871cb20bbc5988887138e194474c8de1136e38f274cc09100ca089c8e882a1164b1efc58dc8b10f9526de7438b311cb202b40f58887138e194426f829501220bbc38b87150e2207642c489b716360b74147918d016a1dec3a48e310f8247424e3c09103d61c4487281b51be238dc75681d9044e13945929184910f024438890e5036a0bbc443869b0636271c6f88e371d5a076403291d109ca452a69dd1ab0f81271e38886511d6a271c0328e99136d271e26f8eb50122271c3a487c123a238e24e3c77b016a07646f94887836a0bbc69d84df0ca21a2444387490f82271c71e89c980ca47424e3c711139218e44e3918b1a2d272638889c91a3a462e8e88e998b12378269dc0910e2243940da82ef1be238dc756806523a213940ec87c10e921dec05a8b2581d23aaa056c1eb036a3a1c72c8b310e2a1c4c36486c10c5a02b45928e990d5234ea74cc2ef0e221a6c8c5831b0532345c04891d31c723a8c6f991d109c647b43e04d3ba39a34ea592c0ad1662474c36086c90c5a07ac0da8e871cb20bbc38a8713164a37848e887bd0e821f6c3548df301d21a6c8ed4b258e2e1c540568295164a0b740488b3123a61b04364862d1d0e396417787130e221aa474c869b231638e4751822723a2138c14787bf231a1d148c287cb034a0a84594c66d1a352c9659886c10d9218b474387150e261aa45918b290cda2c92056cb3123a63a1c72c82ef015a30a47158e4b1ac2138c07091e71b1a47948f751f5816a02848f9c777115e1daa8f3c0ad166230a46b08e4b23ce47962448e4e9853026418382ad23ca0b82056c0ad03d601ac38b87131852026418382ad05620fac170801f01d6022c0c28412a3e3036c15d8322a3b3025402580aaa31730ac3368c269d331c448f84c299d0e392c27181eb036a464c0568b3123a61b04364862d00d6396417787150e261c443548e4f01d21a6c68c8c29191e3a642438481017a39447248189231502b659886c10d9218b40f581b51d0e396438a87130e2202b4170914923b2378c3548e4f0d3647c668c8c2903462b128f7c037234601e4136875f002a1d0440f8460a3b307ac0da80ad16623a1c72c91d901d2036c6cd40ad88fe2cc40f581b51cb23a1c05691e7231a47628f6c749034a47a28f5c8290ea702d43a98780a3471ef43e287410e9e1d7c41391a2a3cf2cc48f291d30d821b2431681eb036a3a1c8f38e58a3d31dec05a51e78e2a1c4c35491e2a3cb025418382ad059a0a4a8f1d18d05de1c448c98de31c96393c6b084e30d36346461481a523bf02d43bb877b0e821d243af88232347468c03c40ad812a2cc436086c90c5a07ac0da8e871cb21c543898089015a476435491df19a1478644f88229d3307ac0da83eb07de0fc41bf83270fb61d043bb87bd016a09c474c51df83d601ac36586c10d36393c18384a7056214dc0168158a3bb1f144318826a3b3)) (q (ReplayFast.packedGroup 6 0xcdc3498bdb1c2219ac3388d3b9a7609c2947cb8f243a2b9c14c8dfca51b078406780cd0e52499c708528b924e07a40f081cb01820184388920d1c0a037c0b48d9d80ea1d7c457878b1b394a263518e10a50f1c445e683c317014a1670490e51c0d4a0e3c88daaa5031ca41ee527f816a0f7493ec77d24f7222440252799bfa0b146fc4dab83960304030871102d236760a080f90365249e6d5819d036207840f481b500c21c5c3898db71b8a037c17b8d9d081e49d41f99231124e0f444a75231836a07846db81e91b8a0fcc6ec92770396033405a913f0eee0acc457921d0fb636f419382990d3248c45f8516fa2de1dda6cec1b51bb249dc0f48dc505ee07846db80df039601840668d83016a1ddc457875f2422367401c816f00e9360e048808d1b7a49ac6c152778e2213742708dcf21ca37326d5c1e103d2033406080610e220e149068e0501be05a403a875f115e1ddc3c58dab05e2391c907c2b1005a06ca6d5c1e903c238140b480df1d22072c0308711241e36ac07d81430a4e3a2c8728e8d0126137405a520f8182483a93ace5b070a36fa939d1b10f4145d600b80b522ea1d0a938c8630fa149be0f5839ea2f3385c720809922f149b69368df6858b08b4162526d8752395240dc89f103520a64048828a4d7025416482aca4d30c0c933c6a30d2547ce8f980b4a4cb1de405a50b7816a42dc27b5263816a13f485bd0b70eed463e01c806101be06dc03b918f024d498606f92131bf5497e72083a91cb5497604c923aa4b748f41fc4d93837248fc6c942c581320b14157524782ca491a92ccd390401495e443876ea4ab04040a0525387520a7a928c30107d5493e048829ea49b0f0c1fa524b91721fde45987f6a49322243e7524782de36da922c83f10121dd2921c09f24831f444318772a47f025407782d122cd48f6452880e8ea71d4c41f523b84660c14158523996ca48de5138123154d48d62428deca467218c3a65231836a033c349922f9bb21ca46ed51078a82061c29b47f5a20e1fd2452c8a7114922fe3bf80b490cf37ac0da8dc49097212c43388bea45b0d2c1b3518b8562391a86ec3f1231648b461847c98f92437418f5221a3162faa90bc065228209ac8ea8de2a3cb1f04135518ba3160efc1e88c6ca3172f641e18b9ea2170fd488587f483631b3436092171862462c0d892091bd206d491081e907d60e8c19f8279185a309c34791e48363485c0d88de8a45b0f245c4493984fe0e7a0d8cc310d9a1b040da83a1171206c49168bea836324e438887170e2606c28c5d217231637a40da8c310e2e1b34360871308160e845f58b89245b0f24737522b8d321a3a914c1eb0745485e8c59216a44f1ba42d2872ea42f485c737522586960d92911d1e71d19487604b921ca443482490fc1e907dd487615782ad005a0334891521b84420aba90cc6df0e09485e6f483bd242e0f441df8c6d0e2e1c4c909840ca42f06d41de9217078606d404b87170e221b34360871307422e7c0d8c40d03c206c290bc6cd0d820e845ec5215a34e104a909c1e1228d06d60f381b4a423025c907c7112415483604b8711007236ac905c1090365462e8c58de8a4130c3c18080aca3cb19cc74351bd86a20f441d751a781da468245ac8b7116a446a8c7c78511621d828c6c34b075e42ce3fa88b711421c12418cde30ca237c2190d0b31aa902c618887170e2602b4187918f22920c8418880ad061e1b34360837f074607ac1f583f1016213ac3f9c61d0d2d02c60da919322d2474c3f980b101d2393c90284e91c7237cc75a8eab1d46450420e85890f8a218c41884b0a2d30ba41758e2a8fe7474c0da831f0fbe227c3e087f322d245047185169a3a638ac1358223051e38523f9c31f0fbe227c3e0876323a6464c3f9914104d63584725800723ca01e23f9d1d31bc238d48b486990d2613443f9913ea2d338e426a8d1f0fe7076471e4321862202b418787170e261fcc1f8841303ca0fbc1bf827907321a3c34b869909d60a0c144918d06420ca43ef889f0e8e1e3c8cb82e922d1465e0318e531c9646f40ee9196a2d3018c187869709d613a40489203234e07748b48ea71afe389c75680f9044a00ec20e8016864346346de82e90642374c6e687df1b72354c2448067113e00ec3b180788fe70f9c13c87f28e8b138426e8744a40f03ac8ec51318176030489852058d2e18e434952038d1e1a5c34c84d1064948060788214a27b44f46da81cd1b6d47fe05a91750f95449e45787c89baf375c8938d8ca3fb05a403a51fb8e2239348728e4aa30b026418382ad05620acc1109184a39734ec8a05117913e1f026ebc2bb056e385269cc7ad110f227c3b1474f80ca445a3a4c6511c6d1d1671b90e51c691d0603180b5235a051a056cb311d0e396405687450e9238dc38890e51c6a138c6dd8063110e0bbc36686c10746472c1f381e50b160fc41838d391c56024405a87771c721d0434d87db064d1d260568e871cb20bbc59887110d9a1b04032912b0746472c894858b0186034418391fb21ca12f4010802f082a109c8b487491b9a37246de84e30c2647443e2874f104e118423f84850906354c6eb819101151d268c9871121ca01941778e451cea37a411384e30c26075413687c10e921dec73e80e9016947ee3a28e78a3f322dc3fa51f7884e133a8f7c08d0576) (q (ReplayFast.packedGroup 6 0x162c1f3837f0f220bac17882f91bfe37f47089149066e1a4a3c8c06102021e4470484dd011e072c8ae87c510c61dfc93080b48f23072c06780cd01821c4487284bd1c0e00c429382b1028e37f43c882f122be45028c5ce910b16383a492ce31027a1b3436083bd074e2494741516b8396033c066916b04e21f14431877f016a1a0c9028ec0a2d7033c066860b0cfa1a5c7604925870a4a1c17b813d0456033c06686c10d9645ac4928729078616ac6fb8b7f0d2e18742a049258456072c06680c100c224948cd85a9231602d43bd889f0f82485a8cdc925027a08ac0e580610e221b043658bc70a8243946f884dd231602d43a0877b0022227c8f2518b8456038c6f9516b877a04f411581ed250e364c1e181a31505364e080808f027a072c36086cb171e16b42d185ab0e822e0c5bf82090a76157c4f8807316f533d63889287172f0efc1e48c1c8ce31c445cb8c5907a22f8a314c67119ea38c4389862906fe0f9c38b81ef082605a406f81cb1d06364c70d8d8b0ec6227c3d682050b8e39f26c9c22b1bd2023c0b480df039601841628d931c8a45ac17880b509ae137427091e71cf1362e0308d8aa2df0ea41ec4e29910e1f7a338c3f10ce20dfc1f38cf49b5703340608221044e462a67ac1ef027a08ac0f6478b80c201f2338c16901be08ac0e580610c52378404792550f161e4445788890ebe1df433880b519ea384c6c5c03b00e933d606f80bb0182018403a8035006e362c91f80ab1c5a0b348b449ab806e33d2338c7451c7918a60b480df0456072c71486291bca26ac6ef82c50ce2378a4d5c16901be08ac0e580cf019a01841118d8723720be44318df70f8a36aa314c1cb1c5218a40b480df00c249543c588af0ebe26ac6c7803700e938a60b480df05d6361a4d5c06102d2072c92a879111121f0c3c588af0ebe037c06780cd1356361c03a82f9000e00ec6088dab84de3676305869699eb06e404f4c119caa0b1471449ab82d2072c06f867185e2361a314c06102d2072c31492550f1622bc3af879111121f0c0b480df0396033c06680611b0e01d417582f105f2001c01d917904de49ac30586971ca918a60b480df0456072c0668d8705d60bc46f2926b1bc508ae06680c10e2219c4115919b1c7908ae8ea81e1036a49746d586291c4208aa314c7110d821c4c3658091012637f472691fb21ca149c2a085d71c9e171c4d5422b9b56497411591d503c207a40da81cb00c236747238dfd01be05a431480b50ef645bc44f8005238118a692e8dfd019e033436087130d960bec72a86970c52175c72785411c96171c2938cf507a630428b7d1d503c249746fe816901be45ba6ced1d503c206d46ce924702d2367a6ced28b045647540f481cb00c23674002920d02820bcc8d94d9da51608ac8ea81cb018201843888d9ca51f01848cc528d85e60ba472d516f80c245ba6cfd2111b3d4a2e0f0927781be49860718e0a9b57497411591d503c207a40e580611d22383c72980df01220bcc93080b50ef6227c3c78daaa4c3033c060871124c23ab425e802f036508ae1158e82a4c3033c06684db09be3a9c760920f8c521a5a8fec6511d5908ae33880cd01821c44115919ba336483c715519b8ce2466c3a291d503c237ec0b481e91c6649840e5806101220bcc8cc519b807248446d047458e221d12115c22b1c431394493912e845747540f081e900c208ac40f88af0ebe466c01d8e2123fa3812710d19b007608ac40f88af0ebe49748ea81e100c238846fe91fd81be47f2918c2fb1ca938861158823113e1dec0f081cb012238828cdc22b1046227c3bd925d03c207a40e58e450506024470e8e2180c20bcc70180df0169387e1f9832684574754115919b0506033c060806100e21c4471190e5097a388420a84270a4e387c22f519ba3aa01840f4837f0456462492e919b1c89462606780cd018e03043888e8d21ca12f47458031082a149c8c4827ca33702448ea81e103960bcc8cd8e02845749740ce81b104561944722422b86fe475403092310456182c8e38e870c5239d2115c0cf019a031c13e8697045638a2918c09324ba47540f081e90396033c06692770d2e024c92e80610c16471c3148e8b1c0e48c472552779d26384472a923185e6466a6e4c0cf019a031c06080610e22439425e8dcd00621054213827d1b92182c905c48508c147560da8dc29b07171c27e4927819e0334489c61f0d2d19c60f081e9036a072c0668061124e19c46db8dc51bb2037c17b92771226360c05a877b113e1f0406680c1228209ac8ea8dbc922706d40f486711b8a0bdc0f08db701be249c36686c104ca0e9c0ce81b100c21c5c389840f1b7e0fcc48992308ce3078403886712416037c8ed8dfea417249c0f081b503960304388928b05ee361c92381692416367a8aec0cd0182450413591d51bf9361e03091b910c61f141358011000e4572338c92703c2072c06680c100c24a2c17b8d870ce2383c0b491b910c61f148a0826b23aa394a8dcc0610ece1e4c8dc4d87a5160bdc49381e10396033403080df01ae361c908926b1b3e37f40b280fb228245840a04671a5160bdc49381cb019e0334030867111121df43e1826b04e2003c30580b50d2e4a0e272912e8ce34a2c17b8927036a07a436686c104ca0e9c0ce81b103c2072c06780cd00c24a0c9468925251e) (ReplayFast.packedGroup 6 0x182c3c881e30456072c06080610e2236ac6ee80df1d3a44d41588031044212f449280931be144d68c98de3044e249274ec71109ba13848dd4dab9b26033c066860d0d2e182c3c881e303960184388808f1b5637fc930892509ba13849424dff819a0304110822722bd36ae06f808f0b16364c06780cd0c1a1a4c34c81cb00c248346ff8dab016a0fcc70dd13b064d37fe06780cd0d2e030426e84e11bca0fcc8e08221044e0ac48fd4de58c3a39726d5c22b0c1a3794047879103c619a406780cd0d2637fc6c981cb00c21d4c6d54de5a41a37926ffd2891bfd36ae06780cd0c1a1a4c34c8697241a187472e8e630b8e122427e4867875230522c5cd93019e033430686970c161e440f181eb0b16072c03088671c0a36ac748808f01be24946f6c71109ba138474690e51d15364e06780cd0c1a1a4c3c881eb0182364c17b82eb05e2391c5e48e5a9b27033c066860d0d261e440f580c11c660bcc1768e2b1c5a2f2619b82ac8c1b1e440f5860d0c5318a417c82fb1c6518a671f82f71d2518367438d930f2207ac11587110c1a38f47488df50c52394c1d48bc909be36662718c59a38a3ab25e4c6291ca6089c1158df5011e072c06780c100c21c4405a87790ef622c444f87cb10460a943288ead21ca12f47538415084e184c4d5d20b1d3918a61158df5011e072c06780cd018e03040308711056200c4110822d097a389c756803b09be249405a860b0c261ddc75388af1b1118366c9879103c607ac0e580610e2e1c4438984e50c1a103c31489ab011e02d43bd889f10462f246cc8dfb1c6638dc716872918b136666cc87130e2e07ac0f1840f019a03043888221044636ac15891790e5237f47268c5987e6162462c4d9989ca072c030808f016a1df444488610ef6227c3e08777115e1f6c389871703d6078c207892504d6184c1bf8e1b0e5236646f68e090b1233d270dc60b09ca072c06780cd018e03047468e8b1c8e396c2c482b1055a00c4159847d0646146433985b89b331ca46f683f31b3233d26f6c08f09ca1c4462c92051b33162472f49ab8e261c5c3c881eb03c6103c272822b039603340608de11bd637746f28de30e520fcc158894f04424812314c7130e2e1e440f581e30c1a103c272822b039602443148de11bd637746f2822707e64812306c4e51b2608ac0e580cf0182018438889ab036237846cc91931bc620c405a865121ca12f43bd860d1bde1054213889f1bda208c9054d998456072c06780cd018e030403082b124d600c41108d85011a00dc05a89250eee182c30988af1bde36263af91b8935713946c9879103c607ac0e580cd018e0304030808f016a1ddc3bd877d115e227c444875f10461f044308629179226ac6fd8e051c1237f493c87290b120ac46c585b9005a45740b0851906fe056a4d5c4e51b26072c030808f016a1dec44f88230c522f243be888910c21ddc457875f0ed61e440f580cd0182386c3948d890b123934156926b056626ac6cc4e1b811e03340608e47055a49ac15989ab1b2936266c981cb0b6a171c72780cd0e2249ac1628ab703ee06e46c58d889793033c06680c100c21c4425584bd0062105421382b11c9238ac70d91fa8c5313946c981cb00c2023c05a8779116220b43cf879103c607ac38886c90d8218a4872862d1791386e309920a9793030406787110f2207ac0f184e50396018404780b50ef222c43cf882d0c5212f420a90e50ef6227c4118bc91bf6382c703848923852f263c881e30e26175c38881eb09ca072c030808f016a1de4458879f105a18a48728777115e20d45e48729075230ac61085c723ce184c71c4bc99d1e3a2c2e3848909ed18a604784e503962f2470d8e8d0b1219443144e1b8e221ca41d4857f18392f263888bc91c0938563288c189b271e440f19276979338241d486510b123062492d14b04d91e462c58dc28c5312d400981bb0355162e36686c1027a38c4492858b077a0e141d392470c521e4406b83bd027a08ac0f68e8302020e1417b80cd018201846c983a9179209ac1108223056245e470a923f1b192f260e587110f8a1f04431889f0f26200c0a383dd0b4a16ac338820b17911e461c292470202023c17b83bd027a08ac0e5806103da3a0c70d822304d61f143e08863113e1dfc3c98803016a051c2d783dc8c5318a471889250b160e1409e86cd0d820ef41d3924705ee018407092870f223b0404782f7226a394c1d48b8f22d62e2289ac1cb019e0334060871105620ab401882b3097a44fc26f8eac8f23018417b838501c24a1c923808f0456072c06680c10f22364c89a872909ca49fa93ed27d016944d689a926d05660ab2943c0cf019a1a5c349860b0d32462e8c58270a48f0bdc11581cb019e03340608df5242e1ef43e088af113e1f6c40183dd0e5237dc3498699241a379407083269c3703346c983a922f239141628e1a9b271c446c98b808b17162c737520d819e0334933520585f2018407080b50eee1dec457889f0fb61f04193826d23cb1a64335860b18cd475615a8d9522ce38728e0c2eb019e033434b86930c161a64136918ba1be0c9a2c5c0cd027a18a42c58e02a2bf0ac46fe49258c5204f411580cd124a457c6f5858b1bb9457e066813d0c5224948c583f122be39ba8dcc47708fe01e28cdc8b31137226c35a515f9c6218a409e80cf019a)))) (q (q (ReplayFast.packedGroup 6 0x18471a8e4b01320c248eb4c3382020e143a04c2d8afe3a0a49bc613124908a68c4808f03ae0ea476082f523fa1c448728ea709c624dc73482291d6a1c4c38a869b0d5230cc33e8c2c926f1c4487291fd1d823a9c27182f500c202d43bb88af0ebe1dec44f88230f820a1c76082f51d4e138c00580610d921b0471e862d044e184c139893708c211941bf8385001214646ec807702c205728fec71121ca3a9c2448eb4a3bf0bf493551cf854a00440d451c981de133a4d5c0611d5226ac74f4e23806e028a6c4c061013248ec1588e37004a00c4110822d05f2388c05a803b0eee2494457860b1b1234c28e2c0612281470e44387cca38315fc2c28eaca37f0c9c86f9140a2bf134c030841d22bd46e6030915f891211823ded1410f7a468c74ec8af0c161f6c74e868e9c4f018491d82b11c7a08b417b822b1c4d44ae89583309d3b1a641934dc981320c2415880310e2213a425e458b8c162492192c0611c9a3aac04c923b0612038c15884891c6e08b417b8e23045702d401d8dc8801708ac00580e31be6002c071858b019e0334388915f03ca0c948f391b922d646fc74e8e911d5a3b041d48e149d3b46fc8dc800b01c60c948f3915f03ca1c448e08c19183a470c3948e9ca3870334067858b0016038c192916b1d6d47068af81e50016038c8df83a91d1d46fe2c5800b01c646ee92e8e4ea3730c9400580e323ce3aac2c4800b2313038c75a516ba41e3a8a306cec10a4e376a192c60d0d96457c36081e3089a15040f2800b01c6162c92e8e4f1ba63a3c1d48eb7064a3ad28afd27700153a4e6ed8e9302020ea40d6514ba4ba391289dc4b123f544de8728e8d0967194425951358e5247f23c0c781016944be6ec85891b9d304e60982f305ea3a2c9078e92982749747238e4b241e304a744cc131d1144b6388912ca1bb47ec2c48e529d3b19447464e899c8e0bd47494bed897a2fb42138e889c43464c3888e21183a06b4080922e9c4349b41d48dbd1ca61ca429385b89bdb02d46e4c777115e1d7c03c4d999bfa06dc6d14c6f80c205a40a1400b8b160a1c0054bf180c22fc2633c5271b9d20c60d888311bed30be32884b4956f1c443948589156d304e179923097e302d45f6c777115e1d7c03089ab807a121403c49278b8e498a402c8af106a13e23c8c88710711a0e17983a9002600540d684af0549002e0058e58864b149c3948c128017162c493800a845301848ef400b864a08ac2c5925d2326072c0308b310e8a1a0c114858b24ba2cc43a283250456464c0e580610e2e1c4c74391c9016a002c3bd8ddd1bfa103c44f83a917e22fac41186511355002e743800b0e523a0a005c22b0b1649748c98b310e8a072c03080b50efa2224402822907b6078c7438e450456162c92e919303960ea40d88299001508a62c5925d16621d14192822b2326072c06780c100c21c443c882291bee384493681e31bb63b04080912f016a1de43bd88b1113e1e7c41181ad0b123abc87284bd1d521054213852708be121474f422980c208ac2c58325166249743a287912326072c06780c10e2208a45f6865118ce02d43bd889f104626ac6178ddd1bea37c40f190e5097a36d46f78415084e149c91a845e9357319c394867d019e030403087111d5a439425e8ea7082a109c4d54c678e2213946cc4c2f87521c4460e83250456162c92e91930396018405a87790ef61df4458889f11121e7c411880507be0dfc70181e3185e04042cc81a8985f162c6e48dce97db464c0e587110d821b2c6fe8de3237e078c05a8dbd1ca61de43bd877d02021ca4458889f11121e7c3c788610e4e39348fd90e50a4e15040a383bf18251c9e39481010b1206ac2cd85b48453464c0e58711036243741bf82291bfa46fc0f18dbd1ca604043a087290a4e34842c491fa8453072c38883a918621c9c3948bed04521f2c45887791b3202d2611d0e51d5908a615282a30452089418c8c2d0c92190461790af18452fb6388858518311e4692e919303961a0e7028deb1d26391c74881e31bda371405a81010ef222c441691cf039637b405a877b113e208c3888e8d231243941bf8e8b0cf3149c3a043258b16033c06687910d262cc434187910b16033c066869316621c4c38b81ef081e0c945f6925d0e8a08ac8c981cb00c219e489b8eb68cf308ac2c5925d2326072c030913f0cde19e46364bed9cde0c6406780cd0d26162c92e822b17da2fac910926d04f2319a5f6c319019e03343498bed17e231ae3368e8697db162c92e82991c890c96389871703de162c06780cd0f221a4c598840f24ba0c943418c6f17da31ac14c8e551c8e1ca4729468387e639ba192c58b24ba033c06687910d262cc43a287130e2e07bc207822b039601847109193064a31bc5f68c6b0d0649b47494e2187e63a4c71084d909be138c9114e218456162c92e91930396018468f47918f223a0a6d5c16924a9364e3bb80b48f23162c71086990456162c92e9193039601843068b310e8a02d43bb88af0fb6387c7374745a51a0bb4723460d924e162e11581cb019e0334030879103d6078c30686930d32364c2c58de11bf638cc71e8745011e037c05a8777115e1f6c6d58e1f1c5936ae906860c8b170334306879103c60304030858b1b56383c06f920d1cd20fcc8e08221044e0ac47294dab9b26033c066860d0d2e) (q (ReplayFast.packedGroup 6 0x2d43bc877b1162227c3cf8823250e471c23084671ba6122c28c8eb3250a061c9494c59904216e6458882c8b170184244929a88db4814258445b985a023c030871108b611b45e485b91d2238cc74581d900de439474692690c5202d43bb8779115e22c43af882d0962105400a920508fe162a5e4c71109ae134c62c45b983ae11b422d8c2d011e002c030871124d218a405a877d111221844dd806f0b7238f471f8729183a26f42da83a90b8e38ac6fd82fd01ea034a2dcc71121ca023c0eb8061016a1de4458882d185a2f242498d310b720ea460e8d0703ae023c616877911621e7c1d481ad01f201bc00588671d263afc0c3853302b116e63bc88b1105a30b404785b89a6311fc037808f03ae018420a80150b17162c23b4bc98e2243943bc88b1105a30b40478d3117920ea460e8e871a0f30bc6cb4bc98e2243943bc88b1105a075c616808f182244ec17e84b11b1126ee38886c90d823a9c754862d0e52346c60e8d21137619ac1d48d251c960cee17e833a897b018405a8777115e1d7c03c800712490cee04c82ad0676034a259c0f5042d11b622d8c2d011e018438880c501a213442368e911d16076487284eb1d1a18a474380b50eee1de445788b10ed620b42588009097a12cc72344bda3be0ab425e8d9488db134422d8c2d011e018438881d71a0e18a405a8779116220b45e490e51b3211b42dc83a9185e30746cbc7291d5916e638a84b1251647ea236c45b00c230b468384d1011e075c31480b51b322f24005877911621e7c3be888910c21c448728d9708da124c23f877b113e1f040658415002600540d683a90b72146423c860b04d916e60eb84d101a2032c0628c330b7237647298ebb056214cc94c92849b331de445887cb0f3e075c047912d18221a0c6cc4d9783ae13440478e3d1c6e38fc39485b90b6a14642e385c30e4e37ec71d8dbb030e4a5a236c71121ca1de4458882d185a34c46cc8d970e523484645846d1a3619ac3258d249b2f075c26880d1018a30b40478d969b331de4458882d09a230b404784b12259365e7138ead185e394a2dcc7290b7134c63bb88af0ebe48125e4c0d1018a30b438886c90d823a9c754862d0e5230746908d1b075219ac7258bc91a49341e0eb84d101a2031404784e909d63a8471a82f7016a1ddc3bc88af11621dac3cf87cb105a12c400486831c96477c1568d97097b0acc051445b985a023c03087110d921b0422684d50912366493486290c5a116c7488e331d0e076430980b51a36345c3bb877b0cda22bc44f8835104613f42d2929a88b73664934862909121354616808f033a002c03087110d9a1b040eb80b50ef21dec3be88b1113e22243cf882310c24a6c28c8d0701ea116c04d84bd004e00bc06982fd24fe388222dc77b113e208c3bc88b1105a1b0422686c90c5a1354616808f08b646e470884b11a61384626a8c2d0d821134364862d08b61de4458882d011e12c4757445b8e22107422d8ead1d5e1ca468d4d0780c21354244844d24d21dec44f882325361de4458882d0f3e1ddc45788350ebe075c36086c90c5a30b438888671a0e026c25e841509f2271c8dc4d078e26175c24484d5089a30b40478d07237234c430984b51c7a37ec3358d8290cf1c4c2eb8c2d0e223b047088c110b8e219a683cc2d011e018438880090026107422d8077035638240fb8d06a537113422f8465082a10749358d311d5d366624484d5089a30b404780610e221b243608d991d2238cc0ec929b1d0e18a43168613016a346c68b87770ef619b4457889f106a208c27e85a508c94a6e06884d5185a023c2748e8d083a4a24943915ea51320846d0c8b1105a12c26ccc48909aa023c005806103ae4a2431480b50eee1de43bd88af1162227c3af879f10464a6c28c929d1b324a5c0b0817f00ee002401c91b91b66184c6d0529f8b7613da6ccc0cb185a002c6cc529d811e075c03080b50efa2224430877911621e7c06880c5185a0674710860d1c4e0ac42938221126e36ea94dc77b113e208c3bc88b10f3e1ddc45788350ebe075c05f848909aa30b4047800b00c2117c2328009002601dc0d681ab02c20ea427b8c110b7607dc30982171bf54a66016818702b14a5e06592958d9a1b04949c39f02b94a4603087790ef622c444f879f104646b422f528989d2075c26a808f00c21c5494480b505e60bdc715928ba3be132a944c4e901a213543bc877b1162227c3cf8823235a46e4943c60b0d461a3a942c0cb1b331b343608d9924ff0e7c0af4d9983ae0344062808f005a03e408382b1035a06ac1d48d98a35b075c616808f002610740d683a90649462e05a91ad028537960058061061e0fac1f786930d2e0fc41bf86990c1618746f2918b1c6949e604a84caa27b06740e6913d1c0a49de1cc83eea4d71c44931c09b0979498641a84f6a48f0bbc17c8e2ca3c701840388e411c56184c8f152359b36477c7275231891e13da8e4c09b0e2212f421380270e2a0bfc8e480d2a41f0c34907522f80fa34e4102522385fe499a910c0610b1530ce0eb808f1865482e34d84f8a40b01840048078926f018449b4c118ef6227c3e08777115e1d7c72a8099247638fc1de86290016018460882fd0446362c158826b02c20094016837f070a055c6ed4913861a244a8fec3851b0d475e17682f71c591fce18487f2a313) (ReplayFast.packedGroup 6 0xbdc71384bd1ca6182c1d4868f0c962fd2115c4e901a203142448229011e01845e482ff056208b41928e331cb63874175822a864b19a42448229185a023c030871123ae0c9405a841d0eee1de44dd9291115e22c430585250a3620d4416868f096a1a642f184fd0cae169443e8c8b116e191c45087031a4d2f2627480d1091208a4047806106774a3405a8777137622bc30588350d1e1a6427c42ff817e0344114808f00c239047238e2b05da02d425e87770c1622bc347875f0fb61a6403c8323006e00e41598d8d2342368a114c00b06760bfc11484d117922fc48b58e8709be2fb25f8cbc909a2136c5f6d1c91d552f2626884d509b2134c896920f23923a824d9c71107521ca460e48fb89d63a8a114c2291cf9219e05a8da10ef108a619d82ff001608a40eb913d22e6343a114cbf106760bfc92e800b045245cc1f7837f0732219c4898e87011e01847298bc905ea46ca433c86704520cec00582ff07de0e641bf83eb22e62fc492e8c2d0e221c4c68485d71d0e483c3498e072256171c4d948679d0608a4683844d0676002c17f83ef07320dfc1f5917317e2497461687110d821c4c3658d090bae15047438ced0d2644ac19c89b9053223ea114cbf1067608a443389131d22497461689bd8e223a9c7298ec121ca0ea470a8eac90cf023c0308bf106760bfc1148c13016a1de4458882d24ba30b43888c1110ce3652114cbf106764974616808f001601844de8bed1d1202d43bc88b1105a08a47238e87185e472474642298ef222c4416833b24ba30b40478ec11ca608a46178eac97db488c19d49bd97e20cec92e8c2d011e01843888c111d1202d43bc88b1105a219c7238e87185e3a3404d8bec90cf2fc419d82ff24ba01b4616819d00161c4443380f501a624d44de872924d9219e3be888910c20cec92e8c2d0e22219c3948c1d0b6a0ea42e38dfc9b33025404d84ca98230cec17f926717e30cec17f925d00162fc41de917307de44f41bf83991822338c6848e86979301845e48e0e9a13023c0308e4505ea02d43bd889f0f1e370c92a81691c05338e2758e7498232fc419d800b05fe0fbc1cc83bd22e644f492e8ce31d0e30447414c2f883a30ba635c45f002610740a38dce982312242268c2d011e018436086cb18d6150417a80b50ef6227c41191af0e223042671ce830d962fc419d800b05fe0fbc1cc86c1089a15048b987130bae0ef489e925d185a023c030871118d6338c05a8ced0536348468485a519cd33b63888c1d182a16946074ce389d22fc419d800b05fe0fbc1cc83bd22e644f4030877b113e1e3c6718e091b9e05a408085270285338e3bc88b1105a30b40478d8898d71b2c360844d0a821c4c2eb87111bfa36f42e3852719c52fc66878bf1067649746358e89185a023c0308711016a1de4458882d19da36567238e8b226e3a1a676c33b24ba31ac744808f00c202d43be888910c21de4458879f17e202fc616800b0e2236643938e530752306460e867d182e188c7534727a4ba023c3888729183a16d41d485bb0b8e170c8fd87271bfa39446de8187042d2fc6687833b24ba31ac7448bf119da3a426c4c41d096133b619d925d18d63a240478061016a1de4458879f0eee22bc3af8bf1091230b467683a91a7706b4002807899db49747294bf198d62fc47374c1199ce119433e8cec97e3023c03080b50ef222c43cf8777115e1d7c2448c2d0e2230441d48c1d17e206b43948e9f01f2001407e80771b66058402d813298231df44448861185a304439485bf0b6931ae19d925d185a023c03084e909d6343c6358e8b1c963a841798d31816a1de4458879f0f9620b43414d0f83ae07647484c6b811e018463580b51a0e0bcc7374d07a2960cea635c48909d20cec17f925d0eee26ec457860b106a1a3c34c84fd1d0613a42448e451cde30b438892910752169460e4bc99b5637624ddc77b113e208c3bc88b10f3e457c8dc91ad1d190cee19d84d108b649a49418eb488b713545e4433b9cfa116c19d830100160fac8b98c2d0e221c4c2eb89bb1bf638f42e38d0f1a1226cc895869318d6342a4ddd17313760c0400583eb1a0e3a1c19f869288b739f419d917313760cec22d8e871c62341e698800b06020fbc1bf91730e26175c6838e829a6345cc7014d07811e018417c8c2d0e22171c6878d090cfa308a22dc45b1cf9308e69d80b488b713ac22d8e74937707640e68e0e936b0bc48a0445b867613a418092871cf210748af8c2d011e4a2219dc45b1d1e30b4005833b09a21c444da92831d82138c26f8c23137526d626892688677116c71c845b1a0e49a43148c2d0e220cec22690e5136a34c41d48c19226a3072698c71121ca11340eb808f1d6a34c48fd82fd1b1134c60378c2d00161c4439489bd1a62034c17e8e4e9a6303d491a8e0b156f06e455b49b583ae023c03080b50ef222c441687cb0f3e30b4608868322590cee22d8c2d00161c4436486c10c5a26ec75b8613136a345c60b8d1b07521ca43368e5306763462683c1d708b630b404780610e2203140688d070c5202d43bb88af0ed61d7c3d88eb51d6e1ca460e83a91c9e48d416282b1055a00dc712801f005a08841598d8b0496027c0b08361024604c46d746838d0612c2683c0d10196075c22d8c2d011e002c03086cd0d8213a42758eab1d6a38e4751841d05ee))) (q (ReplayFast.packedGroup 6 0x1e7c92e80bf020601f4616800b137a1c9c23644b59a1e1c44616807d020608a438987150d520bfc19290e50c520344062808f00c212d47438e8d0d36347468f865105660ab472344b5985a040c11487130e2a1aa406880c5096a0ac415682210566149471f833b1c7914960478061016a1dec44f87c1185a44fc135837f19e912d60478061016a1de4458882d0f961e7c11487130e2a040c354807d185a26f419d846da25a1a0c72a433b8e221a6c3948d24864b1b243608ea90c5a12f217fc2290e261c5408186a900fa30b43888e5b1cba39ac8728e5f1cd21ca417f81d7011e018417d80b50efe218c445877d111221843bc88b1105a1ddc457875f185a1ca42da868b09e611b217fcd210cd63492081c07d02060bfc671891285ff08a417f83251bca45a417587f31c690c96005830f07de0dfc047806109d638d475382eb03b2461405a91cb1c950bfe72e84eb0fe6483c6f2873f1c81040e03e8229185a023c03082ff02064974489874509d213ac6878ea11d1634c472541039a1e01f417f833b011e01840818e8b1c661fcc1758e47044e488434b868d018602f434c8d1f05660adc8ea410380fa0bfc3348c2d011e018438882ed016a1de4458879f064a0ea460c8c1d035a00440828103096a305c2f186e70c2a466c43a44b58c3a488471a4325811e018403e82ff05da02d43bd889f0f820cec25a8e4b064a01bc30e847f091e11dc2128e48896b0c243f986970c16462219dcc2d011e018406280d109d6343c71a8e8b05ee02d43bb877b115e227c3ed87c10676182c34786991a3e0c9c1598cf5055a0dfc8a08e4a867738d403091d123110bfe3348229185a023c03087111cb639740eb90e509d61fcc72f920f1c82497c71691d7044e306460e9221016a194c60b87790dce22c430a879f10ea06b445981050206226a03ec229185a1c4436486c10e261c5422682ff0d5201f45988e870c5a12f43238e2d0c2608ae5948d1680fb343c17f807d24ba3a2461682290e261c543548525067501f611487130e2a0bfc354822b089a30b404780610d921b04314862d00fa02d40eb8e87097a396a03ec44d0d821b2431686290e261c5435484890eee1dec457889f0ebe208c3e0858b096a12f4306806b00f912f634d864680fb146400580611c7e183403c807d000e0584135837f02b912d622686c10d9218b43888e5b1c5a39ac73487290c26346a17fc22b091230b4388866905fe0ef418786930d2e18dc31a8c8b07d2322217fc22b1226343c11584890452023c005806105fe4a3405a87770ef21dec45788b1113e1d7c3cf88230f8212d41d48e33097a450403c807d0c160dfc00481610d2e117c0648519027e05746e242ff84520bfc3de91d705d638ca3dec2ff045612240478061016a0c946e483091b3a26ea192c08f00c202d43bd889f0f821de4458879f0eee22bc3ed875f185a38ac72384bd00f2182c00280070d1a06b41358699077e0c9a17fc2291cb639046e48309064a39a2115c22904560bfc5988d0f0f79207e74686511a391ef661682290456497417f8b310e261c54354833b1d121496244808f00c202d43bb88af106a482c74344b5985a023c0308d3a86771c4492f8e6b18323074194c66d18350bfe11580d100160bfc687927723490bfe274822b24ba0344244844d045230b400580610e221b0436582ff07d60fbc1f8837f0732150419d832905d212d4673829b181d0ca62448229011e018405a877b113e208c3c78c6b096a3a0c1948c66896b39a42938dbe867711347298e4d1b7a10748cb85270f2a20a422f42ff89d203442448229011e018419d84e9045649741148c2d011e01847238e411c9a0bb420e8866845712242268229185a1b2436087130e2a08ac354862d096a0bfc0eb8e870c8e1a6c2928e5a8c8f1c446928d1d0cfa3462292c0611c5a149430991a285ff08a411580ad045208ac25a82ff09121ef43238e3c8f7b08a425a8c2d0c8e38cc4d98e3e8c8f023c25e86131d0d12d69238e8685ff1c5438b822901a203140ce8489045612d415682b1045a0b94226808f00c202d43bb88af0ebe20d417f84ed0912113426084f90d3626aa25ac44d0d821b2431687130e2a1aa48f18e5485ff38b48bc8e6b044624da115c0d1091208a40058061045602cc0ec8d0f1c7a39a41f583ef07e20dfc17f87bd1ca50bfe06880c505620ab411082b3230108ae0688229011e002c030822b07de0dfc17f8e3d1cd20bac05a91cb0c8d0bfe11482ff052a12d48b4873f85e238b225ac2ff0016034411583ef06fe0fac1f884e90452023c03080b50ef6227c3e08e590652471471b4329811e018405a877b113e208c3bc88b1105a1ddc4578835091230b420e915f096a117c30585190d1e480c34c829909fa16ec67642ff81a2002c11583eb07e213a406284890452023c03082ff05620ab40168221045a0acc323873f05d638dc709803b00f21d7c3b188af113e207c3ef915f0652182c915473f81a2032c114808f0016018472f9179083a00ec03c875f115e207c39f845f002e1464293851b01fa36fc7338da503060562323c0d1018a122400583eb07e20bfc15682b300c202d43bd889f0f8244fc292c00b01a20fbc1bf80c5232a38b217fc0611c8238ac17580b5097a3a743bb422b81a203142448c2d011e1c441158e3d1d22) (q (ReplayFast.packedGroup 6 0x1b3436083a7075212f471b8dcf1d5e0e146cb8b8e897b0ea436686c1074e1c4425e8585183201f432883851c7d12f61d4871117022e242c486511d8112d653a83c9150907f608188310d9a1b0406283a71c8e39347158dbd1caa0e140fe844d0e22394c86e845b8e522f320fec7110d921b04725862d0a4a16145e541038d9a1b0406283a700160c0c0818deb1be2355403480f303fa13ac25e41fd9bc236d41c287110d821b2c6f785411bea149c2be8bc0820703140fe845b00de13ac1818715020603cc306445b8d9a1b041d384b52326040c73786cb0d82150493483a908b619c489786471c6e3a8475683850a4e2dfa338c71104562e0460786710422281409f8dc28c8f1b2c36085410e2a44bc2c48e3d1d4e0e145bf851f1d76132c263804b2185116e36586c10a8213448e987130bae19c48978647020238dc7508ead0cf2116a338c711170233b471e83851bb1191e2688589225e38f47078eb502020e140738b83016a1de43bd88b1113e1e7c3c781a903ee0502081c6cd0d820e9c00587111abe354c6b58321020507f618186cd0d820e9c00587151ac2391c7268e2b1b7a01a4079838503fa13ac306d27901a507f66de87110d821b2c72585411ca6149c2c48bc0818b391406281fd106113d619680d283fb0a4400587111ad635d46c083a90ca20c8460c40c5a4d237a473c8e8309d6474c26880c51c8a12d48c9858903fa22c43bc88210f7e217c05a84f50c8e146430685b28c8f0614035929489eb162427591d309a201ac00587110e26357c6b58d791ae20ea420e8c1d09ea30542d985d10a32061c614815c89eb169427a41fd8b1213ac268882d03fa362474541fd89a2191a062c30300d612d400581fd1aaa37cc6ee80f301ce031425ec4bd01a507f69348e45096a464c26884eb018a19c433c81fd1c1e039c75a46799d56039c70441fd875218a48e987130bae1c4436086cb0b12191c60e8c1519da22c42d285371042062450281fd1c0e382c20e84f589ea117a338ce8f01ce3812323c82d0f961e7c2c486828c53002c6ab80e71af118362dd90c4896b12d417982f11c6512d625a8e46818b13ac8e984d1232602d43068629018a37a400586470ca70a446b5464786fe470411546358b123a0a062c4d109d6474c05a877b113e1f0406283030c6a485c6f0463589a213ac8e980b50ef6227c3e086cd0d820e7c8a08e331c6e38f42c4822a8c531c4c38b840c8c1b1df444488610ef222c43cf84d11c8e39346f18e4f1ca637f42c485c70b661464942458b91121e2203ec58b1bb5002e005807d1bd116d694687451c81162e3288dbc8017002c8a345259caa184c71544bd8e2a366225ac2f71c5511b605a88050eed116e1c28678865345dc3af432583b6077c6ec81b51be90bfe030809323d6457a03ec07d01c639f214fc061237d08a638b87130452102c11542298d9a1b041cf407d845201f4388829f1d46439475584dd1d690a7e114807d09c23ad2115ccf50ce108a6114822b015a08ac17f807d00160c3c1f7829f05d20c941bf808f1c720e644898dd311f63ad408081d50cf10c9617f829f05d2002c115830f07de0dfc03e808f00c245043e288630efe02d40ec8eb4853f08ac18782ff00fa002c1f7837f07d60fc40308e4f013248ec8a482b11c720acc11082eb230108ae03e8e8f04560a7c03e8229185a0ea43888c1d18321c4c38a86a906523ada115d14b04550a7e03e8d0f011e018417f8229045649743a280b50ef222c43e5879f23763a3c03e8c2d011e1c441d48935035a004407e829f05660adc15a8daf1b3638944898059017e02aa115c07d1a1e0bfc0478061064a18a405a87770ef21dec45788b1113e1d7c3ed879f0f8208ac22d8e8f185a01f43148711075230648f3846d0e9238fa236cd0f011e30b41d481ad000a03e43888933183a002c030914123a201d41bf846d02c2055c749445b80fa3a3c03e8e3900fa343c0478061064a18a417f8229185a116a236c7110cfa19cc25a8c1888b71c4438987151c9e1aa475b845b0c16271c323445b813202d43bb88af0fb6308c492837f044233d4157833b85660c7a115c07d064a08a461686c10d92113431687110e261c5471c86a91d6e184c1158d18864b0c94114807d185a1c5c38886cd0d821c4c74783a9073e102c67a8be2864b0bfc03e8e391c9e3a3c17b809906120ac415681d704420acc29242ff80fa08a4731407d88b601f2081c3a9070a2e0203ec229020602b411487130e2a040c354807d185a0bfc192925d0b6a11b419d89bc88db040c192925d1d12023c0308c2d00fa08a438987150d520bfc2da81d7016a1de4458882d0f961e7c23643259a1e040c31482ff04521c4c38a86a900fa30b40478061064a3a1c71985b50d3612f404c860b1a3e2494159921a864b040c314808f00c202d43bb88af0fb60bfc11487130e2a1aa46168711064a1a6c6928c1b096b0f0c1934325820618a40478061016a1ddc457875f185a01f411487130e2a1aa417f832500de12d48968e3f0b1601e423f8493091e3afc74f842508ea14642998c331bb5162e0478061016a1de4458882d185a002425844b585fe08a4389871502061aa403e8c2d096a497474485b503ae162a2dac7111d0e3a2c723869b21ca207a2c5c08f00c202d43be888910c21de4458882d0f96) (ReplayFast.packedGroup 6 0xe400b807908b211fc23b8f468faf182c2688f1f006e005c03c845908fe11dc7bb47899d9a06f476442a381223cd47ae82b701fa06f415185b5035116a60f1806b02fe459219dd0290676406a2d3c5cd092648ba1edc73d0e490e1e44b87d686771e3c1ef882306763ff47d8822700ca058404882ed00d6075c1d48789054a1f343e5889f11621f043bc87ab0fba20042d3818320ba3f1c77980df07e6081470f84ad23a202d41ed84f10b8a0e1c33a90ea8b4f0ea40eb806502c202441768ecd1eae03841f982051c3e02d425691d107b613c41c386750b4e43aa19dc5a91f6201ac3c4833b020e217e02981328f130bb4048822707520a943e588b10ef21f3444f87c10ec61d1c0eb806501fa19e40db8edb01c200e405a91d1002e01e4268860b082a113c23f84771fa10cee1768091044e0ea415287cb11621f743bc87cd113e1f040eb806500d63b347ab80e107e602d48e88e1f09a2182c34c86751efa1a5405e80cd0676055a2d4c09105da01ac7728fa91f8203840eb83a907e61e247ae810702ae056c05d900f10be22c43e585a890bf01843bc87ab100202d41ed84e10b4e4024102853302ea40323c4c16f036e1e24100482381220bb43c783df1ffa089c411816102fe20c444f87cd054a20ce1d48fb090631d8c7798f69105b03843a7482383c601ac0ab801d020e200c7d8481f844e019404887cd0f96227c45887470ec61f043bc801700f2474405a844f08fe182c26884771f79201e1db82dc900703b404a83a90156085c10a86670e760edc39286db1b5a48dc5a3426181da02540558217042a199c16b8260867700741d4809105da025415287cb116202ac3ee833a8f1f1e3c81447f380d6078c0c281568f1f0f7c7fe878f20351f161dc87a38cce0b723c7c2ed0122089c3c787a30f7a3cac7d282b70f3b0a843e588b10fba1e723dec22705da3ce47e380db056e06e404883a9054a1f4443187730cf2001404f479d85da1e723d1cfb1044e024417683a90f460a922d0c5a120bd1e8e07591d905661f2c45887dd05da3f1c3cec0e507e60c7a3c7c22701220bb403580f103c606140ab80f9020e1e3c3ce8f2b01b60adc15087cb11621f7418f879f87e208523cec22705da19e479c81bd1ed11e4e15b82b51e6119e604881d7075219e40d4478f81e2432486291d90e760edc205478981221ebc3d5888911621f3c3cf91ce8ef746d43e5473fa4860a8a1efd03d0e7e3eb47fa90151f12023c0eb83a90202019417b8227070a0a940d687cd0f96227c458878f1002051c1ef85ab206d1cfe7fe873f20351dde33384c68e7f3ec4113809105da0ea415287cd113e1f0403282ed064a45022d6c597040506b604781ac8b53024404a82a50546089415991671fb114962d48741028e16b43c9852507bd16a62d585a924fa0f7a23ec06f08f906b60d68679854a16d692487a28a4b218c40344ad85ee01940eb916f228210463e0889f10051026208871d08110c967fe8285870a3e3a115c809106506d6457879c80fb01f473c40c5a2820a648c3407d80fa484c062407d9cde031414287490126067436686c1036a0e840d887130e2e102c11584ad064a497414085b500fa16d472c8e0303b6018c07283f3233e44fa03ec093036a36dc6df877707e601f2192c0c5050a1d241478324895f023406d82bb0082027a192c7130e2e103c0da87bd0d9a1b041d38679012606740d891d7045612b42578777228e033405d83251bf637e41c28dff22ba1f14431874d1b3e03ec3f9432583b6475c0da87bd0a4a48443bd80e507e60c9489f45258e7e14943c483f31bae44fa3c4cd8f1c2e390415c8788900b005c91987c48ef71ef47168da51c2e49d411191630c511dde0da8db71b7e36e40e880e507e644fc15982b5243a36f233cc00b0e2e1c4c6b58d6524260bb4207877680fb4974033894b1b9a19e403e4777812606d40058d6523b6354c6ab806303b60fcc9088d4f01f6058c6bf84dd016a1ddc3bd88af113e1ea43c782050282050c1bf859f045518a607d816302810a160058629050a35a23f9c045002d18a606292130c51194e14887488c53002c32980c5052218a23dec06300ca36ea314c19d036206d404b800b1abe35d46ab8d5300ca0bdc04981d1070a18a46c084df0ca2358490e82c523be0acc6ad8d4d01b21e2602081028c53024c032800b060635e431484d3016a1dec44f87c10f1209cc1108227056235823c4c303250d031606282890e910c8600583208eff0a143a4477d83c6034a3a4c00b1ad11d16212844a8e7f039406c8d8e8e4f11bc29e4683a3fe0a9233cc4eb241d19c604c90b0818b37a40628e6e8c8f0c2434b4635816a1a6c70d460da3ba09b6032826c8a4b026438b871522f60ab2062c0c51cf1116e034845a84531df405a40c5818a18d4114445b8ac6157c045432585664762062c0c5018203340e583251bd637c46f0809300ca0bdc90688311bee0b148ef82ad09be377c6c282b30082040c06e8df2864b0c9473c86cd0d8218341d385250522002c3888d5f1aa636041908d7f070a116a306c525018a078c148800b1b020c846bf8d57136635848ef8ab71a99149690680c4897b15ac2ec43258016194a0fec66b17b5031606291df0e2a132a081d1f3014503160628d0f064a37aa062c00b018a040c41881fd0ca6))))) (q (q (q (ReplayFast.packedGroup 6 0xa843e688870f164174249905a91f723ec02a80ed044e0ba47b4882d0ebe449c607c9ab054109860f2826111f52e3e0ab8bc90cc6181c263426180aa002c73b826091f73f743c9c0e105d20ad450242df85be303c779828f05d21e4c79c88fb1fb90b7e7e38b8f05be304c77949bd844e01941748091056a26f4022887305421f343da91170e8e0934125826b0bca0d2437783f7101a21ac8cd8c17883617ea609c0b51ffa0a3c6094c15805a0562609c1e518260ad47ee4c1381da058411380910f3f1e7c1ef4c11882e1182607c0db1e710b7e5c782de926b24d48304bf58286147482f4b8f81d2416a16fcffd016a2e3c16f8fc6970307ac3c4c10702ad0b7e113806505d202445c08ec9056e21cc150860b0f9a49c48d891170ee609ac1bf82df0b523b440ea8101028622fc28c845d09a23c3c23e8415084a1d340218f0885bf3b243c482df1d992e060f28b81051e062c07882270f3e2fd25c0cf39056e089c17482a124e21dcc5c04bf5812226f41ef82b71e612e067b48f3917020b7e01f809e85b70b7c39182da971f3ff405a8b8f1f8e089c04881e501da469c15983df07e208540c58ef297e30ba467e82a097db0acc9034b8f971e3bca5f1c425092e112a5e6c05501da0b5c0554b8f971e2f0615a8bc09797138445f4bc9805a04441bb8262971f3ff411382e905421f343c38b811ed203f45c78bc1851e3f725c7c04502512e060df8f68968f181c22544f1840a13c41934b29910e1e2a55bc88700e90a8e0e681b700720a8a2d6c0750ebe1d940da87af0b5a06aa502c2250076271e15091c300e926f604882b5044a0f7a4ddd15b00e923ee0208225054249c43b988fa936b204c1fb49b3885610a436a49ab856602aa4a5c1d9105524de03a915b0fb924d618783ec9267079410a49258f6a1f3233cc1bd0cf1244e17588a781b6010415d88a691f7070404f48b78ec222ce3b680a091631dbc0504801854a2c6c400483382b21bf41cf467981fa19e205acffd00fa02d41bf883320623eb480a83a585e60ea411382a50f9a445c135439d873a1b1c1d24833a0363ff4175807d016a0dfc113881f0f7e2c6c1528833207914960ef8524818b019406248af83b245b22d3c0610b4d0f7e17483de914f02348db4103811a040a44fc06512491426372918c8a0f141c284489b80de433a17fc4db05fd0a7e175829e9133019c8d145398a7214ea44bc42d21a119e61798678911b0244929488b81c648c2444c4d71b05220e07e918e8c53073c314487d839e31ba43cc4d5237121de0468e2290e70bc474c407980c201e203ac06100e901ee030807a80ef018403b41a9811e06a2135c06504d5028e04680a28543024415041ab811e06aa231c06708c511860338460813f023404f445f80ce117a233c06708cd1196033846484df0194137427380ca09ca138c06504e1051e03181468287018c0a1414580c605120a0c063028112c604984b08143023405040a5811a0292152c09105491e6e453879a90df229c43b47f1914e1fc23ccc8a70f3121b6453886c8fa722cc3e94747913e1d1a428c89f10a11ed644f87b48f0f227c3c34831915e20c2415c8af1b252056457882a9027205440947fd902a1ff23f5c8150fd51f6640a87d890cf225c4414865912e21e2431c89710dd1ad645b86b490c322dc43e4845916e21ca404c8091089142e404850a90b7202444648599012219242ac80910a920fe404883e903b202440e485790c6222a3dcc8630f712106444884090a7222443048479112214a3d7c8890f5d210e45888428ea322c43a8474391621d0a40cc8b110311ece45887b28d6b226435a459d90ae1672422c85b0b39210e42c859c8a17211c2854841908a142a418c8410a151d46421850a802f1d4400b474d8e9a005a3a5c74b002d1d1e3a380168e871d0c00b42a381be018415148238752075c17983d8903f01944da47dd8202018c8c147d7813243ba165c09905950aa604c82a886f31b6c1bc437b8db60dea13ec06d04f90ac604c82b08557026415542ad81320ab2157c099055d164638885908b271c442c9458f8e22163a23bc06f08ed055e035815682bb01ac0ae415f80d6057a045c069011502ae04a80aa82b701ac0ad415980d60562304c6d90c110dde36d837686fb1b6c1be43758db60dd20d7c097035d06ce04b81b28b2b1c442ca447980de11e223dc06f08f511d603784748fa310b486547cb80a2430a3e4c06d21391f060058d7e8f7b002c6be479d801635c23c7c00b1ac91e160058d608ef3002c6ab47638016354a3a7c00b1a991cfe0058d5488b3002c6b540b5816a40f21efc7c905410cee07280fd02de06dc01c874f0ec222c43c28128823b198c39240b587be1e3c19d902905da02d408e8fa91e563eac7d2808d056e089c3ce411d823a1ef480d42a3a4b201d208ec08f05da3fc47728fc11e6a0ea407081b9006e0adc39f40b5a03616a40f182ed00d6024405a8f511f523b5c795803900ca089c07082b705421f343e587d1113e22c443187630f821f743b9882d22820c7c04f8161023a0f1c0ab802f103d02d604885a903c60bb403581d707520a8c11382a50f9a227c05a815702c220c205ac2ed01220ea411382a50f9622c43bc87cd113e1f043b1874700ca075c01780f90cf21e2407080b523a2134430587d7037a) (ReplayFast.packedGroup 6 0x3ff41818161001619e449980a506063ff4619800b0cf21f3c0e581e3207a0bc4113806501220ea4192905f17da3e3a3e7c0f50f9d19e6178822707fe19e2400c5f50da91f3e0b082148cf3200481e4285880a469c02982d11269002e07a81610f9e078c00583ff0429002e3e781e301ea002c0b0903d042a089c142867897db04045f64803819a08523e7ccf51f1d0a1611382f107520a943e7927b03ae0fc41ec837f050a078c0ab801d100533d60b28f6899db3e7426b8f9e99cf0c041a24bed8a4a06b2400c3a910022fb2671c431085e1b52341c09105e60ea43414c89870a03ec40f916102810c0e1818c139866038c82d4407880e10143924823a4f6208a607c107030204ca181c3032035114e1ab837486073ff40528c3306063ec4229917303b207347ea48fb89b2135483090510c3a16b624b847688a7114c2d688fa971f135c41548fb971e1d843b68f391f8e00dc47d45ad88a60c0417883ff03ca304a229c45305e2303c3af8227224e0a841598fc7185a16b47b44c2d81de4682607cd8b051a3f72229c30105e20ffc0f28c2d1b1648fc7ee43039f6230cc7fe80a5060603bc07a845320792c6e01b848f140b22dc03b445397ea0bc411383a908a60a9233cc6791e710c0e6198ffd05e2089c052830303ae28147a0803700ea1d7c3b091270eda0a940cf80a0940b075c5fa82f1044e28148d38f7301fa00e403a875f0ec2449c8aa82a5033e04a2181c0a51ffa30cc60782f1044e0c0c22982a507523d0401b80750ebe1d848bf876d103e0dfc6448f730b523f3447dc1b90141114e178809100ca1f3458d8887222e499403a878b1392134401e803708fe114c3058f4511f63d1a181c0a51ffa30cc6078ce305e228141818fcd0b5a46847b945ad81fa00e40db85ac8607025403582f1012201940f191a71ee600e403a875f1056134406983032102139483f4ce385e2089c048806507520a943e68b1b247e221c88b92651b1601d43c589c909a200f423f84530c163fa447d8fea991306f405046798cf23da2607c2f1044e303c7cd83a9054a1f344438d8b00ea3e0c01b8c88981f0bc46078d87070a40f2644d23f1e45281615982d1140a3f92637c2d3015531ae8ce917098cf454440f4c33814a0a447794c2f8666481a3bec06b0ef9303e0eb81d51f352fd60eb81cd1f992fc606b803700e92fb61f8882306fe16a41924bc18752075c0d449b38cbe1c92492c225054224941264935826604ec08583748f57173427b479f882e117a052c0a52051169e083815e8b43080c05084f18eda1eaa052c0a52035115e4d9844a87bf0e6c1cb86d4843b027c09380b58f0e1dba052cfb11ffa089c17580b5056e0a84938877301b608740dc80a4816b02d47d8433b8f2213da05acf39043a073407280911ffa0bac03280b508ae3bcc19d816102de05d40b4905d1ed23e3c0f5810702ae05641bf853320be207c3cf90508677073419d85a101ca0bac7c781eb020e0f7c05e905b0b4e13c482e878b030612240ac853320a10f7e0f5805301ca02ac113809105d6019415982a107be2fc443987cd16360fc488b9265103e19d41bf89348f2734e410145a18676014c3c981cd01ca3f742d080bd0176416c27880750f1600f4244904920a226ae3038be289e3039404882eb00ca13c22d0c33b00a604f44d5433b86763da222bc095043a07340728ffd05d602d4075804b08ae058404585a1178201a404880651f1e07ac083815706fe207c8a888bf09a2034c187906109b2416a5e0c16b094e417222bc457185e0014075821d1ffa303c0c78bc1039a41745f6822705d60a843e691b117e9115e10e8ffd185e2f047fe821d17da115a617c0eb0b412f060758c0f03023e3a22bc06501ca02440e682eb044e0a8458d926509a21f348d8810102861d1c28c8457082a41445e08474985330a409349c7916e01d216cc34b07590b5e16c82d70e4913c63af87650ece20ac4e387af0fc20fc427845a78b4e124c1f8878b185b271c3af49ab93560734072822700ca0ba404882a110e630b43e68b1b0c163e7444391b124ca04043c5887d09a2114c23f851908f64232616c2e901220a845f887cd1636221c93284ef0f1530a68ce8782983b20ac8b84c0f839a089c032804b011626ac5e0c0e505d202441508b1b24ca416c26a849f20a1168610e8ffd181e05845e080e5039a089c03282e901220a843e78b1b23221ebc9328f69036e03f410185a10355303e025821d01ca07347fe822700ca0ba40488c0f0096022c10e8c1d144e05c482d905d09aa12748284c0f917e49c46074c23828649cc0d54c1d9ef2135c7bd4bcb82520b7e2c5874a843b087416f8bcb1ff9304e4e3875f171d2f2e070822705d23ce415b82a124e21dcc43b4b8f80ea00dc79c49c7844e45fc135837f07c926f615b8037138d1e7e8a88bca843b08747e3426189ae3f5210ec2df01c23ff41138091016a0794076826102c208748d382b30f3d08760b080ed03ca0384005822700ca0ba404883bd1ed203f40b281731f1e39dc82e89bd1fba2f345c7821d0b76173c82d905f0e4a076426b84c51056304c8244b8f83ca01545e6809107e2100c1ef87250566198c5c78bc907360e5c0ac83770a5e08bc1314c1b910e01e2609c835111523ee212847684c3038411382e904c223ec8d3818d0566)) (q (ReplayFast.packedGroup 6 0x1fbe76b8ef0802b005400387ee9db70edc19c84129d5f01ac0348eae9daf122424790469da31d7c8bb845e9d9b009c00c860508953b2633287249d83362c3af826910553afe6bc8d8e9d7738a41914819903210f275bc0691df13ad677b816b1d9d3abe7558eaf1d9601ac0348eb382c63b3a757c06b1d5601a476c4ead804600640994eab9d5605a40b78f489d573d4c0b28f80828f09cc8b081469d5305947c84ea787ea3a8e40988c09d43006401286630cce098a727ce4f11953a7e037806b00d23e3477881691f8935d66ba83749d3b01ac0348f911dea05a47e448258eca2094244845f001201da44cc89904d93a660ea81d722093a4e36786d304713a460f38e8f8a6606240ac4e8d882e120c22f4e8b84463a2617c826c983713dc60d88389d07012c075808a9037134c258843d103620ba73cc4eb08ed36f618592768f4b0bbc06d91e8800b0ea415b87a5035200140088dbc8f4b1e948c892710ee22234003809e9b7b0ba46de4e7583aa04040a34e6b81da02aa734c50f1ccf10d436a4e6382fe0562611c2f104e521ce25c832490b7075408081b702c6308a344c0930ca2089c44f826d10e61f1c18d885b0d11397e68c87089cbb157c2e84e5b996616645544e5990c21f8a72ac2130bad394e5b08aa30246288a728c7370bb1393e476812312113936451886b0bf5392e37e86d49c931cec86d4e478d620da2722c5df0bf53906286858f1b02150271fc1e51b6d38f637e85369aff19b42ef8d7f0ca938ee2ef886910c2195271cc66b0bc6195271bc089032d38d61e483f69c67102c188869e9c5b413c77d848520b138ae7718ff9090a3fea436c86d1125389e2ef85fd1af335e44384e2584aa0df2711c41d22e938862b08df692ef084420948f191e2166448689769c3f4294396465d8cba1c9270ecf531e9a06e478d4e1b91461f949164e178cbe366270ac5fd1c27218c3f44e1191461c12707c34902460d9a393c6f90e4d215e26f868b8d16215c45f4e0b87a20fa2704c8a30fca4892486c09b012e164a467c8f1119e048c4864e078de243f26f9c3b91be51fee43387fa9c0b159c6fb4e038bbe17f26f9c25505c537c66f88df29bf337e47014dfd8dca37f2701c0c10052057c6f789769be337c47aa81bd1e5d37fe87c88ba9be737cc7d1475b8eb60e3a6fec38f0e0e1d6e3ad88ac9bf70a2c2094d578db6355a6fcc59911e137be04d80971bdd36be01b8daf00ed37de37a870e9b130edc6c44df58dea159c44e4df39e9e070c7944df1836e06e478e4def8a1a165211bd15b028108d611a82370da937ae04882e9117d16b621285ac9bd3360c9314de585ee077c8f44de3825e0df26f0c1e9035d377e373872c9bbb3dac2478f649bb713ac23d4dd983ca36ea6ebcfc5204e40ec0f283011ba70ffc1f24dcf809e022a45ac8b51141373685687048f9f01ac3e745ff8bbe17fa6e4cd070cad371634f87571151215668c90a08ab7156c42a87688f9f01bc29f439389aa12243e7846487170e2c35683929b7f16242584dbd856e027c920924e9b770c041f24db9808e04a26dbc099060e034a6dac0e100e936ce3a187609b5f1d843b688769b5b018c8c54dab81e206440454da58be21bec36a43dd85e6089c1c2827308220f723bdc2e9063e1dec9274da38d360c9a6d0c1e7021e057a6c0c4e71b01367e0e791b30289367637b870e9b3743d44074d97853219b48114d9587a244826c9c30107dd225644a872c9b1f17742fe4d8d8c2e21144344d898666104a6c3c25506e9361639a87249b0714342c8413b821206ba09ac13b003a04d24d9c66d0e591cc636b87311365360621684769aff17ec43688809afb1ac42ff4d798fd60d926bac6d10c110ec61e183b09ae305446b5c6fd0a8135a637e83a09acb0ed412d837c9ac31cec2e84d5f8e6e1c926adc34907920e3a6abc3b50e4935561ab83789aa70ed41bb4d4f8ff243d49164d4d8dfa05441d046598cda196269dc739067e104a698c30707d5348640c88369a3b1b6408e4d1b8bde17b40194d19a47a0fda68bc34b0765343e11682aa9a13024c0488cec9a0f22944404cfd8666102a67ac8a50e0d33b62ef865a98670c1c90f4c13812a03b40694bf58e46131a5f6c425092a11d24ded1f724c524ce3b688208fdf11843e7c32900f11a0e8ce876a8cf3043c3f9460f83ce043c0d745878ad6174a278c09f09e2080a292c115035d0eae0ed838502810e9607082f1044e26f2192c50d0b1d0c0e08482a583c206ba130c0dd0086028a0f6c1af228a045c2c7400ba036304c00541ad8b9e1c92052cc2f2191002e7d883031ffa30cc00581ad014a07ac0f640a5814a0bc4032809102c207b4083815920be3f1c82d851903a6135c2e3822910a615fc2d941ed9f8e05a47c741ad814a0bc41138065012205845fa81ad027a041c0f6907b1f9a41fc0ba84d70b8e41f445f822922a249c442982a50756207c4e4837f0dde0e3c0ad87ef0a3214cc2d990730b0e183c8cd41ed844e01940b08683074a09841bf817502b607b4299832509ae13848464325a12a135484741eda126135c84c41ad814a07b40b081ad020e055c1bf83a5207906b65fa82f1044e0194048832507521a0c676810102d20e140d685251fa90c967e681691f3509861308fd2814b3da40b78fc680173ec405280f51866) (q (ReplayFast.packedGroup 6 0x220a6dac4d31b693aa60778ea89d3b00fc74e4e918e723b6a731c1e31cc536f60f58dbc90ef043c74847c187924422314c0630c511e7606b887683671c440d9802f228a033c93181e900f9009e034806f0f3a009c3e04f79860e0aa2710c7331c413d7602a82629e8f18e43258476802b184c00a4f41811e024468b42c1848a0b0279ac8a50e093cc62b2853e9e5f0074017844a9df3341c3834ef3a2b201d244cc6d30745118e20b84628b4f05742d3819a802b005444c4c23844e308a775c6ed0dc61ba46a04ee5943e16644ed4edf9daa32443358c969dab19cc3368c8c9d9b23743ae88da9d8f088c17b826a981f01346074ec58be600ca73cc7390d5136d620c84b08faf187473c423384661f5a347c0391b691a3634680d10d1d3ade339872d11761fc4437838d0d62185a6c6c5dd1b1e19cc6c64ea985923a3602b80aa9043123402184d5082e3aa4746881910413aa6246804301ba1524690c43d1a4213da744c5490a9e3302726c051094a022a6f5c2171c9208526ebc02108e931be37085dd1c9a1c125a3cf410e091ed63098e888f271dbc3da824c8ec71af435b85408d4f164493145a1807e1682352c7bf04d51a8e3df826c86430714101424fa49e49c46f5421f811a024c79a41ad818e02e410a405f849e017c034879300d606b476784891d5106b6127805f02ca0c8402f824f02363abc0b080c7017208541f8806900be093c0b2847f0e92058408d8eaf1ace3bd40d6879309aa01b47718ef91e6207747638ecd080e1d8c77541ad88fe2d1a02fc793049e01ac03481ad1d9e03ec77a848109aa3bbc35381dd0a4e31bc775821f1d6e01a40d6847f049e01ac76780fb1dea1e4c26a84811dde1a9c0ee852718de3bac352878d0eda375c0368ee31ace1d2406480b900be3b345a38edf04461d0c20e8ef30982101c76380dd014636b415986a306893ade0d680690f263bd42408ee51ddd31be034806b1d9e01b477182eb01d23b946d646a7835a3ada352c1ad00d21e4c127806b1d9e03ec4618ef8843f01141468ede835b3b540708793091240ac76a80d70f26122403487490172006473d8f3b035a1a943538c6f0e4906b6762806f0f2612247978ed501ae3cec06f8f471cf601a43a480c901721314203834505a606b410f4f378f72093276ac24f007201d43af919d0f261224127806b1f2203ec46190649d87098c1494dd780d2093c08d806b0326232a461c1dd0a4e050a3c9c24f00d601bc7c68ec302ca00e482980e31daa3b0c127806b00de3e340b280fb0f26414c071905703ba135c46183bd03de46740a0837f1bae01bc0368ffb00d2017c012831105d620ac048808d20323cdc14982cd0595230e035806f1f1a01b47fd805f073a40ec17b8385118646a2798c0c70172006410a8217015613147244f2983ba05024d3c31907f11e4e03787931f8926460ed8f308f27269c76180df049e00e4037806b1e5226443c98f8c934f093c4d381b700de3eba3c9c1cf0f253c8e0e780df0f253b0e03780691de126462e389909d3b070c74e4e9f8122089c3a14e9d81b202824d3c0c7004606ba2d0c1c30b411d8e046805f05d6036c761913e849f3a74127832180de01a47788eef09023bd2065c71b099d009e06580c700de01ac034802700461b2c36087110ec649ac89185410a4e0c844d3479382d21e4c03a4e9d9d3e123c74e4ed58ebe01d274fce9f049e01bc8234ec191521c2274fc4891d3b093c0378f2e9b3f16cc42c87948ea71d4c27d49c5844609aa4d4c3c31b2d21f614c909e8e1b19cc30a44218ce60f246ef43839d963d9c2448f6a849f01a4762842108fe01b4035805f049e13841c18f6b1dea3e447ff81dd0a4e2d1c74f8fdf1d3a3f2401d80df00ea1d7c8bb919d028a21f400680131d82119a1c1c421049e138423f801900d23b14037806d00d6008c2448ecb1dc63b3c7728b471d3e07742938ed901ce171c1c185d70e3a1c344d481370aea3de41ba49a98a86017c0b085631b3e26bc7ae89b0870701a474f8ed900d63b3c29381dd1dca01b477184e10a86017c4d48ead1e4605842b38ed51b3e2714080838302861d743ca88590b6d093e762806f1ece414c1278e9f831a3ab2127c06900de3bc474f824f1f893de636986c70a813dde7788491208d3dce24584831ddd3d761c1875c9d8b01bc7628f5d09163da624490629ebb41547abc49320a53d56113889e93930bc44e44edd916a4862762c06f00d23bc477b84871de93b0e0648069004a0acc1558edd1d860ad47624f518dca3d3e8d590fe9dbb0adc15d8edc8f67008c00c81388843108475b424f804e006423f844b0bee037c037806d004612247fd8b471fb600ec1118d8b0ec21ecc127836102713d1e7e484891f89108603790570912419220fc7e521fd0e26319844a8707184c17c91e923c2119c0098421083e1d041c483831e8b1c0c7a0c6b511413ce636786c30a793cc617b91fc9e5f414c795c48520952d1e0138019168d3ca603790529e47031c09d499180de264482b4f0d8dbe1caa6cfc38505ee367a4c8c4f31e1a264278ec3c322353c36240848900d23c747864f1f883a12c21e0c3c107593c76013801908fe19042254f0f8fca0d92784c5dd0bf5386e70d8708816b028405a81289dcb01a404680931d8e130477946a385f20bac77d86a31dd5) (ReplayFast.packedGroup 6 0x152c651525b986e152c61f52599936152c63a52559946289c2a68c7ca4a7329c515854d1901492e36f86e31a01492636f86e517b5490e14a9242a48f1a6c3a94cf98dce33e2921c4ab0cb549062128478a477177c32a5235a35a1c0a919c13f1f2548c69068374a45f0f241fa522b8cda37148874fc78cd63f1a911d24509f5488618c8ea6978b1ba43758bc49d473a8c396521f8b7220da90ec7330ada1c3a90dc547193d1ab635685fca42f1be436a8ec58be23b128bcd1790065212e4258528a4273ec48cb48b58dbe22d2760cec10bf9484617680e9227d44ae39c912a9af3151c58445ff9af217fa907c3190d42172c1fc520d84a20964019520586921bac3cd511f8dfa447a901c65f099d426e2878da48fb31f6484d51ff81d21dea8fec8150ed53b064318ec0a3f709641bd424f85d2093a7a2c6e51e8947de26f84b0a15b1c0c8568e029c3f387c44748538452214c2d94d2f85060e8a696cd2d1a5e34ca8f7c66d1f7933a63088e028b47168c2d28ce8945f168c2d28a2e9f7b3ef45bac5df0cad1f663ec8e0290e32dd43358b768fb31f644384e139c26380a8f5c34923cf091471351e3a3c60fd26cdcd9b06cd475e3f287968a93475c6398549142d46be37191ae8aa7154c64051e38eae20428efc50f0da9476e3369194a31f463c81351d9895610dc26351d78a8a154c50e51d58cda415a643c6e7190d474e18c869ea3a31b142ca51cf908a223a697c66b1a5d472e33686eb0e55472633683192329471e45488650c2d471611287470f9a493a8e1d1910e954706336869ca37f0c643aa4dc99b921c128ddd0e50a6d46e6375872c9987330c2a88c82a367330c2aa8a2c9d6f1bac75b51af8bc619ac89e4feba3663fac8d751b7a366321451591b59d12329a8d9cc9d1982152c63b51af994e151464051ad8dbe1b943708bd6a34b05641ce51a38bc619ac32b4c858aaa151c2a88a189437286c2a785571909286e50d854b146146862f78238972b1b943718b94a33f1b7c88c51978cda3c32753cea70e5946566e29218a32719cc34e518fa4322284852857d22b146362758474a31732f42cd8aa6a313048c1b5518788aa1c328c2c2450dbe44b490c46ad8d5a35e28c1cae51c1e279a197c32f052533962d18ce4a303166c539517b824607d43f34d378bc634da8bcc6fb0be61b52694cd130b2e34a2679c5ab0b4633ca8b8cb710bf945be90384ce99df16ac6774b71a15a1c0a538cb710b3629c22dec3c922da17242de83f71d4644228b6c3c9214241f445085c1214a44228b5ccb10b322a9a8b4c59916b9453633e90cf229a377a7d4c6611f511d563aa8704a2b7456c65b5167988216645475165996a166455551638cd20c443545161995a1664551515da2ba16642cb8aa0a2bb32ac2cd8a9e9b9b3734722515b8b2e330a813d027219d456633e86e70e553d161a48f44a2971694395513d88aa152c89e5147910221bc30a5143914a43e289ed13d0e0d450642288a0a27b22a489dc8650c29385612285dd1c2a437289bc5dd0dc242ba89ac5e30cfa3f1a897c59b198144b645187e506ca1ac4857512b867e102a891ce1306d544862cd8b5ea237166c66151158df60e8a882c33f1cf1440637c846f0a6d43e63708704a1df091486ec34906c9399e2198e66a1a309141b550cf8bc619f432a50cb80be245a861c4e51a3d42c618882dc8fcf0f243f3509d886a17d284cc4e90d51425633e8dde936b26d44604b9784ae0b72118cb971761045e21981170462498a4a7c3f30e52253a849d22d06ce0d245c24fc5876e3f12847c0cf07d927760fc89dc99cb1694672508d83ea41f267ac7f90dbe33d26c2c3b71b0942060fc907f877e21524b3c05f12cd41f61e48854a0f7498c0678156a0e707a41f550618a1e00ca82fd25b0e05416e19b82e4a0af1bac1e4872ca0a310d49314ff18e6e3fc25a3c5e30dc22d1a825c3c3243243ec16c5049a45a445490c4ef98dc23be471c5047a0363ec67d888baa06f158c29b50318ce61d72814c1e722851f9e3f390fea04f1b7c79a8880a04721fc448869c9f470ccc7d1501b8dce19cc395500fa01e335a80ccf710d363daa80acddd1d95403e3398cce991f19b433e8c8ea01b081c2064d2d8cda19f469650098cda19f46684ff58b46169464d4b758cda19f45ba4ff1866e1aa27f5c5470aa231ca7f4c5110da93f9633e83e89fbb03a42364fdba47a1c127ecc7370bad3f562748e789fa70f0c39645a78b4e06626c2c6d71b093f4668b910124493f363358cd4916b22d43834fc788aa18525b6d10f0e061b8c5b64fc586660b92649ced519253f06336875c9f7b219c45e872c84bf112412f86089f63229490c4faf842215d27d6c6731bbd3eae0f080d29f530ce473c4fa58dbe42ba7d1c25705c9254e02f89529f3f327c2a28c789f3b15146514f9b821204e27c7c54714393e2619a82e49f070f448de924b0e593df63398e0a9ef70c243494c1b81c6306a002c2ed000936563758d9489e303642784bc9820e2f222d0c0d90b411c36373870c904b038c412481b8832206a3d2c08d0f49368e0748da29bcb01946f243dd83b60f721c9c0e3072532260ed8c8885ff038c17f429f81c20a7a76dc04123dd3a7e0328e9e96370374050488d81ba2c6a151c16f05450bce179888c9113039c444488382de)))) (q (q (ReplayFast.packedGroup 6 0x1443a253778db21d129bac6d70db64dce5b48a2b02462aaa9b8c6b70d7a01ac037853ca623011c98850a38dae428c67f463581d218d29b7c34b05320eca674cce9136537262f1866b1b9142c61df909f07ea0a54858536d86221e123ecc2990fb14dae12286aca6d303846c5536781e2085a944d28900650d361a68366914f0fcc17688a6a6cb1c44392484b8dd2212c3975363a4d6109c03e536187a20d441d6535f82a2065a950c66d0cad3e863bd8b749e4f4a847d08f26a4171364905535d8f7e1db476d535b821204342c852a183863c9a634c2f704e12fa636292a0973b31a45f483d11739005627180148f03035c03c41d183a2039c3c0535986120ac2885d09f077e442a796c73b0ba93c9e79681b71e4d3e860de8fa08f27010415d87931db54d5e1da84129d6b3ad40ba81691f2545f68be81aaa6ab00dc04f53538202050a9a8c10103554d3e11a82aaa69b20fc27b534b856e0ba418f5349846a0b2a9a3ce29063d1cfe0d9873ea68b00dc03b53438956163a1d7c351075d4d0656c922d15e93c96048808f1e4918d617786348ef7089415a877a8d470bc4351513f81220ba415a913ea67f3fec1c2903aa67b20743ba533b8c9a3a0a0f3c10f03cd04de0268136a67305740ad80bb003a022a23ec4e7085a11f255dcabb18ba28540fb8a9495774ce455d81f5148d4ce60ff81f913c11eae24387aa9d3f018c03283908d473a7c35153379d060a4a403c661100d4cd6083815aa25b05440cc46ada25a1aac356512da25a1c1275dc0e11d7601e2999c5050e854cc602e8262a65f4aac019812d06ed4cb636986c70a754cae9348b169d571b6c755486d8d3a21b42fd532987d23b1c8ca53279d8e26ca719c6731b1e184443583bd112238ca763c3bd1d8d484626b81df24214c961f18408a6470ef4132839ea643219445e531f876a114a98ec3b52637096c22953198d3e077c1ea92ee8c233eb43088d8e8487090c91252ef81d2135c89f47858bbe218c43392ef0bf9103e3368785081e0c448ca51098e22355a811d0230ca9425e26e84d709ca425a6ffc6eb1bfe4422905c0e9241537b60308deca62f077428e92c0a62b026418280d2a627136c20e845e880703f40e681aa87fb100c1fe8724a623105c241843ca60b4c14406530fa0020e14820530d81c201e2985c34b233d4c261df8d38922f01bc035891f122e3cc4464530784d2185a4a4c9490792247a982c7f71a714c0e4bd93018b3623b269cc34b075d080606f82011a7201da97fc19d23794bf63fb8d16a5f701b403586d10d860e8a97cc34b0d694bde01d8c1aa5eb00ec979c4d5183536ce6d98078a5e30d441df838ca5df2dd411d829505b93b1e188840a900b088c4028ec69f470edc7d1500d8e6a40326c6c6e71b19209626a88249b470bbc6d152e982c64ba2976c3b51a75097e333825e9db7036c76d4e63820e398a975c6f72439215e0498856a353018c8d44e99839a3a6247dc4d311f5031614d80c4915f023c45752e9839e4b02973c48f007a01da972c04d0115361e1dc8d86a5c70ee439252e182be4b7e1ad83769a33346438252dd86964b6e09191189b37366c81252d9811205442b28196a5af3db477b81651f251a4e05e80bf0d254b5606680cf0d254b4e04b809b0b2928be517915aa5a3360426352cf82a614ea956c15307454a2695392aca3bf05241d1400581b60012686c3c3168133e636f8cf893e30f0c4f84cf383c2429a675c05b026d31c66798ceb1a1930d661a8c709dd71bf48ef4eb39dd64a22755c3571b490af614c82bc9cb33aac76c8eb31d951e3e72c865681631e3c058874e9fd31be47f452cda03e40b415b8f3ca587026c9614add87920f0c56e42fd87860eba156c2fd0559392e2868e4aa5970bf41554785877a0fa20f3c1e702b102c68a480b1056e1e1258dc04316354b2611682aea58f079c0878156a58b07a485352c3884e00ca960c0fb02854afe18382b0a4d749ac03e52bd87460e7c0f5815899f33bac67c5039861e1a5a6adc6eb1ab530d661a83bf17b940961e183f6a0270d5c725429f9e2e409481c829f202520ce419839c8eb71b7c3ad910e97431bec95386d4971b2e345d052bb87862dea95cc3bf18614ade01c8076990b10949554a1b990a286a95ac3a32567044c36a52b1817a02ec1f552afa05a3f8415a901ea54b4a9483252ad8dfa3fa2955c35906b600ca953c35d254d4a2e03680c925154aa605e80bf0d2d4a9e1af803297df285c2aa8c768d130be43444ba197de0f445d04ff587464a9c1cf4ceb8b4a33aa518cff51461154e515855319814a9e18381eb07d54a968338729207d49ee93d8c4ca5471bf4288835f0da9330e6618ce0a5431b4c1cf529d8af235c42b74b7f87860f245bf4cab82ca24da51dd041205a0fcc7e54a09877e2822518cc9d0b5632aa517ca2f147616ac518529b8a2a165294ccbe107a22e4a5c6c3c907862e3294bc6f725254a56085810d0da92f1636f8bc4a5270d7c1cf529183ca0faa704ce0924314a361e18faca51701ac06383eb07394a263708cfaa50f3ec4786528587921d72941cca9145a1534641527f851a0dd293ec54f145149ee61f854f141949e61e483e8a4ef27bc2ab8b52a4eb2c042ab89e2a4e731f42ab8a26a4db155c50e52699612153c4f152679612152c580525f98fa) (q (ReplayFast.packedGroup 6 0x20aa3d3c161026a3962115c9f113fa0f241e889fe8013135c06e858903561e9c8c8822b0ee212c400480a0971f039c5c753c5876a444a9e1c5531ed916de2e385b6a783182c23253bf884a11d29dec83909ed4eee01e848f1e4d4ee630e8ddaa76f061c0ac53b589123c9a9d9c24d0f721d9a608c4d50902304270ec4251c394ec6869876500f54ebe1c2826a8c57189c31586d4a75b1da441f888a924f074c49353a9807a306a959c4d905f647a23d5c4d50f55437e06f817500ed1d06010808a84e712043cf4147846a0ac2008c52708c9003e0718dec801b076c0318385001a47a43a09117002209ca006c00d001e051a7eec69b1fb9422e08892b2924f135c4934f818d360c8a7aac01d1b553c9e07180789e2b02447aa4271a1be09c2785c0e909b21a6c27d4e1d892e1f5a615cc2b1e1612248454c2b8902121478a45538aa62fbe5f785570aa228825ebc37522262e7602c8132970f43e48a093a8970b3c9c70e4aff988a0f0c6014ae9973a30ac1df8bd695cf2f4c63183bf18492b7e56f8b9b07a22f9a56fc3c907862e1256ecb9d07920f0c5c34a158a6214b436a4a0994122b7c57483d115fd282656e8ae7077e2bda4fec9f1141228524f8c9f113f93b667e58ed902da3e0261acb8d18694eae8508bd297cb2e641e88be4a753177430c53a7829e065a9d2c6fd0a754e8e4f18a5f02462b529d0c1e302b14e7e38c86d70d7a4a762eb929c8f6f162c3db4e5d9cba3ac26d7c0d71b5d4e7602d8138a6ef015c9bb539b884e112a9ccc01308bd27c64f889f2a72f0f0c9824b8387860f245c153958906285a95dc3c925754e1e5df8c0d077e313a643c6e9190d43866ab813492ff016c870497192e2151c4bf510b8632442a9c2d0a121f6427a6f9c095013237ca7d1c6651f454e067b58f591ec23d7c9bdc0e90ef54dd6014801b02654dc67e181691f15388e0b28f629b370d2c6cd41a189b6388a0cfc19f034245d28e8c09b012e474267ec7391aad272e0dc820292770edc67e49019202272c14c893aa6bf36042655305950e166c60051dd8a26163a8d5cc430b362a3a5b8cb711c89454e2cd8aa2a1472ffc2cc8a869aff133c2658437095635fa751c4b90b1d0d9e1dc825505b90d3e1e18ea3204904861a7812106cd425e1e1930520493cb6255923a9e1f03c46e74ef39b1e185c11d8265052539de316864e9cc303ec0ee81429cbb12247524d7d90d635f47874d7781c603847304d739c520c9a3a8c6e523564372231c6b106c90ca6194931287270e4c2a186d90d6e1b6c35e8e5308c635cc0b993750aae1d440918a970c7a192c5528aad1552177487c88a910ca1c3422685368ea31b6c3a84d738726276c9c08d6f8b362882285c50b002d358e8a985fa9abb1c6472e475196a61adc35e8d67093e14da344c2451d7d118e36d8a1d153a048c5ad43938a86046c1c984630112065c0cd86891ac635746b787210e3218f4143840b06161d4413e4d6f9ac635741c9811b0a86118c04481970e421c641cc82870815358e08d854308c602240cb8df925b225c26aec4630a860e4c044811b03361a2431e821126f61adc35e8d5d065a0a4c11d85370db21c8438c90a31942327c7198ca89abb118c2a183930112046c9b8819b032e078c106821101a6357425c915c9abb118c044811b0a86065c35e8d5d0c1e16526aec4630112150c08d8393033608448ae475183c61adc35e802d0a6e057a344c463011211fc0b093851ace39ec023807b0eca211c2ac85c31d01118e1c9937b0a861b6439087190dae1c7c231806f0d12021404093770ea23fac327828f052211cc209840b040e36dc16e916e8ea3084479646898a86046c36b81970336078c108820d1fd64d7c0a58df90dae3fac03786d90e421c6432786230c3a182c239847101a60cb42058db7035e37a47408e2f1d0a395c7218de71cee425c0ec868888c70e4c2a1811b0d6e1b5c35e87510336084423147518e421c643a88d598522104a3a8c5430d6e1b5c35e8211030a14f47f5439387264e1c040875126ee1b642258427082a4dec36b864f051e0a24148860b1c3238bc72b8e731cee088c17584db04da477423347518ea239c42468e7a8ea339c41c9938726f6058436c86bf0dae1b6c6398c8116a631e435682410bf20d8c32782890522182c717911f1cae2e8c17586e504da1c143df87c31146211c8cd85590b2e03fc20d87508c1b0bac13644638a6e3faa1c9cd6726f64e1c306816108c60e4a6a5c4d509ed0e4e36c86d71ce2193c3058d4b1ce60e4c73d4d4b8c164ddc30e862300ae01747428e2f1b22386474580d71de5118e08d8543033607bc6b3937b270e18340b086d90dae1b6c2488c7319022d4c61b8c7900f64d7c3af864f17461ab48bb917f0c164df41208463078a39cc13686231c5d183636c86d7006a001c01c803f008e01146b68d4b1ab2193c5f184c105060a343058d6f1ae635746b18d7709b60bac243860d08c94e4e8bb8816a723135485c9312a71f4dac586538da6d6297a9c5c0d701414e2613e8292a70f022423f81611ace3a0401c807b1cf61d942e188470ab14e1624b8e70a5cf038c9735371a6e225b29c1c2111a754dee9bd93818a864dfe38c85d0a6f7192c9bd537d8dca34629bdc63926f6360435e858f22b94dee2a186d71fd61adc35e8536a6f3) (ReplayFast.packedGroup 6 0x46aa88dd11b155950a63268ae70dea18ec72050f78a4a43dc0d74fc38a1a3f0aa11c1f51b3533d6623867d189118ae67a8d38874f1c8438b862b074d4246848910ea5ff1bac38388a31b061fdc97f5415950e048c5004fc3a82a163a42dc3bf06a2216c3e04ab98c560e8a520cf631f86058c7c54a13850e497416d49df8dbe4b720fbc1f718b62ae40fa8a4083f3290c50981f913bd50562868d830c1e14e29fdc1b720494f3e1e188b4a76f07a429253af95ce39029aacd83054a175a573c60f1b052b7e56f8ae69a730f0c69c41478d8e1afc36686d3028d4d4e1e89226978f1b9436f8bc69a4f31c469349cb839a272a44cc1df11311cbe373942283ff07fc39751dd85ee4eba008c4e10021452e374914a897712ec8ee534b81b64d2a002c1d700093c7e26d8f1ea68b1cd4a14427389aa09ca98bc667279d4c561cc93fa85c3078c9db40b185c202c295ac65f098d4a0606b9344900f0ce44034781806e1e02929c167262d100e0db8402a21b01b498a4eb38e023aca792c08d1e4942261af92b4a0bb1b8c89e48fb89a223ea5e4c01d1791404e36d90129c971c447254eb38dbe3aca7eaca2124a5395639d8e548b1b197c7ea41178b1a045a6cfcd9f25813dde3e884ca9ee7016488649cb81b2272a43cc1d526a51ed615b935488c3018c0ed88be83e7088c3da87c71052184c2718c11209a3dcc79e81f308fe118420e88789ee7088c3da917f0ebe01049da8ef726ba3c2e148902c83e7088c3da87c71052184c608904d03e621e6260905c83e7088c3da87c71052184c7bb91170fbe20fc3df82f909c6019c20e915f10f23bdc8168e8301d2368c7858f73113e07cc7e54f7784461ed43e388290c2602340498f3d20ba418c60884c120993dce86a81851eda3e4c02280fb0e8521e63098e8b0f8e20a443c82911ded226617d928088030fec20087248e531b1444c468b83be1ca43454d479a8e3dcc6154d479eee351c84447ef8fde414a548c663088a131a508c7370ba1277639a941483ef27740fb81ff152127764ee8a108e5f409491e872ea8730c5433b869ea86f0efca185435827e4f92a19c49b0fad197636c865c84f709ec11c543186a2381a6e2cdc50e0950be33983e89e231204788542d84f20e72a15c6730dce387aa14c6f30e1d3b2636c8ec890ab0efc1d781b710a948ce2a79232a84f198472453d380ae39aa9b8c5630a7d424691e90249e23177430a4d479e2242425cbc665076e0ccc5cb4d43876e1ce49e94d3fa0423cfc15b902e9a7b34f469f867d1a8534f633686731a7935066a08d490cd6351a8ccd3711dd9119e06b803700ea1d7c8ce9177011a01840ee84e11186149c8cc8013028a09a42335425a65e04bc88954238bc619f430b41ed83da164aa10c5dd203649b6990870c9aaf1cec6ab4e1f9c3e1a72436c67310d92886510854b24d9288650b854f18e515262a48c771442153464e541f80b6112a8ebc13f23ad448e8918d8ea83b0f9c820541b9f7e3e140b48ee2a8330a4ca0bc30b04f91a8e11386a2a82b0ed4a09c3750d8e1c3aa08c6732329450e2cd8a5e841b0834a044ef386a2466a2a8c5dd117222ec435886f1de5120e2418b010c9a2c5c31e8b11163219cc2a885c3250d15468c991431125120e2a884f3162e18ec3218b11161e2c642ee86730d3a21b4449848310de1c3227cc4d509f14cf6021843d267a0282a07c63b1809391e1228e4688c7091443587e508c617f2a06c06300c205ea2e0c3c3221e22d445685c128191cbe2aa910e8b930f0c36f940b0e5e22d446085c9281b204c812485b9bfe22e446087e50fee204c42d922ca81717046c1819d212d216e812885b05f9502619e8412a80f048c54754058e6a0ed420651cd8dc24732642c06f19093b8601b804100863b8200fc01f005a04ca401c0bd1005500e02d8456a8032a94512812316c54ffe02b8456a7fb19b45ba4b7f96fe30fa9fdc1eb06160f92498c3bf07a230f247cc8f9053224c26dfc4dd1b7d3b469da84d51da1068604981a0a7f309d488f53f78532468a830c10d20c11fee32b87fb075945e61ab8eab22f1475e091817723ae43fa9facce308f14fce55d82191f954fc636d92ab24d61b5269acc711a69391e43587e51c8e17f26afc65f1abd4fbe1df81f526f9440e86e910320ad4fb61da837ca7d70ed498f805922254fa61ab812f06f135361ab8d4ca7cf07d472f53e58e1205dc3ac88aaa7c70d5c88f53e18dbe32da8f1d1e30d3d4f7e33392e2a7bb0ee412a845292730ed41ab931f1272102a2c3c20f0b0d4f6e554812316cd4f6654f812316b946d624d86231b013a2674491b50aaa32727a5c06300ce3d2a9ebc71b0e46102a692cf911ed6059477a4d018b3e3402685cd0b0b46349296bc1e126cd3e3e7c78a2a9d9f4b5c9eb8f4902e63b3a9ebc16d02ce3b2a7c7cf8f14414f5636286d307414f4e19c840a9e2f3c5c78c87291e053c46615848f1e213c5604682e9056e347a436c5dd10d93b661788f149d6b3ad476c53d1833a0ea42ca84ab22990da61a5824526de0a6416081bd06d14b6e1a492daa79f1c44971c6db25c54f36335869ca41348241f553cb8cca18229e4c0e51a3d16d69b091bd054216d40d5475b87a20d4409f854f0eb54f1e14c9360a25f44bc55549ff8e36131a4fec6d10d860e7a4f8c4d703be))) (q (ReplayFast.packedGroup 6 0xddc1ad837d22263dac04f860f1f6603f41b08e2500aa3cec01f81bd01b6001480e8d0f019a055c0b083e4813f027c154862906f90aa61d5902b013e0aa47c883b9076a2f3473592071fbe355400e8ef51a4a0a947d982f307ce40fa179d3690ebe449c07089911ffe08cc80e8225056a0bca1d5c09f05523e447b5923f06fa0de46aa83b9076a0d6490392cb1a4a40746ec903f19120a1c7ff409f85523dac79d809f1fbe0df41bc8d5507720ed41ad8359054a3ecc0de83ab20564b2c80e82b914b2296c52e83bf1bb240fa1d5cf6b1e760aa404f837906b60a947d981bd0d8e1b4c1be83b5077235547ef8f9106c20aec1d58a5914b629741f983bf03ca40fa04fc2551ed60aa47c8809f20560b1413f901d1ffe1f748b98c89207d1f761458d24813f3dac79d803f011a0aa47c883610622036c04f822d0466343c16583091ffe02f406682e7207e419c0ed8385105a3ecc0de87dd02c20fcc10b83b50e76102a3eec0fb18521f72416c2a91ed63e4407d852506ee0ed41f991a9022b1394832409f9e76036c7b5803f05520d8480e82b7013e06f47d982a503c204541bb871d076a0fcc416876f014520b6443882d0d1e3bd2416c1e101e2086c10a81910ba10fce0b092011a49027e15b80db1ed600fc7c880fb013e1dbc3c3812702c234940b38f0f094e418a154cf6b1f2203ec1b08fc902c60aa41f98f3a88a33f7c1bc84af05720d6481592cb20390aa622883b900aa0de46aa8fc9240e064c1da8f6b1f22058c4ed81b71f6614940f48a0a80ab015415480aa88a33dac7c88fc906c20df42288f3b0c5301541548255015511460b180fb07e700fc0e180d907cb049c3c388b0855303b47e48f6b01d63bd40b7803901de40ac06a836105523e443078fb301fa06dc0e6812722ae162c1f883f30eca40fc41693151ffd0aa60768fc91ed603ac77a816f007203bc81580d5017602f409e819308a20ed4154847f00ee1d7c8ce862906fe0f94505c22b207d220e3268572855302f405d80d501de40ac0768fc91ed603ac77a803902de11441da813d03260d841548a0b11060fcc7d99073207d11460e78f6b01f60d8488983770a4a3ecc0db915707e20fcc1f2903e855303b40758fc91ed603ec77a816f007203bc81580d5017e02ec05e83610552407404882e908a23ecc0db81270b161d94347445180c206bc01784510ebe2a2a228c1cf233a20ac974851908a211d48294a93851e3bd2545c03901be05bc03a4a85851e0df21d5c0fb01b600fc73d8e7d024e1e0c3c3919d0ede027c15b901d04664d247ff83ab207d2a0e04882e923d107ce8358fe120c641540f99000950334f46a04a779e3e316498949b5936a3eb253ac4cb1d1a131a3fac3bf0fea0eba2b2c0890aca44b22e0d2bb17f50e9e2e083a722b918ae406862b07ed1f9e31587e694e7155c54b4a71812a0b6a536c30f07d529061e189ed87ee48f490c49e1876e494453a49df945a2ab40918b6a8b8317042a189d491bf4f5418587288b83237c2e049ab80ba26aa25ac4b513b350ec54a83d114ed275e4eb941513d9275e0918b428b831c742e085d08e0f186c2d6462b83de17522e0c3a7077215842e089d713b229bc55589db21461b7c38388a30fca48b431593cf0afe4f624ecc9d70b8215841dc83a713b227bc0fa8a7116d127664ec81f50246366c85149d993b24dcca0a862b0346287a4ecca2b261628024ebc3a711c32ab42cc8cb68b8315841db8c4f076e0ee44eb8a8e874f0ee41db94290b820e9c47089d50a86277c54a8a93150a29b44ec834b280e467a4efc543189e275e5068b4f17c2277c62649d58e3a1742470c5c111bf1c742e4c5630ba10e9e2e085c90ac6150c6c1819d0b7615ec28c83b914820e9c46f88e113de28b4315941491c3048c54048df93aa237ca0a862b15590e9e52085c10b92158c2af85430772360c307819d0b7615ec28c83a713aa275c46fca7314d6238446f910f07864f3c84888ad0eba13940f881fb1026214c177924c93af0ee42e08d83033a17242a185631482183c2af83a713ae386c54649d78c562a1a4eac9e113aa18ac4eb43a79b0606741d389ef145a18ac50043a7874e2a065b581f514e342445a143a783ea1434538910f21221f9c8cf88ad16fa0d1c40986fd1ad60fdc72083bd074d29c670d8c0c948350a42e085c90ac60ee42af8d830c1e0edc2868ce114821bf46b58e410c1e29c429281e92859290609a83e7171a28ac7b1860f1f1629040b282a51eaa3bb22e4c71d0ba21706a1483b70772170488d8a810b3644bc54385c9151d2a062cd8a6e8b830ee45af8c010b821bf41db94292236310c6608bb31706360c0ce85088b8314342c8850d0c1e150429d849b0b81216e3708b868b831704286858f0c1e150429d87210e2e216a53acd3105b529c639087171571216e21684e70c1e46d444d93b707391706286860f0a76150c0ce94290772216c53885c116e62cec97f8b448b830ee48c083b9076e170242dc3b72852150c42d8cc114ea308462e8bd1261243ec8504a75a60a18ac97f8b9890b715ec28c859b14ea2a2c5408a93159a502c42d4a758b3629d4372870711461fdc5418a8d26122a52541c59b237a45b45424a7594ea2a0c3158a76875f0efc1d745c18b3629ac2e08a6ca8770f0c1df8a82a24344845375397a72e) (q (ReplayFast.packedGroup 6 0x64a12495d803241824acc0191d89254e00c9216929700649f84933803245e2491c0191741248600c8d1a89eb006427a490f80324cba484c019258523ce00c92aa91db006495348db8032483246cc0191c7d235600c8db691a30064609433180320cc2129c01904a5034e00c80d28067006401948cb90fe21d2464c6db1abd231e2cd8c768fe7206c34e47cf85321fea203cc770b362a5a0dac351075e0efc6fe8e9907ee04040dd81ab036a16720d2c6691e5904c625592b4818f199c6c240b998ea166454b406f8eae4db434f406d834a069c8ba406b9122474a034c0192461017e39190e0804f041c0ac4025a116056200cc9530c9a0062011c5e31f8d006600c87cf260225ec2af895280330094013806b00da017c49980190046031c46c813100de3abc1ff839d0fe60cfc4d6840712410096013806b00da017c49980190046031c46c813100de3abc1ff839d0fe601a47678d25260616ec05c833301560c442ba8e4f08fe3c6c01284a10e0a3b8445487570d3e136460d8eca80df009c06388d9118e4bec465805f00da01ac1ce83bd12660cfc063806f11aa1bec31686691d99231e46886e31192232c46383491c9e4462203c8ed0a9e4b6c48440278032008c06388d9026223cc4d7890f018e236c499805f00da01ac0348ecf1d5e150c0f783ff073a475c49140259266017c1998027003200941318ea11d5e1b6420348d99266017c1da88d9051a0df200ac2f9002923660638eac8f670ffc1ce41af8a9e50d2063d3031266017c0638023051a1ecc87181af0da61644476859912e91ece3d988d892930ed439d82110819250e3318d569267254c034899900da191431e82931306262411d913691bb4154800861320d5236602f806b00d208440c948d591b6236446e903111a9247e32f8cfc91c7048c4db48cb91c6232a48dc66b23a5245e26a845e8e530c54064450b806e306a0d6c5830a150326370866b1b89017e0d688cb2606032402f896d0e52245a064c06900d6254c2b5819903de250c02f806d1342032448d839d077a27b248bc9530ad601a4035819900de245c79889491361245e0f781ad12a611fc4a1937d122d154606f80e120bd017e02f89988193250c06480c706fe0f241f6855091cf4c3c7c941ad82c206b47568eae835b05840d648e58e6e22c2471c54f12d9154603588e31f16147c820405fa516192432188e50c9a250c03488e70dd6017c4b18959123e415c45e87570d3e0c4431d855112b9247e336895e91c701bc036806b11c5239e326896691cb193486548e3a67e3e62394c06b00da1ca40378d7091631984971482d8bba471a3f9c6e30dca247a183c2831ced051e183814689df19bc277869c8fbb35e458647b58eee481a3d2c0971f5518d626c86348f071c64390841289c703041f5446589c611923b8c6fd0a7a3ce436586d30b9118a63718bc68147134c27b92450145172677592888a2b3a247c745018a023102219c09b08665092289c7110daa12d628a8513006510ce2198eaa88a3199c26743f389b21a6c27e43e58e0a228c43f8dc5056a195a150c6e10cd643e410791371b8a22a43bd875701d21a72107c6e11b9103de042820f01ed089e11382f105410eae24a8d8086db388c776430987723892179c23322920e7a130c27312660982162c08f12950aa628e8878802b035c00a421d896a2764546421b99de34aa0d4d11d1a0e468a0afc50d0a75049e58f8b2f1666184459341158112193a04fc9f5175e153c5de405589b23f72002cf6b06c2027c3078fb301fa0aa41dc83b502be0dfc6aa80551e7600fc0de8005024e1e0c2c581b522fe04547bc93150352407208ac1bd01fa023c81f81d71782045480e40058c1e3ecc0de8161000a3f240b78a92800b183c7d981e32192200c10a8ef51a1e035407a901d205600143da903f0ede4c5488b81a9903e3ffa0afc2a9076a0ee404f8f6b02be04441bc80551e760f9c3078fb3037a00fc07e903f03ae06a48c8877104364074002902b05164e2c77a421b8c1e3ecc0478115858a08cc687830920563ffc173906701b6019408a82288353183c7d9903f03ae27640d4415f85520ed438e809f0c1e3ecc7b5821d036e06f47e48f3b03c603b410d81570b92057a10ec2a9076a1c7404f82f302c2087403288e711ca238c7ff83bf262a40fa179c15703d6078c2eb903f1f9212d455d421d85520ed41dc8f6b013e183c7d980fd06c20db41bc80551e7600fc1798127043a1e0c3c381b5075603340e581eb1a1e06a481f83a920390eae1d5902b056e40741168d0f05960c2481f906703ae04543d243ab858a40745e08dbb207d0db615483b507723dac04f860f1f6603f41b0836d06b23f7c02281270f06162c0da876507563cec9038ef526d240ac965901d178240fc0f58dba87573dac1b0809f0c1e3ecc07e8fdf008a049c3c3876f05520ee4179845104390aa67b5809f0c1e3ecc035836122260df41bb8df906b60aa4815923f058a09fc79d901d1ffe00fc0de822700ca0eac20a920c875703f404787470e961e842c58bc1024e40fc0b081eb02ad0bce06c80d71f921fcc77a42a986fa0954154421d81fa06f410e42a9a2260ddc1ad809f055240fc0f5815702c21b1c369837d1ed6183c7d980fd06c239ec73e805526923cec80e803f037a036c15b821c8553) (ReplayFast.packedGroup 6 0x333466d8bbf0b7b18a48568ca9145a08ec919933506f907fe3148703115a204c45090a50ef616f45e789fb173e07fc5c445bd8b7a316c629935317d516f645285bd1fba2bc22c2c931134a1612504ca0b17721dee88788a310fe1b7c7e0866d24562b7c5048b75063642b418c82990ef5282e88788a31b2a3f224d2ca0b134a1b7c57e8bb516fa2b8c5dc8b9307862a52505c563076a23c45054afd8dbe2bf46248b131fb63f7257ec6df0cda2bf493c8be115f64a645494afd95be0fa24d2c563181a336c58c89a5177e0a648858c4f076a282e7768977129201a46c984711a091616498863d0e02164c305909115fa0ed42c2910f114621ac43f8cb717722b8c5da8a0b1c0532de88788a30fee1cec1f88cb7118e301c55391bd0b3206746c18cb0996f4ca43368cc68b0b2efc372870311461fdc43f8ccd19b6303458c8351053233b41d984ab0b0a0c9465b4ae597123f7c5724fb3977e1b9438188a3115a36544098b2d1fba31b257ec70911462bf46c1819d18ae3f1c5dc8fb315c53f1e3fb91bd180e36563fb8fc698af42a45df4afd8e12228c3fb9053214642a44528afd1b2a46f4463857f18ad42a63fb890ea123155c93a8e4f24e627d45008a2d05321b941e891ee9263182c498908b939242268ae83b511e23bb425d8068926318f4380915d0af224c2832ca9d0b32326a830c25900b60df2829cbb10b3229ea815c7031146177c280919a95df296c2cc8aeea03b11c47554fdf973e0c649264fdd86320fd491792b89f93336c60388a518913f1e4878f3918bd3f161e18fc09f672e4c8e48bbe93430d4443e8299076626846204fab89764572463c6e50e0622a43ab88a310fe42b42ef8fc10cda48ac95083d1118d3e666038ca307a250c27c7c66d112222e4993869e9ef32ab44cc8b189ee748bc34d92849eab328c09f8a2699cb1e2c269833a8a03140461f4a618066034c1048ce480d323cc03449c9976645748d593050dca15ec1df83510e0a4df445188a10fee1fb484f83af13924bc24e9ce7d075e0efc83f81bb14c250c44e94f3b852a3a4a35ac11f04d917a679c8ccc84db1fb409f8e070722088c17b826d0f7e1d0c2f485030d693bae2af8eea9e7319b4942490f99b63034627887d163101a6487802d00d13cc638d871d05b93cb666b8cdf162a4f1c6044f238cfa4a122d3c2111292169c0f581989ddb096409793ec98bf317c6274eeb8a1a4402770cbbb25b628a276cc73b042212f2766d27d1949066e108819a9d8b0edc199897699cb066c083819895d33e2c0b68eec939327241c781d5037604048be87be8437339410d4add95ba2ba2757cc03176a331c587887d18892de63708b789d5b4edc0f4813b82760dda755c6d30a6d34160f5853e9977082c2eb4c5f98be2bea345c4e50d15317e5f093c718912f9e02c80328f4b0d643d24bc3804202aa5bcc6e30dca2f0a5a4cd0519752b665b28ad916924f1c5bc4afd95fa317c9e38be69d43198c8844e99a5aa0fba746c3c913652ece5d9859b14f51a161e492850d0a22d2744c54b193d39f614c93848eb7288c64f875b18051a1634290a1115a204c94284e520fa48bc0e993c89c9f155c5114e41831a103271fc97b0ba5389694a81329c4705449b84e1b896a163a6ecc47d098d37269a190ce9b6f25ec2eb4d9b84ee034a6bcc209032535c65fe8547180135ae23e84c89aaf1bf49674d419dee3db40b78fca9a7b16448ae4d31a1e64a525e0cbc1193d3496650854f1449346e87992a29a0b166c552421b84363412683ccc1074533be7298245274532e690d8cb899830d5c0ac810706ed3226212918c98ef131c9ff84ca98eb25ec7ec4c5993de153c5ad4c439952153c5164c29826a3db2609ccbf0b362aa25e3d20924d50cf6109833d08112f062a78a2292671bec13c8ba50db62dcc4994ba586be477a5d0c3c30eb92d161ab93c5168a041c1d14b99829200ca5c3d08925792dce12c93e8968b236c98f4b3ba2a632e2599d05722c648ba207c73b0422103a287c50f12a52cbe1099408964f042409948c7a6f61a722c9cc810a1314242c98a97118e2c7e2a18a108b27320c5d18bf3221e228c3fb91bd033a0d4445087ed0dca0f441c6826518f202e46c185930b221f4427f86c50d9e3bcc85485dd0bbe3232566c21108112ae625583248a7314fc29c84711b012a563368a9385323ef2546c29927f9282e91582b527f91fe619993371f89142664087f917e6320c5d18a9716a60f4428489d9837e41224bbc73b12ed1fe664080b919061b7c5f98ba318fe2a5c1e887f913b21ff446089b318f9276654b93610b3631dc39d8c7d262e0a6458047f997460f4461b937d03761fe48de49319b060c947e1860f085a14fa452c3d106a21b7c94290a120fe228c45088ad1b2a074c3fb87ed102613949b0838d249a039476c47f98ff2229449849b18cda01ba498c70524321b945d645c18b8224c45c849af80763c8a498c5c112622f7a2e0c5c1077e4aec5d64235846a0aba1a1c3430d5126b614c8b7493431614676499983ea269a4c8c29919d9262653c85991749260e0f1815c92f702fc067821492eb0d2c8f3496d91da0e8a4b3c19105251e9600f837a89eb0cf427a401980321e923b8c0190ee1144e00c8512896b006425a45c980321722219c0190865258e00c8f7292bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa865c98c3f141a0a84380857503f50f3e6238c4b004630da0fdc1fb267248ca150cb930c7a11fc5ca870311521d5c43288a310fe192c33f85bb0542314462a85e30cd638e406493cd0c2a134c98980e921710a863258b950c8a311c5068c4b188a1c0c45488650bc619ac30b80650eae4f3406480e9041e117445087ed215a0a8489f83cf28611a4612a87c48cff1c042b9864b187e283491981fb02ba0a24147849f019a033c34881f283f748cc0ae933503c635020bcc13f035e05e40f881fb1bd911762f1867f08ba1852340c5e30d024c1a57ec257159d0d8e45187e5114243741b190fe95e30b7417287c9266d215e0e289a6834b0694354431783ea4f9c1fc907d281a0f1c1e28317056a33b442b8b7495cb07d49f3838502f52b3e2f1820f0cd6032414a861706220b6c1329336958319ac78893cc8687197c1a145098e02142255ec7370d510fce07483f28b6f135c2db44358d9e10d202fc71700bd1eae07387aa952b07a48a244298852145a536c7351275067e047819e900b01944024a4980c236ca0d0c067034128ce06d8f1494430d5c5eb405585de015250dc4891da1282e37292da9413074c5c745b783a616da006c2f7001900260ec8008886b10d4353405f8e3a017a35acd2519a5008e376802286c701143f683491d3e1ad2136c4390bc217ea08fc63d001604d4380860b0aea3db43198e532472177c09a8f6d0e123b0445188a110fe34244fd811f038a07240df8fcb1e7a3ed4401897b03c2234208fc363008a276c54e8a7b11d6047c371826c93f704d47b68a6f13de2ce45ad81bf24664b1c7da49eb966a2cfc56789eb133229a24fbd18314c5279e02984ce93cb2a842a38a9c9393016c49a49b9a66a056c1ad8d5292630ccc1848255126224d246bca0d0aae30da452ca010a9e2ff2005c00b11ae22946c3830904aa0ccc3e2925d028e0a4c0c58408914b235c0058309025e0ee43338df300d2361c36386d327ba182c4528471206e2722452c63d0016235c184812f0772199c6f980690976428c9ee90530c7218cc3808509114a07fc92f854b1c1619b465248a580164f7446b8633061204bc1dc86671be601a425d90a320a618a431c8d87068e1c0c4548757114a0a5472d82550f8a0c44184812f0cce361c36886c70c660a1c34f86690c5a2f8c3e884c6914b1c0c45187f726c2427c45249a58882133a4b0c667014e3e224add35b026524ce0fa8e349263014c0268a130525235e45a800a91a71be436888d311e522d6333825507720c246c38359126a02a417282e306560ac2452cc63205631b22c2ca5315922f6463693ef186108d690c89b11151002e31986390015070636d940323f6115a005c00b0382161411a83b5263e304c1468976846b161411a81c08b0b002c92490b30b7907060e086fb06ae09e41d1893103820d5c37d8279073e0e8c0f583bd00161b6c904858502b22e1c08385db1aaa08ec766924b22e2318452493e71579161631e85848be32eec2198aa88383002c92487010c7a164c0e0870311461fdc2de443388660f2466f45bd9e5a2eea271c04904d910ce9f38a28881f312c5dd8cd7162a39f460441c18aae28a2005c63d03821bec1ab82790746002c88f8b73046a0ed498f93c504a2398c0c18181081e1ef421986db0f7a115c4ff828d26ad103e38081ff081e3faa11ac3570df609e41cf83a303d608d46aa925103020a4a11ac6fb04f20d5c1cf82350187030c271423586ae1bec13c839f074607ac9048ba516e624cc46d8959085e29b431641ff83fe320a005c1c106ae1bec13c839f074607ac1de863d0db616f411a83b5263e4fac6608bc9259217c43ae8fc1116a19a445292c511ae026c4dc857d0015235e9f582790df62d144ac88d388e218b22f8d31f04760d5c37d8279073e0e8c0f583b519821b7c1de85430be2256c2ab88d719d2234a2f8d31f04a24fac9e2895d0be1256e4b08ce912b517c637d8279168a11c471e42358b7a0d5c37d8279073e0e8c0f583bd0db648242c2802503ce056436785db0be2041c11a83eb1aaa2884068823b221e3f0445a88a310d6164435385fd001615f4688458586ae1bec13c839f074607ac904925125620fac2c280c302a516f61ab86fb04f20e8c2de8931876a4c7c5e48bd6914b1c446f7850d12a51dee2ab8a2c8b7b0d5c37d8279073e0e8c0f59209077a1b6c92892b107d6030c2c2823b02a600942ed8a211d82292c63193e71581054e1ab86fb04f20e8c36d81532136236a2c2cd5525ca0a4a0e0c63d0c161c042c9858503821dec2de440f881e497a2dec5bd1412152c57e8bae8b7b16f43bdd08b0eb71cec10885d68b7b3ecc0ffc54b195107062c2863d0c1607040ff42bf87923dcc3508a6327ce279a0e0c6290e02164c3ad870311421fb42ba81c10b7a0ed439d82bf12622ee22dec6290eb61c0c45688130ef62b943ad877b1f9107063ad8fb319b62efc1da86290e06228c3fb87d30b7a070215fcfc11d8e48aa0e0c73b19ee292c5908c25027e0d4414c8dfd07660ef42058ac10622070415f475b8a96155c51c8a0313ee27945198a3506a20f4414c866d0bbe1fea0ffc5850c7a1c043058a1b0aee18a438188a10fda228c43f88a503fe0fc43ad8bb9176a48ac9fe90ad056a2b8a3adc75b12633e64513475b918e1d6a452cfb3076a) (ReplayFast.packedGroup 6 0x293c563908d1a89093e0bc806f053a047c127800b04aa0e9c3728703115a204c45090a511461fdc66b86672162309c2108c308543105c50d429d80de05e414e86e50e0622b440988a1214a1cdc32f8b330b090a76037817903ee41fc544859b183d093e372806f049e1c0a0d4cd31026504ae31c812a82f33124037c6e50542002c14e870311521d5c03781790aa20e420bcc06f0dca0a7438188a310fe0a84005846080df0a74150800b00de199422e83911e7233540d4817901910e46219839088bb0acc372829d0e06228485288a90eae2194150800b08b90a8603782a10a520a7431986e50e0622a43ab84690aa33ce4271452b95723be2294c2a10dca1c0c454886511461f94037811f04ae18cc1d3812b0a523ce466a8645159d14a629190ff16cd148e9ed8a2889c72c6448d8cd488d3337c7918cd088c32bec6258c4727ee2f8222ec6e5189e312c4a08945188e48ac7e0919707ae1a0497793cc87f313cc9e6431d8d1a41aa18bc633188d0a76320806e83e32f8414c8afa835f0124335820f279a185411281f104e504ae325812a80df01bc85088a30fee3abc08f831d001601bc14e90a1115a204c4548757035e1b9485690a1115a204c4558759114621fc3fb8699121e3c8c5888aa5062e28920d7c1af0be23ce47bc43c7962221f4602429d988a1b9438181ad914621fc3fb8afb17c20a646768ab9134101be18e800b0dca047c28c83c72142228c454886b10fe21943ab83f90bbe34248568b7100de012414e826d035a11742f88f391582335222ed0a1114621fc68488a907720acc34c83370cc21e14606867d130e1a121fcca2315464fbc601406fa14222a41dc800b0c9617c43338f391f9a01ba1e3c31d00161b946228c47151e1c0c45188a910d621943ab8e45078e30dc1fc8ac118950fe633383b9066e1e1467a8c4e878f228c4358e031c8a01244548757188e11fc3258c4b1df24f342cc881a853b31ec7918c82835b428445087ed11461fdc3728351075e4e1414e8ef31d3e04140d6439195963c8c56243638d8e3aac23488f2863b1b9408f870311461f941b18367063a1b9438188a10fda228c43f87f70fca21ac28c8e451c060dec4f78a6f03ea41f45b5437ba1de0c8a1b3cc4515f643bc5a743638dca1c0c45187e5023e0a8418e82b30dca1c0c456881311421fb4451887f0fee1f9443585191c8a380c19189ef069b29bc0fa8e3516d50c8e0248d090bbe1b941a490ff04823d1474f841b01fe1d343a59271108216042c1923b19da0ebc17a924e863b2d8472990fe85431b9438188a30fca2d3c5068e0f151d047e08f8bb90542002c5bc811f0e0622843f68a271892328ca1b8c068543047c5dc811f0e12093e45187e516ca48dc87f417986220a541b3412b8cc20cdc578411f82f204ac08f86330c8207ee5d18baf176e46bc5dd41a196722ed49b58ae2823f1c0409581790342047c32741a18c722e8c5d78bb5176e177c82e867d177d05e615090a111521d5c380812b0aea0684005824f02f207ec0d7424f8542093c85088a10fda228c3fb812b13a61c042ba8a112609093e0d082a1214222b440988a30fee1c04095857507720954330833721620b9474187bd0db60ee46af930483430a8485088a90eae21943728701025615d40d0824f026a047c7b6864f28022bf42f1891b0cd62c0489e8b08849f1c042ba8a2903f632920d0c701025615d415090a111421fb44548865114621fc37286990c7219040d090ad0bbe2dc46848049026a3db4a0089fb0d020d24120936b1e8a33bc74f841b01fe0cdc3a6902d0fc20c8c8f885511e7a3a0c77b41a18e0215d451181fb193d04ae15081a100162de438188ad102622a43ab812b13ea2edc53d81f507f20c443258bbb1236083c57182950d2106860958baf0dc6192c1508709115a204c455875911521d5c43288a30fca04ac5dd89f516722474878811f14f62edc09192dd03ea4f9c22e87291236083c1a6924f02ee49c4230412b8256287409582a1214222a43ab81a10016192c0bc424b8cd601ba0f8c24b0f72209a0bccca51942246c10780c902f22c220d0c12b2142228c3f28b5b1c1e2a72095c2a1214222a43ab81a1001604ac32581af944a28a448d820f0192278c0bcc29506221a42095c2a10342002c23f864b0c8a4284454875711421fb4a1b81af025605e20d7c3b915da302448d8c0482f3428445087ed286e3014372813f2142228442485290a56138445587591152219434081af168e264c6648347215a2dc411d804906f6046c0bc412b86c2428445087ed0dca1acc2828e9f0256262c66290ad09c62dc2095c6e5027e428445087ed0d660e44281850511561d640d782670256264c6648ae5215a00ec2a88a48825706bc66486e5027e428445087ed0d660e4413388a910ca117470383c51d3e140c28288ab0eb2228c43f90ad16e2342402481790e96162c09541a18c7a0a8485088a910ca228c43f87e50dca11fc32581f1144a28a44f785e30d0219ac71c80c90692437487f8f450c2e185418e8223008a141429181a1078e37f20f8d0a111461f94372867f035e262c1b18b62835f04fc85088a10fda50dc455875911521d5c43286e50bc61a0422e891b041e19ac06493cd0c2e0c740328267049e493c0f887cd035e05ec44380391e4d19fe5b393db21fd)) (q (ReplayFast.packedGroup 6 0x155679c8c0c8aa317a466444338e6e10cc45890a307ce0efc7374547981a3ce460444698202059c2348547260a39f45768a5f21022c322a3c6630dca1c14456881311461fdc1dc825d21624c12295c641181111a6372870511461fdc23493051cfa0ebc83f85298376297a234c3b90cce1b9438288ad1026228c3fb8b3b260a42b416fc23b216106be684923b19da0bd48e24101835e0404234864105be2d4c2a58b5a85bf18c416f4469820206bc37281670e0a228c3fb87e521fe191423481bf075e14065f9854b17f911a654e854b152d117633187370c7e2ccc0ff44458c8a3faa20fcca50a9631fa080c1af0202190431982df8dca1c14454886516b62d9c5b180230c8a2d4a080c1af02ce01bc16f8100879f198c2b58631088a2a44267847d240e12a2080c1610c8a18cc2fb86e50e0a228c3f290ff115221943fb810110aa30246028bf300462ff2080c101150d0dee2cd8c9c86472a745528455152d0b7e32081ae82031d44372870511461f9487f8045069222843f687f71cfa0efc1d79385071e0404112824d0f6e04a20d7c16700de06bc16f86e50e0a2284852832316ce47545b54323963e2d6c2a38b5e85bf058416f86e50e0a228c3f290ff0fee2a8c0df83af180507c67448c78835f059c03781f1035e16ec3728705115a204c45187f714de16640da8b42835f05842dd81af0b761b9438288ad1026228c3fb8aa30b3206d460141af8dca1c1445187e521fe1d4402288a10fda0d2474f88ad102621fc3fb85df16e234240d791eb04823d140908599038a0c8c28181b51cbe1d1c1e287cd105e493c5ba91f719d907c6890816700de058459d86e50e0a228c45688130fee06bc2cd8599036a4c120d7c6e5215a2dc40248705114621fc68485df11421fb43fb87e5069243fc1208f451d3e0dec28185051795059e0d781670c8a18cc3728705115221941e78c3e835f19040b341ad978613220b3cc4502ce1b940d681f10dca177c8578c4b15f60f9433581ae83e31c14451887f1b9a10dc95a84ab03e233b204fd2b50cbe15ac2679207013d0d9e1b38c4a878f10dc0d241ad8dca46ac0b387051146177c857823b035a0ee438288a91896199c1b3c9b1189d06b61dc85df086614048cd834706e9059e8d58c45035a059c92d86e51b9a1c14451843710fe069462588c7189d06963338737066e069495a41ad8dca1c1445187e506cd059e23f86e50e0a228c0b38b4f0dca373438288a310d6380c024887f1a12177c45087ed0692090474f919b187e03fc28190ec82cf107c5a7409f895218dc23e406f813e2ee404f8a2700de155404f8543189232f466d83c926fa07bc2e9409f82ce27d40b3806f0a861c042ab809f17262e8c829850d177e44045db921911424294451887f0cfa433c8ac83e9095615f4192823082cf059c1e381ad0dca1c1445187f713c621f450043c782ce01bc2a181ad078e1b9438288ad1026228485288a321520f2471a89b303ea284455443c78dca1c1445688130aaa2c345f78aa103ea269c3258cbe835b01bc0b386e50e02235c93d8705035a228c622887f152218c462784ab219e311a0d6c6e5035a1c121a6c00b078d06be0058c4682cf059c0378543035e0d343728705114242945088528869b059c50641af9ade276a0b3c167035e01bc2ab86e50e0a2284852834d001619043228c7b18fe1084641434d80de191446b41af80de155c3728705115a204c1a681af152e24cc64141af80de0d3422e86e50e0a22b4409854f02ce06bc0fa8e35181906be38288a90eae21941b082b31546177c6e690af0016192c55281af15510d3603785430e02235c93d84691889059e0378167141a27bc3728705115a204c45187f70fca1c043a890ff04760b7c72986650c8a3f541d390b114010b7e372870511461f9487f8751008a22843f683491d3e21fc2ef8d091b9a090416f919b0242166420d874b002e210440e854b0879059e037852b0dca1c144568813069a1b9438288a10fda228c3f28349136e383c0b38d5b155914ae3728b4f151e0d244714529945a3a3451444698dca1c144518c4f0bbe2f847798e0b09fe440467a42df808a1c14451887f0bbe34246e68241233603fc20d82df1b711176372870511421fb41a883bf071e05ac9be44338e22239215fc2bf17650e461e18b7c83a325949a681d0825715e429b411fa80e2832037c06f177204ac319806f023e1172095c06f023e04ac1c8800b08661c244548757176e2b8c48d8bba886701bc5c943918e12228c456881313d62ed42318ae2823f1904037812b07221cdc08f8709114621ac5da90531c8a4d5421b8fd9003a39ac901412b80de10cc095800b08bb047c5db8bbb0a56414a219c12b072201bc15fc737262e414a095c70911522194037811f057e0e9c12b812b0c6646b45db8645159e10ca15fc11f074e0e440378709114621ac3f2887f057e04ac22e86f9176a414c4fa866712c20c946c1887309564b1c676815f052a157c16e82e306563a0c00c87a688bb1c24451806f10fe047c5db90530dc20c942558e3908672cfc7708a7e872301bc5d942bf8476095c7018a7d167a46244fc429d97162f545ed83c32129093e336922b1f82465c908869c82f30bb4977406f80de0a740bc824f0dca1c0c456881311521d5c1c882bf165a2b244cc8a528723) (q (ReplayFast.packedGroup 6 0x18ec1ea8ca10aa22c222c0cbb716fa2b8c01188cb27ed155631d83d5144a278c2a8c5e30cd61f3a2a2c3910a89151e37491348a8b329466f8a2913722eec09f863b09071a348048f96878f120c1e3912e8a53199c6f543c78a9215c41da87350e1e504c36386f306ee1a341e38edf20d5120e66e85490ae20ed439a870f28261b1c37983770d1a0f1c8358445991e3262002c005090611144a483b512ee0ef41888ca719c219b4374889489073374222c3b512ee1cec975856d28260a2c2d34005a25e0ed439a8005113a27749a286c70d1a0ddc22284831a5a41ac77d840709e71244245904f24824162241c3b50e6a00144ee889d0d8e0ddc9a2868d0dba14a42798edf20d604bc1da820d04aa0a3405584830816439c69f44f393ba08ec39a83b509e6418c2a28ca1195219ac71990eb1f3e3a845184529876a1cd44ee889d0d8e0ddc222812f18fe05841da8529041a0954146828301560632294c545194906368358ef7205a400479e82f901c235cc5f840058e6a0ed4002931f031a4f12002c00518262a8420384f3155a19b434e888f214a452c54e40058c760012207ccf11a6616ac685413b8b46340468540058e6a0ed4346859b1a5a00148068e4108160df47b8923f02763cfc0de8fb8800b166c3468004831b063489940059a5a144423d9059080e0014207818f20ce122477d4005831a064477d84890009149676b84811ddd144606891ec886716548ae440f8e6a0ed4a02843308250b2e5b2840f059514261ba837700b242f2237c46f0df23aac29e837506ee14445ce44ef999e331c7198cda88d3333c3088cda88bb2a0418e440f8c9a3362165cc49081e0b2c66c8543076a1cd46fa889d222227743638377088a169c63e8f9d197910ce1be8ead247e2e12165ccd908660b2a222c18b1bf50e9677b848520a90b2e1da889d0d8e0ddc09789dd0e6a05841068d87051a0a0c1478251015640b420590011dee3cf41d282cb203d10ce2b6918a881f31240d68cd887cb016ca0f802f026506b60d6918a87af27241be43d5876a24c21e7cc93192d0f1e02c8133005e11e482a8643051e112c61541ad8c7638841c889b90e6a2ee463e8ca31eaa333c6e1845527be3e343e88479248239540d643c19f2e3e4434d8f8687230ed498f93c506ae1bdc51081071a5d057e37e856302a2057a1b3d017207a194430f9044869b450438242e3a56a31d493142df8bc619f48ac851b0c290976044825c857f18f423e429da2d229ba14dc86b10fe39148ec923a83f71b7c33683e4837736944ac8922834b0a6c1e0409f9a724fec916406f813e2ee404f806f034a414c19284ab177e18cc36f8e1110fe433c5db41a5813e01bc0d286450c6607ea0d2c09f00de18fc3178baf177e2edc5d185e30cfa4172037c09f00de06945df9053064a12ac90c88a310fe433c0058bb6834b027c5da809f00de2e4c3148dcd0e0a10dc45188a911421d5c85281a515c6002c5db891b053a4ad4255902718ad069638288a90772199c15f8bbb13622efa037c06f0343027c5da406f80de027c0dd81a50ac628440d08667074e2efc11a8bba834b027c0d0809f034a1b8c5d741a5813e06ec5c987051b9a228c450843710fe42945df81a517760e444d9425d8952199c31e8dd88377027c5d9416787a23eb204fc09f0dca059c38288a3115a1fdc409825d0376301a12ec6e5013e1c14456881311421fb485288a30fee01bc0b08a89159208741a883af213e409470587c1249a0e3c17480e509ca22ba0b3cc49013f027c0b386e50e0a22b440988a1214a228c3fb834d088a06ee1d781bb07ee38d49c3409f8c82027a0dac099012a0b8a04fc167013e01bc0da81010dca1c1445187f7260a0efc1d7887d0a524df20dac09f00de040404f8167074e197c3728705115a204c45187f710d62cec98282df1c05059e0b386e50e0a228c3fb8c5e8277149409d4167813e059c0da91ab0b76146432286e50e0a228485288a90eae2a3c4a289411896313c61b866d239626cc2778dc50d3a0f5c1ea859901d2214a0dac09f02ce199c1d386e50e0a22a41b38c4482cf027c03791ab0203158c508409f8dca01bc0b387051146228445687f7214a204c08081b5081e027c12e83cf0a860f1c508841e878f1b9438288a1214a47540ff425d8cc60ee412e90b108ba0d3204fc167036a040420786e50e0a2284852843300de1b940b38705114606d42a18101081e0f1c6e68437013e228485287f708d23a342de409fa4064ad404f92070fa2351c284452b9ca2469c90144698dca1c1485488a2888b2aa48ea8aac8867150c3728432878f150c3728705114242941e38433999a28441e489b319910f1e33383b90dca1c14456881311424294451887f0fee177c6e690af047642c41e3834c881f1c0422286e50e0a228c3fb840f0fba21f46b8440f8dca32e42ef90af04761c14456881311461fdc1dc8667216235c21a6cc0923aa30320dac167020210cc29584690b761b9438288ad102622a43ab88a30fee103c2a38599036a2bb448d834c8a8f2a1c73e8a5e8a5710cc23486e502ce1c1445688131142429445187370cbe2ccc62b44338202059c21986e50e0a228c3fb83b90cca22b4409825d216215542954433820211a40b384330772199c3728705115a204c45187f70aa242b411d90b10a8d) (ReplayFast.packedGroup 6 0x4bb402c83b521aa2a12002c30f00b200141da86db11e2449412d8d6504a61b1c36890d50a8a063c0c0853d0d02182438d8d588a8b0134712430f80b20a3c02c8005076a1b6c1be90e3009a1b1c368830f1bea3892187c8f121c601641da837d009a23cc86a800505120a4432788d3081211c418783ef017634140c7808a86db0f3c69f8b0082570db47c54059876a0164366837504aa04aa239c5a90a8104ae1da812b0e760164366837506ee15442a28059076a1b3493f405980b24c7402c80050dfa0d5c09584730b160e8c1da89770db609e468d8a208b170ed44bb85a688e7001402c86fd02561cec23983ff127111ce02c812b000a11cc2b1912c88e71bf41ab931f076a142413f83a280b30ed409588c908e604ac39d8005076a23c430689770826082c33f805906ee1b4c363835b0a820014710825b11b611c4327405982561834478847300b20ed44bb873b0826082c33f80051c42096c128895d0c9e1be42c5460d851a11ce09580050c1a0ccc239460d91e2438c36386d3076a0df439d8413041a16a42c5c50f0a8111ce0958005065a11cc1ff858b0ac606640a7860c8b1711cc1da837d185a438c36886c70db6389414f8021000a0ed47568d830a22498c2644473865a0ed41be8c2d21c604ac27988f10d8e1b4c39d8005081a16a4105854101a611cc6c0858a82571d2409546918e2a4d8c267458586ae1d42095c00502561bd42c293af22b9161631d812b8b0a04ac00286fd06ae4fac9e2931f076a1b6c98d825108ae346c51093e302a209fc348809501361322348c6fd08ae17244ae909d13fe14ec86084128b0b04ac98f8005076a054c13c802927c62882095c91f0b0a04ac3488d650c9d1a46394825b0c9d04ae478812b000a0ed4238869106fa0ddc1ad88da8d23001409585850a1f1b6c342805906e2094430d850e8d0b188c149458582560ed4478858506fa0ddc91f835b0d02132421688da8b0b04ac47885851b020ccc616868504b609643a284c88d0b36041da90e30b171a042644585876a0ccc616927f000a04ac23883b50d0223cc2648eed0af23f0c872412b8b0a00141da92ed0d0a0ddc36986c70d2204aa106c3b50419161647885850b164494327458b800a1b1c369812b1dda0ed47d580688b0b18e400283b50de6094412c87b706ee1b44479800504aa08ec31986f9051a0c1c33485850b161a4c9eb8a748b0b12ec31984ab001634a42c28cd88f6f1be436d837112ba254c096812a8de7001437c83b506fa438c36986f302551d462848d2e870b3e4481f83851ffd1bce37985408e5323c400283b521c60a4c36986c706b2193ca0b844527ae102409780691aea109486085a90a791bce0c18536888b505c222827c8d231a141bb86d30d8e441a342c5a9218214fa340d061190919fe2d492df02ad194630d8a148bd32afc2cc8d12890b19442f48485091e41d2328d06f1dfa1224836450f9fd2143c019460da63e0fba2f4ceff09023c021e3ca39146e3f0451a4207878e081a0c6c18d1dc5168e13c85a28aa348fc90a44458c3e10221e7c445079d05b6225842709950056233855102da3e3479080151f2d154679e9055002a41aa233d00102da3e12103d0551ed23bda0c6cffb09123ffa002c3b5000a063410392ed21aa0df214fc05b1c4906360c68005076a081c7878d3a840f081c00286490cbe00140c68fd50f7a33f2103c18d000a19242ba418d800a0ed40c6828f06fa062c69d418d800a1ce41da938325da0cfc31c86490ade081c306818d263e083687183590aa1063600283b52706101c00292ed1cc63bb439c83b5041a0954055912b21ce0a0c32493830ade3fac1038639067e058434c83f1031a376c18785e907de0dfc14f8ef71f2641542338f3c831b0cfc34c83f103191836889867e8bd33b9c8058489202113be8218f95070a400a165d25f19b106b62778cd6800b001416590e30d9a1a040d689430bd233620d6c60d000a06b2306c3b5059623c477680690c1a1942340c005231519462f4865085970fc41b0800504b60b2a33fd2e1032d0b2e2f482ca8ca30d8400283f1059518fe0178021026517c649a837c800b00142f883b50bd2096c6b2893500b6198c6ba43dd9dd23b9c7698f031e2e0f7230fc0bd019a085a2f8c3b50be20df409780050bd223c4034860d8cc6110c6ba45f184b600142f4c7010016193a002c3f10009169e1ab85088b470ed41ab86fb073e0f8c1ab86fb1a0d162e1878e988b0b38ec7014581807200dc78d44459dbe11122aac0df04091546a0c840a87ab0f541da86db015604cc49a835b021a43cc14686d50a8b02c4205452599fe348c2d58d4889e71cec597448b8cda387a207c7ef0a4a3cac77a43c7878e3bd42438ef0878f122c7ab439184464d74306413b8276103a002c3b5000a0f1c39d83910a863f546ce89dd13721c3c36386f325060ddc3468059026600bc23c828f09e6323c7cb90591df6147c0b68a1889e740242798efa87230f1c1c885750e7611741da854506ae1bec49c83e304f2341a2a2c9b91f2628ac241cca7027e2ef21d2c3a520990e4631d84830a8a0e444dc868d1dbe3e5c50b8ba3027e31ca241c54507aa18ec1c889b90aaa120c2c08baf19522ff41e883510aa1160609f858089071a342418fcd1f2d155651689f514020f441a885548aa3)))) (q (q (ReplayFast.packedGroup 6 0xd401786db1abe005412d83e703ee3b3c11581ad1faa41020fbc35b02b606b60d6864e825700d400a83e70c7e04ac321825b06ea190436986c70c660f1c196806f0d1a14dc61a8a811faa421a095c63f002a00d41f3802f283e04ac710863b0c920c3c23c88db03ee25ec401869526b60874a0e928324aa02e4804907109223c1a10ec22b0b820e94941854d16fd07de39985d4825700542c9863f006a351c095897b1e8e00544bd83e7234e1a4440186db0c9e42ec30d862103ee0964712412b806a174c0174035806a032e184825507ae361c36693df126a014c0654035802a00d412983770da60d6c1528591060e0f9c10e812b1dc9087610e9387253216641184371881e02e2183c1e30cfd094e01a82530c860f9400f8015100600bc31d827d0c8625ec1f391a70d221b6c6af84c92176427414982590e163892129c015006a25ec2ba830704b6094c1ba89350d8e0084319847708e50c1e01a83030aea360c8d3801507ce164c0378c3507ca13248728484806b00bc01a837d06ee094412c835b00660c1c710815b1cb212ec7724307806a0ddc1ad837d04a2096401986d10d8e1b3412d802f0db615d41b8853302ae357c96a830686e30ddc36386d31cb23b94192842d0a8100d601780350e66175a1b3c68d019b01bc61a8a81208900d600a857507ce00bc01a806f186a46645154035803e00541f392c70a121e2408383711fb2033405d80cf02fa04cc1558035052600840378de9186a0d9c66c430f8e66504a0fcd0831e06122483b41f78b260a4c3278623081d00be00a8219005e02dc061818126ea025e6fc8095012e39641158df1118900be45a802e835b1b1c80e402f805e07dc1be8377051e0964479835b0d8e1b4c00a83e7043207e4387828d05060c3c1c281ad0a923aac642842d13fd0e169638157017602ac1c2430f84323ad49638d3c83f301bc0fc41f7861e005403781f70c9207e62a983e720822e349f941f7802a0f9c03782190db60f1c75a822b225e1164321863b080e1a341ea8259026643cc94a86f50a923f3c8438abb03ee19b40fc43d586ea0f5c49a8021065a351a1e3c01f002a142499a87890d8e0dc475580bb078d00be017837d06ee09641ad8251024e45721c2c3e7043208ac6f889da805f00bc187c04d051e24d2017c01f0ae215e437a8643002a0f9c203830f04b204cc4ae802f08960e1461680ab226202fc5e3894b081e143c87943858db600542bc8643026615c437a8219070a389431d90f2861f15e420383d7126a014c31d830e878f03340be868500690e161f384590e7e1de43a781b904390cb69968478861f13246c0840e83fb19242bc41ad9476239c4f9417d819a02ec1a24035868a4e2200ac015006a3b640024127897624340194035a1120056002864b076a0054279873b000a00d46b28309278a0df41bb88f1047609640fe88f30c9a02ac31e844109761324255842d096e12a40938543077a05f45408cd9070a219c45e8ce1178a1cb20bec6290359049e279873b08161034196820b01a500d600a8d61076a05f45108029002a13cc39d803506e2142418783e107c6034c0868ea3000a0ef4326825b04a2095415785510476150c2af85a3078e049c540868d0e76175c1ff8d3e878f3acc0d6d161215a06b2187c40b04fe0e720bec035051e05f46b08014841b07747db417d802a00d412c873b076a13cc12d80050c7a19342af86ff07a900d600a873b000a1b6c87186cd0d8e1b447128083006a0ed422980050c7a083201ac0151ac2005439d803507fe175a01ac543076a114c00a88f1000a1b6c87186d10da61b1c3668e25065a0c3c01a86450c9a046c39d840d0606164424d88f1076a0054279832d0e76103410580d309a207bc4dc83110b76001423f863d050e1a3427684ab078e05f477243c7950233641c2887f1122414c34f852509dd0e1691d8d370ca905f6829923511560e143ac8c1b02f90c3e87186c70da60ed427980050abe14dc23580d30416174a0fec55f06c50056002864b000a0c3c3268015278a096c1e389b908660ef431e85150ae608ec1478ecf03fa28aa219c30f076a0ddc1ad80150da60a3420482a51a790f1e00283b5002a096c12c830f278a0ddc47883630c9a150c11d863d225e46b41ac41fd9d661c0c45090a5114621ac21983c703fa489c52544a9851e12a2222c68d051a02b2219ca451486291c8188a3e87bb01648344359967642b48c5430f802a0964099935b22b907f68568d8f149901666388d351a4e167c6814015876a0df400a8005010624d200ac0050c960014871931f06b20054149863d088900568718333000a193498f83b506fa30b402c85a9061e10cc00a847d092e132200ac00521c6193402c83b506fa4c7c19690d9061e42d41ac85a90866151413e83ff0a2a0ccc1da837d185a438c1ac832d0556001498f847f07e2239c0fe801513e907f678c8f1707ba07f45ec454591060012219c6c70da60a2a187c63d0009016619983b506fa30b4871931f050e0c3c4dc8059004215cc75a85150ae61b4c4fa88e7276e14443538432861f438c36386d3076a0df498f800500b24184065840d17020a2e29d849b0a8101661da85f0800b016400241819b9e022c026837c80b31b343898059076a438c1bb828b21aa4d5a002c059000a0a3c98f4005800a) (q (ReplayFast.packedGroup 6 0x1b6c5b98d4d02a2030c2e4895d006610c42a0417f86ae0e8c937817e86b7026c05b8a7480d341cc2c8400b801601a20bfc357073e00546aa92510749021630893231b1901a600a802f06de01a404283570db605fc1288385045712ec2fa8e4a82ff0054017836f00d202142a183570db63554229801f0c7e1c742fa8e4b0ba24572034c02f16e61a341b7854306ae005436d80690dfa35349f1815106f2030c9588ce704ea1dc401980ad19c501a60bf8069016e026c1b7915d0a8608ac53a4069802a00bc1b7817f22c24574759854306b608ec034925b24be07fc20f8ce90786428a034cb730b0e01a405584411ad612a2034c25116e601a40198373029238da1adc015005e05fc8ae8b730e020d5c6aa8453022a04b4019864f0e46161c05589a482ff00bc00a817f06b6026c061858f05062fa21adc17f005e0d6c759836f07aa12ec46d43d58476150c09681491c6e065c0f8925f03fe0a041ce83bd19d2107a0bfc02f06b62dcc00a870106de150c1ab8d5508a604b438e811507aa030c969897127aa05fc2ec411584ea0454156c17d055a49444fe823887ab12ec019437986ae04b41ea8378881f04346ab40858e02310c452927b26563b3435a928d0ce6021208ac11505250f5e28982751fea08e21eac149174a0a040cb43a58746303c149436f80160dba1c2d0a322ce0cbc72d88e107861b7c8df436f86de1b8436f8cd486df005438188a310fe0e14381836f07490f1e6098b49260a46ac946911a83f3459c1978e5b03f223821d2ccdf02562e84604438588c231221b7c8a1214a22a43ab83638256474c5768b11251a2c621adc0151a9a4f8c13b90731b050cbe52f8599161506060c08b8317c908769548abc83f30c6492690a281834dec34f4085a1d2474a017c02f0c960872017c21d0c8207e401783b90e4603049038081010a09f6267939b14e9030610e8649070a005401783b903ee164c1f3871d0e460e9406086a9255229d484c84270d2e112c1868259065d0306017821d018219241c2827d0dfe00541f3859303ee0e941b1806f0e3a0a341bc86d306b6175c152859122c90d8e38b86db06de500a13ec21d03f20404060c0c10c9208720fcc21d0c960874324821d0c820d8c01783b90e4607e4903825580a205b20fcc21d04fa190412a8015005e0ee42c981f706c60f9c38e87231fb24f4c26584270896007412c83790da61b1c0fc4255802a095410e4363843a192c10e86410c92005401783b9070a08741b1859303ee0f9c1d2d2b51b02121213ec21d0c9609f410e864107c909f610e864b043a19241d2802f0e3a09f400a802f043a0e141f381f70c82164c39192d109090e9610e80150c96192412a43858c7208721bac05101150d8e903920284ab01bc61a83e703fa095210ec21d0c9a0dd41b1437d894e17421bac63d04390d9e2b683e484a736dc23d421d84a608721b1c01507ce0d9a187d0d5060f1c742eb427da1aa175a129c63b04a618cc2c94253802a01bc31d825304b6096413e8363089509f6129802f061e1c7439184cf179a175a129c015061e18ec017806f186a0f9c38e87230c6609f41298307283e0d8e25d916484a7109c260941f08960de400e80510da61b1c0fc85d7054a0d8c3e882530b22149466c85e91afe33821b1c56326aa46ea0fcc3630fa215d47ea81f886c7109c9aa907b229d0c1e1bc86d30b1e459213ec27d17ea00ba13ec02f077209f4903830684fb00bc187863b002a01bc61a83e70e3a09f41bc835b090a43949aa87d084fb00bc39180150c7601bc61a83e70772121413e8684865b183c2c8430f861e087600a821c861f005403783098c7644ba10ec1f707ce1a3410e43078e46133a13ecc2d099d09562a9904084630344847421da08a04ae0959009201d06066108c5d077e2f420adc0bd017e1a52095ccdf1f9a336a017c02f03020954095821d0462056a129cf0520f2122484242318ada0c3a0c0c2310c9208c40c0801507ce00bc09586db1c2e357c32f80690e2201f403784b7137a30d49038458846300bc00a812b00de08c4321821a846300bc0c0812b002a08c412987330ada0c3c387823b0dba09f48b084bb23a201a213ec1f704fa380c434886b23f2218444885bd08c233a4271427d88d2335a129c01500de086a118c63b043b0054017806f0256086e8b284bb133a01a20fbd387035b4a641e183c916f90606017812b02b7457425d890d00d104ae12c8de28197240c14c893c805f00bc32680cb030204ac00a83e70db601bc61a8e6f1abd04ae00a812b00de28aa095c1ad04b600541f3812b03ee056c03784831f15056e5e4815a825706b412d8259047600541f38181005e157c095846f04360a3c10e422b8e36174210ecae92081086e56f8c35226e2b720d6c1ad002a08ac01787a507ce18f40378a51055e1a345038a5513d2365c52b41ad802a00bc3d285f10106086c1be83e7030206b499a81f72331086e40190bb052618f413e41f780de30d20d6c5f101061e941be80150abe0f1c2378eb5100642ec9c4418181821934017412b8a1237e45e4836302b5030600a809780de44ba01ac21b1a2a165c695402f805e060403f828f0be100be00a83e7005e006c01480b7018208540998096805f032c01a802f02560ddc36381ad0e661c3a0d6c12b06fa0ddc12c88f30d9a) (ReplayFast.packedGroup 6 0xcc690c88a310d6380c2ef88a90eae21fc57a8ad10cda476c950824123fe1a72187d21911461fdc435918516ca177c70181fb15b22cfa179c2590016486445090a50dbe0bcc18783d10662298c4d98a6484b3002c12c83410b364e3c890434184b24e348904331a432228c3fb918516ca4f1c53442598cbe0964334910484b3197c90c88a30fca0a6c5b28fd926d608444fb425384b2385c32f82531cf229d425c8330861f296c8c28a6a85e729648c28a68855b1d8403d4281914622b43f287f71026027a13fcb4f26d62bea13ec5dd230d09ee9348bc126d6316212dd09316c1060e2f9818284b31cec65d42538e720d0a128c4e9086908e690480cf07ce09e481c877f166101b6047806c836706cc87b422f85f61a2a115c0e7124d089e1418a1283e715d40f9421d9f5219a43c2421b8fe648ea0fec2ef248d07e64848e1a8147037405141c18dfa4eba0ddc1870bad06a60f1839c83070d7413d417f852a083a056c3330159054e7f08f3d0f2640b2097c4a10add04b66688ca508aa31fa093c2230f25045639b936481871dec64140698e764d92017c1dd1b3d007e40f8b25044d005611788008017002c31d801f005e0d646f7800b06ae005437c8279073e44540aa920902a605fa00fc00b0c76002c00a86db005e0d5c37d8279222a0e7c0f5920906b2007c5b98ba502fe030c12884b50375007e1ac8015001600bc37d835704f20e7c88a81eb24121b6c5c381e70d9e1642005c01f001600bc08a80691c0a4f8c0968713050101a60058115005e0d5c00f86f504fa09dc00a8e2100d2457208ac02f06ae4f74005801f0c861b6c8898d550e461c5c128825906b502c65a4866b2315007e01780b1003e04b400586f70c9a2dcc9ee835705e6190c36d811504ea0a0c09384530e461c5c6cc81fc822b002c37b864d0c920d5c32180150db605fc1d1839f04a20dcc0c180c3088a257c0e08d9d1cce27fa00fc02f0162007c005864d022902c600f800b005e1bdc1ab93dd0c86005436d91131aaa1c8c38b82590c9a0a0c1cf92b108ae02c40558384803f002c01793dd0dee0d5c17986490c86005436d92eb0e6619346ce82530d1a04bc00f836704fa1c4414382890352014c1b6868d025638b2097c00b0dee4bac1ab86430db6444c6aa871705060de41a041158dee15c413e8d9d050609fa058c00b0dee444c6aa871d1b3a36642b88283174a236a005c0150db600bc9ee8357022a197c0058641025e094412c81f906ee086c9f18d4d016209dc89883ea843700bc1ab83770dfa0a0c13e41f98cbe1c5c1ad412f805e1bf436d8d5508a605fc38b827503f20ab40d4400b845604540058239225e00bc9ee864b043604bc10e42398c820452115c115005e4f740058d550c820964897821d8cbe087210dc57507ca14aa08ac02f06ae002c36d81150436094412d822b22c9086e08a802f0dfa05fc13b800b06ae0054034916483f307e4017411580160d8c08a825906e6459410d895a822b0d8c346802f06ae4f74005801508a61c8c11c835909760c3c096812f022a00cc15780c31206274449e894d139e26a44e6430f92b60ab602d89e6847300bc1b1800b27ba0d5c00a864506b212ec1b7812d025e08e44ce8032847309d42f782ad04720a4c8a4830e86df3f542ba845c86c7005401793dd0016355411d825b06c507f622b81fd0066399c63b41fd84ea07f411c435b9a360d6c1b743859cce13321b7c7230b9200cc84e842b098d0d8e6058c4d162e332c66e87d919b10d66005916486831bdc14192bc80d314340348ae71ad10c3e607839c85c7329c6698455190109fe38e845284fb00bc1ab817f07460dcc28441f9825a0dba00fc6f70c860d5c36d801f0c7e145c2fa86d50e2e114c37b85848017002c9ee802e8017002c319800b04b60054017931b06ae355439181f90c121b3c36181fd02fe09dc034832d074107e6005825b0c8a00bc98d871706ae355400a86db03f204b417186410886016c13e827f0d9e4b4c49042e3825a4f8c140c27506dd09fe02d870104fa0a047f5827f0d8a24341eb428184fa3acc02d8703115222843ab90a5078e09fc36283d7128e0d8c4ca427f80b64b4c019830f04ea0ab4149427d9d6609f492c80b90b32152c54e427d8e0622a44508757214a396c1b1916683f3002c320800b0c060054380800b04b600bc6aa805b06ae04cc0868b270c8a4c6c38b86db0daa404c36e8fd50e0622b4409859103f107f626780530156131c05f9050820300ec9da400b801618e4005802f04fa07f470b865f06ae005436d81010c960a041f2863f003e08ac17141fd84fa002c32f802f04fe192c0fe835b05020f94207885f099d0a0637e83570db6444c14087171cd231da140c6db2226355438b8d1b11b509fe36d802f06ae09f49f182750456457213ec00b0e0209f458f864b1fd509f6005870104fa09fc2ba8a1104fe3acc38188a310d609f438085750016197c8c5915d1676101c72284bb086e11e48b78d4684fb002c32f802f16e60a0410ec64b06b209f41a0821c86b302ac077821c850300bc5b983571d661c0c1ac88a32316457459d823b10fe177c6aa812d024e09d40bf86c50d86163c921823884ff192c00540b184a2005436d8d4d27c6054413b827f05024a4405881931a360dba1bcd0f3170d0dbe37e8357002a))) (q (ReplayFast.packedGroup 6 0x101418341db8e7624ec1ce8377055506e601281a9026a0a2413c864d03720ef46de81db1d9e28ac100864b041908067b688a51886412462c41db837209e432682010b76192c1de81db041b277c1c283e883b73b2c0ed8f6a840316ec9b98f6b26e63b2c0edc47f0506126c7ac92f51ecd06e66b0854303720a1c1bb873b12760cb414e88e122c20f5419741b98c9a4dcc765828700c23d8c39d893b067a09dc1f883771ec2034c07084d104663dbc7af81df227e0a0c7ac4025826a06a40dc863d052206a432685730a2a3db40dc807103b600943268515077a19349b989df0eba192c1c240259cfe0c9c204839d13fa07bc09e81e703c6164401283dd0dba41a43818a2f11561d640bd41db851206e60d4864d08fe06e419981db026a14542b98ef707e23db401c820d07fe3f2c6a082131ade0802106d00106fe0e7482081e71f6a12b4151901f1f964b2c0f18c1483b70a1c0dcc1a90c9a11fc0dc82370a2a15cc09a8ef7205a0f841f881db1eda0e6c01c8357261a38a410643278d8a0fe211bc1b9035219346de85150ae604d40edd02d1f2608dc0ee9068837306a432681b90a2a15cc820902d1f26076c09a82379f263bdc1bf8ecf1eda1a3c07d82368373102432681e703c6056408985910a2a15cc8348a3122b506a60dc81a91ac10aae1498159005a007413141a9835215d2138cffb09c2400a109c1cf039a3e4c0f38fb4841b400481682eb1dee0a4c070831f0566343c7ae92cc837306a48db857707e20dfc1068e831e7a06e41f083e326ce3f2c06c82130c161bec13c835720020aac1598333205a0bac13842ab87e20dfc155901f1846445c3ef934b1e15084e9b3864f067e3a441f241b9a36e15dc7418f3d0372193c34c833f205a036c109420d835246dc2bb83f11dee083432786990e720cfc81680e104260ef41f083e3064e36241f243278aee46dc77b90d908f6234482a8f3d20c600dc9da81350ece3db43f0937313be368c1f44213a05a0fc41bf904108120bb430f90d9064e41a43ed87ff11321a5c835420d8df60d5c0dc83e1041a0ac480f420d83720f8c13c90011dee0fc41bf881f222e45fc3ef875f041a3f2c5458c28841b12cc10b80ed205a4d2c79e41b984f2400437d83570c160fc41bf9041285a0db463481e706664b2c3e18fb51046407a0d4c63b0c921a3422381a883670de472941a98dee1b5c31d81a907c610d41ab92bf0c921a3409a911107e2084c99d8291051e0a2420781b31e4a0d7c7b08f5b1e9a3d647b88f1b041a3d4c0dc8912841b36ac3e5820d004211e47b58f4b055e01521afd3a3070a34fa157cf6b1eca12047b34213888a1cd42eb82af0dee1b5c31d81a907c610d422283570862084c7ae93311ad50abe37b86d70c7606a42228735072a4fd42eb821387c60f84324863b0d1a1b5c10983fd01a613b425f84b906e106a622281a905220a241bb843283531bdc53684450c9218ec36b82af03521cd42eb42af86ae0abc346813507e20dfc1328283050e10249eb837708a611640d9835f1ca6148c9d189df28020e146c683c1254a3bec7dc824701c632aa1c2c52313be19cca00435f9ec63d7c7a683a92701032e06589cc84eb1cec206820b1065020612b86450cca0ccc7d180a904ea1fe41af8293070a24840404275972e09d413b82b086b7237c1ad435f8dfa0d7a22cc6cb07fa4f52040c663010200cc221828f0c1110be23e8479085e163a208c47d2482131a1ecd1930b7e406a14bc72f23460a5c208881e852f4fdc8d1829707b1115e0408daa8893110c22488ec88a7078c21a4451a2862c320d4c1a908650f7e29783de888f29b405680c686bf0d7c95644458ae2444221ac02521e60562209c71b0e46104a219d29723490cb619e81ed01a609dc1ce8be9065907b625c81ec88631ecc149442b89561dda207c6f70dae0fe636786d3170d0fae1fc91cf00450f9632f83e5255244121f2c65f01a6163453a4133826635521ebcad516da228c43f8b6b16862d9414c8a8d16ea2d9c334825287ab443c45186df048a391c8569236878f09e488a43a58afe3c721c2c35d27f10de64ef85230c22500219ac151265a447a07bc0a7066a03da1bbc20b26490dce054844708a10dbe95f925d073d0db613c86fb081250b494993a084e309c418f436785064974403429b8cda0a6a0a6c14d073a4a440cc4363829a35e20cac14d032a07941ce435b87d64f521acc09914e10d5e016835d04ea4af21a1c7910f150d060fb903a8663495c3c0430f9e7a36bc77b42f3893618b2106c2f3041a3dfa179c1d503b23e5210ec06f0016087212cc66905350876179821d061e199c1db833104b20d041a48aad0b36389c11d8c0106660b7414a86e51ea21c140df92fd11450d065d9833184b20c3c198821d1d8a277c7a84331843a2efa179c30f04b2462c5dc86e505e63d3a187c21d04b24dac58c425996d608760058331061e09641db92191152199c4d888a30fee1f9410e8c0916ce2eec8de81bf2459087690c830f04b20edc333821d11510cc612c83b7243222a4333830f1362228c3fb886b14f62aa4701823b100e0a549b08a86843b0ce410e430f8016462c5b282592432228c3f28bb921fe0bce762923684b3002c1f8825905e6486445090a511461fdc3f286df061e2c4c1988ae307a246f44d981bf2681) (q (ReplayFast.packedGroup 6 0xfc415983ba8233190460940f7822e2d248d583b701ee1144982911b025e44bc8c292191676228c320887f023104be08b91ab076e03dc982834b08a22d2432186891675046660993f72315045e08c91ab076e03dc88d811708a2461418441198232114498283a70c7644bc31c863d18263fac8c58fc52235049e9cb83e88233002c31d9121225e4dac08bc633167503de1da9120819b285c54b812316a5029e4bd880300321df408c400780fa199436c90db04ae029c321863319a6001c30186c30da2176c322864100fa199415986d90bee2a04346872525a20e9c6708cf9019a1cb445d886f05c61852066c3bd186a0e7c1bf925d0199029e33280a7074e01f436c8724814f18cc32280070bda11e430185ef0d861b4432182570c820acc2fb80a70ade15d4762806f06fe0dbc346812b019b413c8108fe320b208940248417049a1ec43dd917f103a207c21f9005051238b2053c6330c8a001c30185db0c8619040538eb30d1a1c14451887f20d6083416540a78c66191400385ed08f2180c32083cf014e0a446a340a7800e17bc36186d104ae029c16d8fa306de01ba053c25706b218cc00386450c820f3c2f684790c061b0c36886cf015224846a38e8305122e9403783b7127636244bb8b97186643548628118800f190c32282570c8218cc03e86650db24f2c0668725074e0edc08b800701ee029c095868d1d661c1445090a520d607fc92d8fd30a01029e39283b700de029c1d38359025e15d42eb81910412366c14940f784ae4f2c00380a70db2199403e80cd0e4a191408b8633074e49041ac86430c8203dc093812f0aea0644104829301a60c3454083571901049e1d381270ba23faa093ccd3074e3204653811d88aa415207bc6430bae44ba003c63304ae033416d80070db2199403e8725076e190c32085f70f920f9c037868d186a2a047f390331e86049c8034007823a095c06682db0c8a1b64332807d0e4a0e9c32180070aea03dc0c885d681ef49741494007823a095c06682db022e1b64332807d27961c941d383590886097c32186450016001c7ea80f702924e74016814d05260c14530414d831617520a4c35902920a240ca88d501a60e741538b9882930a4c1b1910c800f095c9e586330c8a49042fb8006823b095c9e586330c8a1b64332807d019a1c941d392410c8617dc7f5812f000f054c79e8fe1205a001c1118edb01b640043b78289110e3bdc1038078822f1b64332807d04ae4f2c0668725074e190c32285f701a2045c16d82270562088408e812f0aea259c2eb411d8ba23fac0a9411784ae4f2c26086d90cca01f439286450c660e9c92086410d1a13b2066c0cd00fa199436c84cb05a60472066c2870522190c3208633019a13a485a40cd8cca1b6403e825727961c9416383a70c8a18cc6c084c101360cac199844304be033436286c7234200cc37f811702920e744f09173253a053208bcfd503e5033633286d900fa095c39282c70666190431993cb0982026c221825f019a27841f381eb12d903369e584c10136097c08b84490199045e1d3809b27961b6436a91a1073e12d408b806f08522a0461a8aab1eea3eec0de8f4280fb199436586c10d921b3438b86330c82095c3468379047201f4260865305c908e636686c1015a48241f3823924510e564f89260818326cc45e87571f7a33a4060848a86f31b6430487150da90dde729821d26e50dc661a821d15bd0db637786e717b90d7e20c8dbf23fa02821aec6e1105a43e21abd0671df6122482c433d8af24f0a196c3bd14d90c7614c878f245903fe1e1834b0bba3eb44da942b117223042e5886b0fca1fdc8cd809f0bf648b469c80ff0836160c418859c860f0f0c520904b26d60fa476e875501ca074c17a8673218501ae231806a85e32cdc1228ae0813f204c3f587fd013d0aae38292190dc23242151cd0d169909ee07d8f2884ef160403b427593ca2aaa099c2eb138901660998cea806b016410e803484b308b40058262846f1cdc32f82590d51084e39d8d1c841b10ac32a420183b6487c6da41db89a6222a0e6c48109f106e640a8db4836746748bb852709c24e6446141a99c7e11ea041c47b08f202fc3a04025a0323d82007c00f0c8a003c32180830c8218cc2ba8fd5026a00941004083801e190c2ba8fd5026a4dcc7b64025870a0c72007c135037206a4007802505220ef432680830366192c10641b3894e0802041c3f106fe4dcc7ad8f611ed60bac074808305660c7c3ef9117138a0a3c7ac40839ec23d6c9038f1b05d60dfc1478f5926ba2712012c00f004a06a414880830e7624ec04380ab27ae1294267400f835200940dc81db07c606cc27a84d107f60ffc19f833307c20ef42dd864d08fe003c0e6820d8c7a08320e6cecb1ed60a3497b8f58801f134423f93731b4e3d6c7658f6b1ea60c9c00787a71455003e6d381e7073605645e48f4d269e3d6404781cd1ebe00ec178800e836706a401281b903b60ef42dd863d052608ec32581b31d963dac1098201035218f432680250372076c1de864b052608ec0d985bb1d960f8c7b582131b4e28ac767839b0869084e23f84a109363d947b3803d25e5076e39d864d07e20e7449d81e703b6084c11b93731ca6277c9d1827b230a0f5c14e423786fe3d6c7b18f4d095a3d7a109c73b12764b2c016835d04ea) (ReplayFast.packedGroup 6 0x28e7718087806e3ffc26b8041183500060468fff2006135c02080bd01ee14640818a0900c2000477180f31fe6021c7fe80a3028f0acc15d82b71fae343c7f7408780c23b8c04387d0820701047ff80d524c103de80181d3011a3ffc26b804101aa42dc0f7804100c23b8c043895512ae14cc2e940419ffe02fc7178e3108fe01048008493091a121c7718ff91ff603cc07580f1084a38747f98f331f7e11d4802869b0b9a0bbc801810303a6226c07b853500c63e12081cfff008240042468ff909263b8c02884871ff6109405b88ed01e23efc2e680f30ba6065420481811fed03de7ff84d7011a03543a94041808211fc7ff80bf028e4ee430e853301ee36047c2900301e603ac078821f00c63fcc7998fbf02061dac50482e90c8e3fba0a3c0411ffe035405f80b71c5e38c4802900302fe3fe42d6842517da1c1c30586510c4214642998f8500c607740c181471fe603bc07a8f331f7e506c2e3819d1eb6016c94a88d3273906760e18c6b25d1065605d80bd016e23b41f7414780c6400c8028fff01aa02ec05e80b706221a6c0a38f3300ae03b44768fbf07de10247fb894f045d051e7ff90050d36400c0ee806309b20354046822f1fee051c5198fee83073ffc26c80d501e603ac7f98f3305de02348f9810282ff400c7ff84d901aa123c77180f301d603c47f98f331f7e1a6c08185c7244501067ff818d1ff603cc07580f100ce3fcc7998fbf011a040c3b58041200a0bbc504900280830104801415383123e12020c0f31fe603ac7998fff01e23efc0818775107e135406a85c703a613ec34c804082073b6c1478fd6808303ac79980f31fe63ffc26a806701aa02fc1478fd700820aec08182e91ef63fba0a6d3130293146c801412f821e3782093c0271eb504660e99002822f3a747ad40f79dc63ffc0c6848f0b5a3fe2063cfbf1dc6506c0b787891eb502c614c866d075a1fec3fe86ab118226ca056c6ef0cd6177c1e88f8f229a1cb4245886b117622f42fd886f0eae2b0440d40a98c761924536868d0159025e1a583c30dce19f42f18ddf0ff622e43fb919b1a7213fc9e84081810202a460940818102446c336918a810345743888081012e2cec10e912f016246ac5d9911b2316031c22893050dd60f4454940b1812e2cec8c585df223602045d99057117222ec07b87f708a2045c1dc83a722424c140a68349240a0bf40ce80b0822f446c0408bb320ae03dc22886eb012e2cec8c583c91f7a0a54005912122063a9c11d83110f4503de45c87e5012e2cec0408bb321de03da04bc0811766446c375915d0e22025c08b912f018e114498283d102321cb445c87f7278e462a08cd11b231619b408c4117a23602045d9811707a24c1208bc11901022ecc88d86eb022e26cc8c541179f62446a04bc0810c86025a058c08117661bc48ae84ff0d5e140c2828595231612ac32a8881110a43d43f888130ffa02045d9834922ba15ec1db91ab260a0efc86e83af21fe3d0474f83f7049209048e184028153045c040821d0c9244ba040d11b22ba1c4405880810e6244bc0548451001644848c281178c822cea054d11b022e2cec8c585df22ba1c4405880810e6244bc32f8fa5047604bc09380a920b504be08b8b3b22ba1c4405880810e6244bc36f8dcd086e48644548865114621fc2ef812f16921cbc33e8dc904ca3cec32b412f8cbe060c14a8ced0956131a093d15d0102385c38880b10e6244bc90c88a310fe12d46e48b490c72020208bc0812316045c3178b48822f457438880b101021cc4897911b0cba1ce433e8126810302c48ae87111826045c897814916921b8438288a911421d5c852890d223619cc1ec919502a611440bf8b3b1d9204bc39e86450102462c7f5897d12f2093a0bfc15308a2199c0a48b491826045c89786e10e0a22a4058824b2315054e08b912f02922d24370870511424294609911b1f5a411c0ef867311521d5c43288a310fe0dfc8e982972315052600591210162304c08b912f0c662cec9b584510cce462c11a911a825f045c8978c1301620c4418c84510c66095c3d1918b02fe2d2208bc6431676304c8ae87110016448431d864d080e045c8d580c7260a11444ba918a822f2d2488d86e7260a03fc946932104f902c605880f780164482058c12f08a2045c5a4871d016203dc0038649167631bc89740f7825e114438e80f7000e2cea07bc0b1022e2d240978451074e0534376930506960dfc2ee864b080e115421d84390c9244bc382913720ba216c451824105f2019413587f723361efc7a093328163045c5a4812f08a20e9c0a686ed260a0d2c38e80071676177475f8249048202c423f864d225e1c1463788a30fee466c7a085030a0a43b4032806710b502c609784510e3a052407b8c13000e2cec982834b022e2d2475f82410492177418a83a7029a0dfc203845502a625f44bc8195086e462c058802310ea21fc10641958bba1bb47848d6310d2140c28288450e861a9430c4153880e045c5a4812f08a20e9c0a68c1307d6462a0a4c11716920524373911a829b0dec54e4149822e2d2409784510e3a001c59d814918261774982834b22ba462c058869f112221fc8cd865509fe4d0a0a4c12f08a24c141a5915d09760e9c07b8117169219243258337225e11e42b78feb0dc226dc81a905f038a0c8a097c36101ee))))) (q (q (q (ReplayFast.packedGroup 6 0x119c0b285cf1eb6469c9ef813480b301542dd80431ff6135400480a31f7e05840008e2f1c62082c06a8ee3031a038c02c80eda34e39ac7ad801d00ae059427b8ff91f0a20e420b815923c2146422f40599c6238bc000816101463efc00480550416035477180e30e760fc40218ffb09aa019c16b8deb1fae0b3c16a805881ab14a4903405580863fec033800901463efc0b08001042e08640e581e103ca0fc47d390031fee023c02a9207185e0acc0bc8ff280ab010c7fd80a31f7e00040b0821703c63e14801852703c23e9c04781e51fee072c86c82190c3e135403380091dc6063407181651eb6469c1428d431fe60154176900523d21a548f093c080b33fcc89f8fee809f129c741404380120584021849f1d05010e00480a31f7e05840008e2f1c623b8c021804f1eb6469c33380d500b210b43e884e71bd607846f440d58012028c7df804f1eb6014c85f8ee30936119a02cc777234d013e77180431ff2028c7df816102ca05cc7c2900103c614cc24d81e71f4e38bc0ae8e31064e123c3e88c731ffa400c2ca85891916169410040438012028c7df8161000238bc71880431eb605940b98f852002078c2998041092a057419390cd2481010e2128161234e13146f580cf03c6119c24a8bed00b214b444d4009800205840218ff900123e147268ee302ca01747ad400980863fe406a8ee3001206340518fbf1e66058402740d582c20004726404f83c602ec000804e8013028c7df80d51cc63d6c799816103ce3e9c0de81e302b203e40218ff90012125424c80ed200100263e8900300123ff2076c1731dc5035679980431ff203547ad80a31f7e05840008e4d1dc605cc8008533031a09c406cc1e3009d03560218ff902c2002c4bf404f806e306c2dd821680873ccc06e81610002010c23f8481091e3fec771828f01160a447eb80211fe60aec76d87d70ee640143f082ef1f01010e799804f1dc6010c05d93bb18361d843b6859b1635013e79980d90042013c06a8fd681d70b847c240d581ba058406a82911fe63b6c3b7877523c220fc90590050fae3fec26a882104e613dc80085190b7615c206ccf3302c2000404580d5894e127c80088211ff502ee26b9002816f04d47ad40a3816e3e140b081631eb6028c771804d000205ac05f9000816f028c77181610176043c7ff80b7017b00047268ff903ce146443b84a7051e0a447fd8e831fae3fcc79982bb04c102de8008171016e3d6a05dc0a31dc6058400080bb1eb605c405e9000818f000405ec0bd003a02fe253808a817b129c8018f5b000239347fc80471f4e06dc7178e311b9e3a0c7eb8f3301b20d7c7fe82911fe6229c2578ff70ed607ac0ab81591d1e0f7c7fd827104a2019c16282ef200902ee0518ee302c2041c05bc00b026d028e0b78f5b02c20176005813480b31b44363829e8083044429982e08067016c013c00b027100462698ffc8007146413940018002400c05d80bd017e3ffc2e38fbf11a23ccc07a8ff3028e02ec05e80bf1ffe171c7df88d11e6603c4771804106621e72000d00300023fec0018f3300223efc07880a2802302340338fff09ae010406a805d00223ffc26b80271dc603cc7f982e91fde040c41b876d1db63f5c1169358804f3ffc26b804101aa4ef401b807103de01047ff80bb016e38bc71891e1110e4a0486f8161283605bc06390011eb6041c01385190dfa14bc13989171ff2105402d896300b1004680280331fe603cc77180f51f7e019c0208fff017603ac0768889107220d4443801110ba4a0434385b702c2506c0b78519024d03b60198ff301ea3efc0798ee31ffe135c02080d50cee4ef4008c04101764784443846500224a0428c8f8502c205bc09340eb9f7e02347ff84d70082035402eca0924c100ce04680671ffe135c02080d505de0fcc41a882b13e20b140ee8ff71f4e04bc7c2400380023fec033900300823ffc07780ed1fe63efc0018ffd012600cc80282ef0d3608aa019c0eb1dc63ffc801804100ba00cc7fc405d89ae4ea2019cffd012603b47df81d301de3fcc0758ee300ce3ffc020805d1fde0ba417f80330455017602b8ffd01d63b8c7ff805d010e0b343038258810f3b8c0808fd680bb3ffc26b804101aa1d7c3b49177107e457c27e80338c161a640ad400380061da441f80411ffe135c07b400381d63b8c0018ffe80033ffc80184d7000200cc7fe805d1e6603ac77181031072221c001c4c1000501768018fff09ae01743ba883f02050176801800100663ff421680b7010e3b8c07980f11fe63efc1748fef21ca3b6c74e8fd71eb64d6c1168be680673ffc26b80410176040c41c8837110e16e43b680331fe603bc07a80f31e663efc7718e9d006e4a047ad90df02c2506c8008533004d00ce0208fff1c5e38c417682ef05d23fdc8028fef02ea3ccc76d8fd7045a05fc7fc805d0f023b8c0788033022e3efa0bfcdb50af6162454a8fa6806702fc05b8425093200cc23b90d70c4a4a520bac0eb1dc640147ff8e1d00074eec7fc40019ffe400c26b80011e6603ac07681031dc601847df8fff09ae010406a883500060b140b0817528363e9c800853303cd040e0208fff01ef035427b400380c220e441a88871412000c03b40019ffe400c26b804101aa02340008f8500c6077485b40019ffe400c26b804100023efc078850b1dc5) (ReplayFast.packedGroup 6 0x2be06c8f33200640040138f5b1ff6146c2608fff1ff209cc9c99310807f400c0578ffe805f400c01780d91e663ffc0579001001213047fc848d152e02244ed402f81b23ccc7ff90010b86135c0138f5b09823fe4246802f09ee20e48d8803e805f3ffc80080af004e3d6c2e184d70012039c7df80b51f0a14742cc802e815f3b8c07180ae81df40040048001030a022c02893951ff103660138f5b0392000a05ad0c91ac24312057d001004e3d6c771803900123ffc24985c309ae013201fd2530c1e3e12009c32900ed000e057828f015e3f5c0138f5b002603ec7c280031ffe00fc0048001052239347f98189030a0aec8008fbf0b9a046427840af9dc6009c7ad8fff01ba00fc00489c680273ffc06e80271eb600fc00480b480073ffc0138f5b007e00247fc888d16363b8c3b791e10f0e004c2469001000604a2009cfff1ff2002401380131eb5000e0138f5b01f603f47c28fa7031221dc0f380031ff5004e58d876f0f0e03746dc80132679028e801805b11661e3202ec4950fa1016e0138f5b001214642998e611f0900de2508519004e3d6c004803700b614cc8018f8503ba4b043c690d30eda1d949408ee30f96017201bcfff006e02bc7714037814600dc06c8fbe806f009c7ad81c3006d036628c8ffb0146037400480271eb600fc03b84d50ebe45dc22f801301de3e140c38ffb09aa000406c40ef8012209486980b79186400a057c4c11e66028c7fd84d50a32009c7ad800100a2022c05790010a7e06147df8e9d248a1eaa057c0271eb600243e581891f7e3e1474e81cf01e61daa051c5191ff6009c7ad8001090e063480084c10f9639347998fbf03123a747c2876f23624ba202dc47f1b02109c80180af0146016a057c47f0fa214646c084e7084e13047ff8f3301ba135c0508f850206028e0288388814302340138f5b0012000407d81dd1b5a4b04173878d00321db402ece9d1f7d016e771847f0fa214640138f5b007200247d384c11ffe040c79980dd1f0a06f405b80a080ab1464293805303ce3e12029c51b0a4e054c80040338066109402980510932112c319924080a73ffc01984970fa23ff477180e3004e3d6c01c85bb0012014c8638ab71071014e0198fff084a125c029918d200a490423a80d100021a6434d8ff300aa3ddc38d86670bae0d1431d8fae80ab109402b838880a7109424b847509a23ffc77180e3004e3d6c01c85bb00124004249804d867601da019c0331ff216ec7ff804d2006135c08b8ee3093a06442ba863b010501367ff8fbf0066009c7ad8ff90b76002480184d703a6049c771849d0fa216843da8f32807b4b9c3c881da80673fe47ff9001091a16ec0048033093e1f4402c40339dc64b9c02a8769107e076c15f8ffc804f00cc7fc80271f0a3ffc60780a2804f00cc7fc80532002002401381091f4e013402d8ee3007a03dc3af919d010e21e202dc08100a601740c585d2809b00cc7fc8053200212347ff402780663fe40299001009a1244013404d827a01347d380af00b6009e0138ee280b73efc0198ff900a6400404085bb001201c402d81990eca1ebc4e5885f1e6502be801804d1f4e014c80080090552434c3b280af1dc6062c02e40af80663fe400492e71ffd0136181900303ba014c800851d00663fe404085bb00123efc0138ee3007a016c057875f0eca46743d781450aaa0dfc1f8806e804f0134013405b807a437a019cfff00663fec02990010012135424380ef107220d4443805b1ffa130479992811dc6303c02e818b1f0a3efc28f81cf01e503be0198ffb00a6400424384d5010216ec08380ef1dc5041e0198ffb00a6400402e818b0f563efa077c0e309ed016e0299001090e47840a640338066014c80080810b76002407c810702123e147d381d500b63ccc7ff80bb010e050c3ca883f01de3b8c86a85d281df3ffc0299001010216ec0718493002102ee004847f09323b8c07180ee80b7125c0838f8502123e9c0ea80f900a6400404085bb0012021c0a191b121a61eb43b289cb1f7e4354771928109263ffa029ce2f1c62051c029813701763fe402d80330e8a042c3318f7726be17ac7f440bb9ffe0434051c0a31dc5014e7ff810d1dc6014c7fc80a3817604ba029c053028e109424a8033089604240518fa6828f02040868ee30b763fec7ff818d09aa038c27b80b3107104de040856b00b904be04081278b76045e00493ad25cd04360c7805c8023130400884f682073ffc7718493031a14cc8004101a502035c45b40f79dc6002403d40f3a2ee467422f8013028503be2608ce51ff900de0738009006e2812076c0e700120d0a05bc68310f102ce7718009165102be2e2855b21bd028e0838f8503aa04340858425001238bc71886031136433444b929509a211e47fe8fff20061464298858910f240043ca85c310b216ca043c51d2005015600492e70ed220fc3b288470ab2076c28c805480b31ed426440558fa23ff2021c00b001e0572004cfff00863fec26a800901463efc0b080011c5e38c402a85bb016e085406a80591dc6063405780ed02c200040518fbf00aa02dc10a8059015e02cc39d83f11c6238bc00480d500863fec1598deb05ae0b547f99347010d02de00480a31f7e05840f281e3073a03bc741864d0c8a002c1bb80b681df028c7df81e31f0a00240b08e311dc6)) (q (ReplayFast.packedGroup 6 0x400431d856e8007004c01980111f7e00640138f5b064a00a479984cb000618140de8f2f19e63e9a014cfff00323ff40098e1d200a137c02b87450b76000477180111f7e38c47358037074e124c76485cf200100060149001002600bc24c80111f7e0004028808b030a3e1404380271eb603ec00c8ffd1ffe134c04980091c3a0a448028ff305de03a46d681dd200500be00c80588053004c0088fbf003212740c887cb1d061322009c029005e3fec0088fbf00323ff40138f5b00123ffc01f90c51dc6063401c80e3002500fe7ff802900223efc01781e31ff600647fe80271eb600047178e310b7600fc0c280d51e66000c06e9391037a11fc7d380bd01dd00fe7ff80191ffa3fec26d8ee3031a00da014cffb005205248004037804e3d6c004803901c60132014c51900223efc01781e3004e000471882e1030e00a408981110086029a017c0191ffa3fec017878d0b723c7c2bd90030b123e9c0088fbf03c24512017cffb1f0a009c7ad80fb001202da008c0371e66012c7fc801120063ffc2e381ef005e018c03080671f0a3b8c7fd8e830312174c1488e1d1fe6401434d89c10c9218e432089c324820cd410e89be805f400c7ff85c701ce00647fe84dd03a6024c0138f5b001200bc0e28c1c805f00dc799804b1ff2013c7c28053005e387480282ef05ea3fcc7548fee805f004401b8f331ffe3fec01f818d090e00bc741403f80323ff420e888723c23ffc07380271eb6002448b803f256e3b8a029c0371e66012c7fc8057012a400c7ff85c701ce074c00c8ffd004e3d6c00480010f5a20e41018205218e06dc18a80ab1f4e3fcc16482d1021e40a40fc8e930b1d013e8018fff0b8e039c0e980271eb600240278ff300aa1a6402e900500a646c43d6832080a7009c7ad80fb00963fe400890030012014a02ec2e7006e3ccc0258ff9000238bc71882fb05ea3fdc7f782c9098a10041a24055804e3d6c07d804b1ff2400c7ff85c701ce00647fe84dd03a6002427d8839107646c43d792e90282494c46182050a320dfc8008ffb07e20f145f682311fed013e0138f5b01f6012c7fc801120063ffc2e380e700323ff426e81d3012600240fe9005009e13ec41c91b100a74ba4461851919123fea027c0271eb603ec0258ff920063ffc2e380e703a6002418a82051c3a1eb47fd91b11185012e01b8f3320063ffc2e380191ffa002401e8ee3086e1ed2008d0031ffe171c07380191ffa13740138f5b08fe00447fc804708323482008c0111ff600dc79990031ffe171c05d401188fe00dc79990031ffe171c07380191ffa10740278ff90096400428d891723c20042027c0191ffa10748018fff0b8e039c26e8009007a13dc7718839007e478448b404b88fe00dc79990031ffe171c07384a30166004641c8010807f400c013851b00aa149c029804f200100be0c49000803300647df802f1e6600de0138f5b0386000a017c0191f7e400c0e98fff00323efc80185c709ae023407384c3006e3fe40178009000238bc718820507e200fc02e875f106a4b9c27b84fb1dc611fc34c804b240e3a0c22d83a70ace0f6a01fcfff00323efc80185c709ae026c7fd80e7005e00fc3e884f7093a03b4771409b9ffe00dc7fc848109aa00647df80e7004e3d6c0049003011a074c2e3820309ee06dc41c80ed1f4e4784771805504e5023601b8ff9005e00243d687a9110e01749738ee3011a3fec24e87d0811b1ea402e803f001200dc7fc87ad110e4b9c77191e1200600647df802f004e09cc02a80530366013e0638f84807f00dc7fc847f09021f447fd4019805e3ffc02780191ff6126c3e84019801200dc7fc80191dc64b9c3b4883f0ebe45dc44380e300c2013c0178c11011a3e1401f81e31f4e023c04d81d92005026e26a80371ff2026c00091e905ce034c27490050cee0732046c02f009e023400480371ff2006477192e70ebe467405b408d804e3d6c07c80fb01d5006600c8f33005e00040258191017d013e01b8ff9005e002402e875f25ce3b8c0c8804e80bb146401b8ff9005e45dc8ce82731ff6016c801404f80323ccc027802e803300dc7fc802f004e3d6c02e8519003206440468ffb1ffe000c06e827309aa12040de91e11f4e20e494f92d6811b023406e8ffe811b00bc02e85331f0a400c2738519004e3d6c05181bd1f4e3ffc26b80a08033017428c809d011a00bc0138f5b0012000477180d7014a06f47d380af09ce10b4299801920063e1417380fb03ba36b42729433200902be7718519006e3fe401380091ff638ac13b875f22ee09c43cf40a59dc6035c0138f5b006e3fe40238009014638ac08040a380ba009c7ad80371ff2011c051802e80bb009c7ad805d1f4e06f4001405d805e00fc7c2900303ba009c7ad80fb00c6023401b8ff9008e00240008fff01ba017426b8ffb09ce1f4400c847f093a0b9c89c80f680bb120426a88c30a4e1e54414879e806f00bc0138f5b00121304799803700ba3fec7ff800301ba070c0de8fbf1f4e1f2c771818d04ee1d7c01f8f850366400a01fc10f05c100be05780d91e6600fc801802f1f4e40040138f5b001213047ff8ff9091a170c05285590aba146428e870100663e1413a90c5036e3efa052c5c309ae12340138f5b01fa0024427884d10a245548ce88391b72494c27b81b71f0a03a47df80a51fe5) (q (ReplayFast.packedGroup 6 0x7609a83770159004e0b086490c9618e40588013026a00740168641067e017c7b080af0166150c7ea80331d9e07043078cb51e9a068c60540b39d9603840308161067a0dfc0f7874907e23db42ba94271ed63dbc28c8d1b054a2c5c7a680b31e9205dc299879707061f4c3f287f718f22a6c5fc8c9506d22d5a057cecb01c201840b0833d06fe07bc3a483f1015e3db42ba94271ed63dbc28c8d1b054a3d349f280b3811e135c0ee8e750c6a46c47b88a830ce23d7a057c1610aae49dc5f990491905017e05886390c961904324833f02c24dcca0080cd2472394c37085570e06228c4358e0304760a4c11b925d06ce15e495793a2805b1c846d3912b077a4dcca0092391fca277a00ec6490c82192c2c98161016204d431c833f0e720ddc80a83830b5a13ac05740158af2154c73f4013816218e432586410c920cfc39c81610f0634ec6c4840900be1d240b08e5903d600741cc839707360a4c21a8013002a14bc2ea85531a8100760f58157005a00746de8ec28163192c320833f02c202c42098e8304aa3a0c90140b18c96058474180f11c9a480a057c65f0d5102b66d38da90e49009e4fa802714f502ae6b080808153002c5ad405d80162d9a018c08100620174832854f0dc6152c77280b922d6373421b800b053a4dac02d832e80bb00c483280310a9602e4322916080631c0402e82cb00ba020401885df03fe48647d288a3163e107c14d81fb0cce499a018c05d010207fc0f88641083e19b43808fd507d2476c1de8311159a00c202ec0a90dc602042a1805d1886336c76c8c4f0e0a228c4548757015633346e684370c7a336c2ef887f1422336c66f812b041a138a055c87f0c822a443188cdf095638e466a405d81520174055847f015a02bc4c28aa31302331402b8637199102be23f86410c6233444c38aa51316015a056c67d0bc61b8c90c92871152146c89d40ab88fe331c4c6898f154e19043188cd7006e333a02ec0a908fe02042a1805d131a263c553863d199e00dc5088cd680bb486445090a511521d5c43288a310fe21ac04086e308fe15ec2a18dcd1c0601740248a11015619b410d40ab8c7a3342054c47f0c8a327c65486df2432228c43f8ca31b9a02a421b8ca5256a18dc25590cf194102a654e896f12d6015a053ce0316c902960058b628147118c4068891241d028619b82368137278c3338649013602760548d84813738843338a170c7610445168a250dce026c50180ff141d026e33984550d1a4162049c0551f5902363218c7881173bcc2c180ac810f192463f4057a43219b48ed88a90b360fa494382ed0eae015c34e407787a246e2017c6e1005d01d60ea935080cf25a4033405d8dce0b7a02dc56b04b9016602c8c790c8602046418c8100b618cc32082b3243222a43ab85bb18fe02e40e083cf18e60fa494391950d3a16bc07482ed09ee20f441a87e1063e0f0c495892913e1016e2dd864118fe0d8402d8633079e1a3433183e9232a3a1c1de8311159a366400781c10171016e319864118fe0aac45188a9114222b43fb8757214a204c02d8f4100ba30f45838c9106321a848e989a70cee19d41fa806781ce074202ecc7f079e0fa40088f0d07a624fc61c941100ae464a02dcbfb17be2bac18c94110c662fda02ccc79175a246448a86410c8618cc63f8bab174e29e401bd21911521d5c33983e9208e50448c9859b006d015e07484d7072901562ee8673117222ec45e886b10de1d5c784870d09021a72029c6ef0ce60f24910405187a202c2027ca8d16c90136026824506320b0c02781c906d5013e3f2880d038e269a026c2450faa0e1c87a881110ae0daa023c2450bbe0d2c14c92251fa217fc3f487e3008e0e1c43391f905820af432b865b05b2036c0de82fb09be075c8fa404b84f20002021c333076e25dc04040419e1221ac4488869214a19cc7d6886d2036108498c403f90e21a7a01ec0cf03d900de26b82ed01d20e52019caab14e6276a018d25b03fe0f0c280402f8dce1bb468140298cda0302013c12316710066370834d0c2d004e018802104c500461e183e88013125c92040038dc20db2000c0030026000424b8ff88003000c23f80271eb60004771803900120ab40138f5b00023b8c00c8ffd0832000c01c847f1031000e0008ee300063fe4008848f1ffd00468018011004e3d6c0008ee30072004c00480292762016a014c0110012009c0018f5b1ff2285c000819702964e9c00c8ffd2006137420c8ee3007210f440b8815096236fc2bd90a71f4d00460018ff900023b8c00c8ffd00123ffc801848f25ce00f4639875f0b3e06e2001c0011dc6004c21280030a3211d47ff84d12006004480084930b8600da008c013084a000c28c8475231a49040088fbf1c5e38c40148041030e260c19390cc8053400c0008ee31ffe038c80284d1004e3d6c01c80191ffa024c0048f8503ba00a47f982ef251d00a68018f8503ba000477180e3200a033c068806100223efc00c8ffd0126009c7ad800900521d7c443919d256609ec7fb837f1ba500a60008ee301c6009c7ad8039001201d2001c00300023b8c7ff80e300323ff40098e1d200a137c0138f5b007200240149001092601dc3b4883f09ee170c801402980023b8c7ff80e3004e3d6c01c80130012400c4dd805a8007000c7ff801300023b8c9208c730926) (ReplayFast.packedGroup 6 0x2fcc1e88349009e1b9c63f867302ce017c45c88bb0fca1fdc43f87f121ba48b416c8e9f071a0e3c02281bf01fa089413481d5017215ec03a85b50f42178c71c80bf08463bca033c0eb009e2c0401480570dae02040338b7b14f2262405087111c922e42033c05725d619cc34c83610c1604d406680598d1a3dc2028c5dd0ce6377c4da91e3285622ec45e80e501b6172c43787c70e1a20fc6a5404f80a2031463f804f00ae01643448245068e0d2c5bd86f7010901460058b52809f013c0468c790bba002c3738057018a31fc3398e15120a2d3407c8b410166377c308835100be31cc45c8247047e466c082850310d603bc784404f80ae014c04340298cce023463c802900a2002c5a68b4115a62d641e1806b18fe0c641fa880d10fe013a028c06700a101ae39187150e62015a033c057010e199c0458b07005230f418c80a308c601ac4068891134e0fd435082fb09b2019a045c6670052022c57c8c3b23ce0d2c5ef408b8e2a015c391808b0e6231fa045c66701162c02050d28d013e2302045c06b009a19b454c40298cce00a40028b650142015c31d80290cc631e45d48b051c2a3232014c0eb0d32015c014863b079d00a601480518cc631e2014c029014200140288b37011625d4570408b8142015c045863b174d014633380508117015c05080ab0e461c6c05b8a6d0666362471981e5225214441f7823b11b20c2c16d829308ae3a0a028c02906a2177c00287230e36042c08486ef016e01447198f8f00be2b4c124808a821718ec02b410986a232440288b02805300a407540c58c92015a014c029016f0284002808d18f22d645d6834923ce199c583408d8c86015a014c057011a028405b800507e2015c31d8ba716aa1bac1a491e700520cb458140b78bbe19b434c80a1000a0fc4391871b00ae182c373868d018a0ef45368e331f1e102c178886b10fe0c4414882871c8a38e45ba869f1df6000402482251126223c030838110de1e6c852870d016e1cac2908a76818b1b9c01440b181d20312050c66700ae1bdc00287150166028447a80b1001d028605080570c7602cc643864318f203ac76a80050e461c6c0848e33048a2d945a08f8f10fe26b2084c0570c8631e431d8005191a2fdc4ba8b54816702cc05540eb810e015a050c057011a00145ac8c9717f625d4583405780162d4c640808100ae31e4641821d26d6030c4518b0118fa199c14d80a118fd015e6408081190631f4320921911521d5c63f85bb23b619b41f4928705da470426b80e900ae23a4075926080af190463f895100ad041e005832f053a4dac8b040c18bce179479b80c081f717447d785d681bb184c00040d3959a003a063c223017901560df87f48033002c00c8055188900665a780c7189a1ab41248be1020e00646238279018e313406188a30fca2a3c09087f710d648b40df863d1a2e30dc000826d0d45031e00c863b188d015618b801981f6312c8f2801900aa3132036c0e909ae031a00cc107018622a43ab88a30fee1f9462783e901f6312c82381df06fe25045f083d301ba2beca0891930636135c00580c701a62d3c8a891911c1241241a58243026608f415a80190766179407e819f00da06aa06ec107018622a43ab80fb1896313c82389410566312406480dd2799015602a864318890156627810701f6312c0498c4d00aa193461b40db8dce19cc2ee886310ca363c0998616812719cc2ee837f018600648239411226e0fa4454813310ca1d5c88b870d2326135407480da80ab03ec62586730bba041c4a0800b00aa024c5a7901b03be02040848c4d01860064a08918511520bdc3ab80dd2325042607d8c4b00aa406c083847f00162d3c305873325d636742b08c3f08aa16ac620842f026a047c7b34107821631140838c47021230dc07d8c4b189e06b4049410b80de190c62641078c7631343198106821319143268c4d020f0874622410388aa216a07dc0810c72311c3248c4d00162d3c07d91cd06962f8207dc649189a1904622821d0c8231140058b4f04820924081864b186e18e46238649189a1b8433085dd12820dfc07d88a311521f944328ff10cd22a3c5f08c4f07d20d7430a812107a6113c07b41038c82040c3248c4c8207002c13f8c4481ff32c43368cb281871c2490c80c303fe1c1437186e10c7a33ea061c7050dc2486466a921901861c242a192190e02330c07f91b281872384384921902be3bac06141018e0a1b8490c8cd481ff0544855872681f7020458f870881f32d641e88b4081ef035435240f38d761b6473b40378c4e4b42016c02d006d015e016805681e300b418340ef805a43b2076c02d141103ae01689f081cf00b442940e1805a201206ec02d25dd036e0168de481b300b423640d7805a1d2a00bc02d002d0356016874281a700b411440d1805a4992067c02d1055031e01688be818300b43a640bf805a1d1a05ec02d113d02ee0168d1e816f00b428340b5811e39fa059c561010102c690e8080815f002c5ae409180160a72047c3931b4d01f6359884a80bf1bac7c14047805a011a020c3b700fa084a019c041005b00cc0169219134500ce451800b0fee24bc7a0890a805b268c0168945125e00cc047809107621ff4460928d131618ec4cd4033932619244cd402d8102266c0558569000a15b448588cd11de048c4978d4f1e81)))) (q (q (ReplayFast.packedGroup 6 0x459406188a300162d9c320833916de08dc5b2404981020104656800d0102007402291650186228c470800b0cce0a6c7248b65156a30644ec81b0808b0204048801d25d619244708a1f0c761a340058135005603fc7b8402b82462a7a00ec02b003a459201cc041010100ae47086df00561a648298f351176428c07f8076805700748b2802b006b0874656402b8c8232ca010c6411cb5007600e80ab01021584832401d815602042b688e101222a7c5d88a1f0692383c3f187ed00922ffa00dc37f00dd005636f83e9209238243aa867b008a0ad4492400d802a00846078015003a0224006854300361adc36b86bd093e18f41448e851ce614f40154021802a0074044800d00361b5c0108519093e18f41448e851ce600ae06e86b48043023c006401d9cf600a40068487091a39cc00e8e70801b006c00687190e3e1aa401080150db21b5c01a864f05120a3c305802b031239fa01ac015094e39fa010c01b002a003436c87190dae1c7c3548021094e193c144828f0c16006c0068e191d0a37047408e7b1cae000417784e503ba03a4063402b802a00347418e191cae00041c88d908043008400d800d0e321c7c35486b70d7a3af47328dd50a76174475c8eb11d4a0bbc272806303ba1a6c074813b0b1e1f4423f80d88043113400d800d0e321c7c35480150d6e1b5c73f84a7051203ca00dc01b0101007600a86d926f1006e00e8029001a395c73d80e90036005436c86d70c9e0a24147860b0c3a000470c8e7305d60e4411184d5090e12046c880bd1cfe39c474187cb031238040e78dc0803b005438c837c8037005438c801b094e00747399433004236ac2eb401d802a006c25380291cf6120473887cb1fb1006e73d8e7f003a006c739401d802a387424f8e71091a00a200dc487003500566b380390056007400a800d0e321c7c354804f1cf6006c24780351c3a014201ace9b0a6600d2027c6b70d7a37441458763005238742478dc680730054325802b003a005400687190e3e1aa436b93b9007235446bd8575037615ba01cc0290e321b5c72e85750ade175c0c38dd10912372a015c015001a1c6438f86a90c9600a401593b900ad00d674a8e97091235b2015c71f001a00543258639027a1d8c6c087190d523874263401d8a8600aa00dc64b005100560068d671aee0074014801b002a013c73d800105d600e43af80351d02135c033403580721d7c00a801b1ace39ec00082eb00c200d201cc01d1ace00340278d770e421c6438f86db00f200e4035406780c21c8438c871f058a033c6f381dd0606370405681e70072146403a80b4809f00a4040856b26fd00d670080ed1d0100ae9bf8080803b359c73d8489091e007473889ab1ce5007600a800d0525006e0068e56802b39ec141800d1ace005436c86d70c9e11fc72b8e1900361a3474240159ace188c00a401b80761b6c34d8b6705de1b6475d82451991005631e80510051003e2b58080801b019c00a800f001a1c7c3e88f7726ee131a00ace73001e00a42448e7a801f1c8438f800f002a0a340da4015801e026404a801b00560c4436c86d70db6098c7218d911c32192c31e80cb0572240447e80c911fd003e007801501021c6425e4015802a1adc35f8287003a39b41cf81f6803b0c049484015801e084435b83ff02c211fc00686bf0d7a39b400e8d67050e0a341cf80011c32088c01d807b0ebe45fc8ee8dc11b42164400a8e80803b061424f84a7031637047398e7f0a3e02d2007c00d0d721b6c0278035001e007201ac0f5006a0852027c067050e1b6c09a87210e321b5c38f804f145627bc04280ad06221b6435d86b70e321b6c72989df230a4e8c19b8523232a19a41c282f30bb1021636b800d0ae6145473f404f8db604d400686d7010e15cc28a8e0d02de36c201ac6b70d7e07940f183a10039005636c86d70069003635b86bf002a013c006839e80cf0a446b3400d802a019c0a8800d0a321b6c042400d801a0ffc00a80670a6602349cf4067809e005435b86bf0745013e00a827900cd005614380670c7a00a4148801d02c2005473d401d8db21c8438c86d70e3e1b6c00e400d80ce18e40064015851a182c6b380011c32038c2448d8b1ce61d7c30e917f1d163a12006c0670c7a00a41488287002a022c30585191cf6359c00080e30912124c0278e731cfe39b430e85331d0a370426c800c809f05f46dd4015809e019c045809d03d607a40f2828d0c7a0a4405186d70db600546e08e191ace38046f385bb02d200ec06f89af145627bc49b81b71ea1028e01486d9029e064c3b18e7b08e2359c247941f1ce1027619583ec809f022c027408d8c7a019a027c6d90dae013a045c08b02aa019c35f83c68117019c35f808b01ea09e488f821481170204043c7190bad019e36b86d900ce193c6ae8080810b04d405a40758942126c7398e7b054239c2035c1350159019e148871f1ace192c73d80290926123c2448e7f1ce239cc1d593770995017e2b1808080af359c028ce7b091239ca027c3711cd9012637483d121f900a6085802918f500ce005800e8053320c0198067009e00a402b800b15a619240468c7f18f202745a682a300a100ce019806700162d02019c08d18f203142ee83d1009e1b9c63f867302ce184475b805f117201941338ef30066106c082804901dd019e02b864900ce) (q (ReplayFast.packedGroup 6 0x2d9c33691db242626cc8e091d306220c4c18d81df077a135c48682970062146448380e68063002c31980d316a1007e0008ccd00322d8455182811805005e0728078801f01440404001802e000410e80c3114621fc02080450d5a21ac7228437001e00a4124826d0fca199c1598a87125a3034090829b035e04c460440178002087406188a30bbe010402286ad10d6003c0148241049209b402b87110af61fdc3f288ad11420dfc1a580810b7601a400c81a50062012c00f801701ae03dc0e08eb310124be4140884102063352025d22d024203f469c8aac806300c44cf401f86fe03dc0254001808a087435682410492030c451886b001e00a413680570e220d8445687f70fca0dfc02082b3180e48b4040923900d2057c651805d00b609e4000806504de007c3df8d1701fa035202ec6e3008a263466d80f10031016e66a8ac3013e319202bc21d0186228c020801d0cce166455388e1231e0a6c5528639155100c604f88ea801f017410e800f00ae02242fb804506c20104035816108fe0acc018808106e615ac02d81391f360c3c260929a80bb087406188a3008a003c08d87e5245a428a007c00f00ae11fc022821d0186228c04492d90062017421b8441098235f404082490b7615ac77b906311f6306a02ec057043a4b64020805b0101003e02b821d0bee01ac044805702c211fc02082b30062003c187405780ae192c10e80c311461f94022922d181a087406188a30082199c603829b1811015e02086670c9601141b0821d0186228c29189df053648e2022c00b043a030c4518b650082199c0228b6705362daa022c00b16ca087406188a300820cdc11b808080830104589800b0082087406188a308c62d92020c0810082011419f821d018608dc451404180ba2c5402e8057165a0104579405780ba087406188a90eae015c34e866d1631015e02e807f1632010603a821d0186228c3f292250492017491687f710d622841bf85f70dbe015c042807b0081021636f80c3114621fc45085df0cda484c97c923b0afa13fc255858f003901fe022821d00ba030c451887f10d60fc457b8af31c064ff49bd91da80f709e4000801f1a2e0b6407e80e080eb011410e800b00ba2b6c0498ad704f200045688b65043a030c4548757114621fc1bf83f123824ff405891da80bb087406188a310fe1fdc435846300ba01d40058b65014e3914336866f0cd6091c11f891116ee09e40008b4b1d16264414c87bf083216e406a84b106aa069c1d94075843a030c03a88a280bb087406188a308c60174022800b043a030c45487570d3e1a7407488a308c621fc43583f116ca029c4d68fa080af178460b92f8808b020400583bb043a030c45188a1214a011403d824500fe1c4402b808515da2c641408018810b29745338a5b14c62994336801080ff1fdc00e8aef0b320d2c52e8a67074a0bf2022c00b043a030c451886b008a39145b2404580f6002c1dd821d0186228c43f85f916ca0a743888057008901ee005821d0186228c3f2886b1c0617f4358836516c901e617780ba80ef002c5b5407588c60172038c57f003901ae2b2806b01020844104856302a20d6c9d2406b8102084410e801b03de2f4c5cd8adf13d901a63338050806b030c01a40679d0601fc0b684ce80c7394c01394011c2a4e8a030c64500690036006811480bf00340344057801a357a028c00d1c91013e4eb8a86809309148914047808e0c72020cb2316562c740498b2c806b01bc01a8543015500d6014800b006a0084319804f0082333c5dc8cdb1efa301a020c029001600d40108633009e040445090a5114621fc09591ad0d1a01bc6e28081062201040248cd516324fdc60640498092414c03b90a2809f04044548865025646b43468b6719ae33445548cdf1776282c2f185470e5e28a430a8ca504ca113402f88dc8093020439d80210c66002c3808fc1077a2b3407d81350a1a00946e49400808b2d9c5b58ad516860a6495040358c82008610e8005834200a40028021043a393c01a88a30fca394c12d4035a21e4eaa010c75b010100561e180152095007600e802122c900b61e487e50c55008604080210ada1ccc2e8402b801a27546af402180423b9200ec091003a00ac06188e1153e0a04851401d803a459c01a864111c2414c72d83c9285e18cc657402180920084014802d0c8a2ac2016c049008a00844708029195a25cc3208631196600b4657404980160a7454f8045043a238406188ad0056027c5ff4045996a008432680288043002c14e802122ca2a7c9f0855725ba2ffa010c0811c4200840228aaf0a9a0074040847f02c218ec0d4811d156501160b0800b026a02bc09180210102011464d854d1ed901163998df68043008401581f5153d00ae00e9166804300740b0800b0102158409a80af005611fc7a9897b00423b2c3e58dab1bae0aba010c47f00e237749df8382803b0204010804f0e4632c40488049003a01148b280c3114242944548757114621fc3f288e10dbe0fc48cb91db0cda26cc8e080e903be135c72a8a750956196432a88f90d6244fc1b2404f99621cec022916511c200843369328804300840248045020e4592024c049007232b2024c049196602041db8049009e01148b288e10dbe007406188a3067228444bb82370a862ad460c92dd1479013e040801d008a) (ReplayFast.packedGroup 6 0x193431d8011000a2eec5db80a116f900160018001000e0024005800f0c861924326856d0c76004439980190fce000c00080050c92190c00c80070012002c326863b002207140df9097181100160018001000e0024005800f0c861924326856d0c76004400c8733002a00b487f8005038a015200ac3c9001a108433980531d6e22e445d910300ca1f9443790ff02421c3409285dd01810046001801916722d9c5b18b61001a10842ee926c801f000432680010c92000c00580070dd200640048015003a2ce44f783c9027e07d4007801f1c6a26d42d785b1101e202c3cc87f1214a05ec1c7838b20ae00441a982f901790076004800b002a007400180010032190c011401d80060024003801903ea048c0018001001604d428c8f53130625ec7a48f6f0a4e3d9c31d847a802b000c00c801d16cd002600080030016001c00c808125d600245b589ef0dd207d4001800100162dac00c863b0c9202945b38673069e2d0a004c0030002002c04092eb026a001c28c8019003618ec324864d002a04b46688cc90a463d9c02480090fa21ddc58a40158002020400a80239446013404d4015800607d40918f53100625ec34a847b1ed600941488014800f000c0008081004232a400c8023175e001c652800b16b618ec5fe80a11941001e0018001010232a42cc8007003200ac2b68a1d22f602a2011c003000232a400c800b25d62d6c50e812328462ff2010ce2100010076514917b1775006e321800080070204000801d0005005676580151ecd005e31d80008027192400040038c8602ac2b0864d0c76002c001813500363d947b5801700263d9c0418eca8037002c09a80030c761934055856124823d9c7b580151d960a441ba87cb0826019a001c00b0006084401886490016000c10880310036009c4ef802107a2013a010c00b00060844018863b2802008429189df070a1b9c39688b9117621ac4378e1f0c86394c2ee8f09002e1c32001c00b000218ec0558561003a50044ef801b004e013c01183d113de000c9ed816711761fc4a188b5a8047000400e801b0e763624005863b0c86018a00dc00b003a233c05585610c761924019838500350086005811b0c9a0104018401f80fa37fa00ec56d0155006e3468e86802f12040144015891200a2009c48f005100460398028801f1534014400d88aa00a2003c71100390016a0780168007002c0094001800a000c00b801b001e00443368081006a1c440068069000e000400c83c3002a027c44288c124761cb425586e9064a0082007c081006a1c440068069000e006c00c80050c72005c04b8038801b001c0058081006a000c000803f007a003c008865f001a0eec129833f0c7240e456680050062010a007c005007e000c00080070036177c336800f008e005a003c00b003d000e32080110c66020401a86630bee1a6401c804502c2191401180050d1a178c01b8003082200bc30a887510de21fc44991a31c721a7c14a84ab0622132c26386071fda00ec78992071e62001a01dc03b26d20ad411293b28007178c192815f0956000c8a38e38806f00e42f18029006a020422680371b060c942868e230ac614e42559023090e12242e986791e31011634c800b026a00c401180588087091470990d080030004665403f80022c5a01cc00119a500de00082e2806b00048b2403180024dca011c001150100860008ca6803f00045b4401b8002338200bc001181500560008aaa8023000466e400f8002265a002ccd90003008400280010cca191412b800f007e2e5a007c019000219040078633000a00c4005812b002a277c0918011150d005600086410c6604ac346800b000a04d47b8400f8042000400387130c6619940028031001e3b945168a25144e006404b8a0080030054000800b00362ed400f80c2802b020401083b700024584333805e800b00840028039006e0084002803511522194003864100c218cc01487010e7a005466a8cdf19b6008c470815f1951005600286410c66005409583e8802b00641e18037000a00d4454886500c218cc01490a3038230145fe8547180d001601b8001199a26040028043188a005434c8aff0dbe008415983e91dba34643aa84e503a6005a021c043004100de01080430002191432581a1002b00046648c45199a2bfc06188a1214a000466686df006226cc00a8c028043008432080371632337c60680450186228c43f863319aa4fdc66d404580c2008201bc0210c66008403080210c8204ac94383e9077a1a340228019006e012c1ce8be90c1e3ee42c880708097000411982870506408420493d7205e18247f1822527a61e4c79f40378c8a00a44fe86010c060a2401b8e2c808b008432080210c6604ac0088c0907d20f341e59287243222a43ab8865114621fc1f8806f06fe1b7c8e98dc50d3a23dc5888b1300da178c3978c670cad008600080210342030c010800b003d00860008ccd161e00c46018021018641244518cc70fee4dbc0df8aa2804300040408c03004200c40008ccd0016394c82440219db20082020c0890ad6066a018c00b000200c45b0403fa4ba1fe2018c00b006219045b3864504ae00d44548757000e1c74319866516ca00fc18882dd052a083c5b1403180162d9403080c311424294454875710ca228c43f837f00ee1b7c14e8ad5010215ec38885bb0c82))) (q (ReplayFast.packedGroup 2 0x204c44990f12872210c068400f8102003c2e8400980122a92000c569000100462b68000801f1ccc000400380060062006c0091551002e55180098102001e0008009000e0014326800100162dac5df85190c86333431d8cd5001a385458c80030cce10441f38340800b000c00080070032002400586430c92) (q (ReplayFast.packedGroup 1 0x204001801b002e00840078011000216ec003800500160024006832311d6276c54e85dd0029001e040800715590056386942110f621bc2d885ab0b5e) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38781 : (runProg 6 (evenMask 217) (s38781,get4 s38781 0) p38781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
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
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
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
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h84 h92 h93 h102 h104 h106 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s38781 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3608,(R (R Z7593 u28 28) u92 92),(R u1 Z3 1)⟩,⟨Z779,(R (R (R Z4816 u42 42) u93 93) u106 106),Z779,Z779⟩,⟨Z1641,(R (R (R Z5544 u42 42) u93 93) u106 106),Z1641,Z1641⟩,⟨(R u116 Z2587 116),(R (R Z6310 u28 28) u92 92),(R u116 Z2587 116),(R u116 Z2587 116)⟩⟩,⟨⟨(R u84 Z181 84),Z3805,Z7786,(R u84 Z181 84)⟩,⟨(R u84 Z999 84),(R Z4964 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1819,(R (R Z5670 u42 42) u106 106),Z1819,Z1819⟩,⟨Z2838,(R (R (R Z6558 u28 28) u92 92) u111 111),Z2838,Z2838⟩⟩,⟨⟨(R u1 Z398 1),Z4244,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),(R (R Z5248 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),(R Z5815 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z6851 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z574,(R (R Z4565 u42 42) u106 106),Z574,Z574⟩,⟨Z1352,(R Z5423 u93 93),Z1352,Z1352⟩,⟨(R u46 Z2300 46),Z6028,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3390,(R (R Z7192 u28 28) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3644,(R (R Z7651 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z811,(R (R Z4861 u42 42) u106 106),Z811,Z811⟩,⟨(R u1 Z1675 1),(R (R Z5571 u93 93) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2647 116),Z6376,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z269 u38 38),Z3858,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1046,(R (R (R Z5014 u42 42) u78 78) u106 106),Z1046,Z1046⟩,⟨(R u116 Z1858 116),(R (R Z5756 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6632,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z446,Z4358,Z446,Z446⟩,⟨(R Z1204 u20 20),(R Z5302 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2200,(R (R Z5834 u117 117) u127 127),Z2200,Z2200⟩,⟨(R u126 Z3206 126),(R (R Z6907 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z605,(R (R (R Z4586 u42 42) u106 106) u127 127),Z605,Z605⟩,⟨(R Z1390 u92 92),Z5441,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2403,Z6120,Z2403,Z2403⟩,⟨Z3445,(R (R Z7297 u28 28) u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3697,(R (R Z7737 u28 28) u92 92),(R u1 Z41 1)⟩,⟨Z873,(R Z4885 u117 117),Z873,Z873⟩,⟨(R u102 Z1739 102),(R (R Z5609 u42 42) u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6452,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3886,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5046 u78 78) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),(R (R Z5772 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2954 121),(R Z6708 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z514,(R (R Z4429 u42 42) u106 106),Z514,Z514⟩,⟨(R u84 Z1227 84),(R Z5328 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2241 u111 111),(R Z5868 u127 127),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3318,Z7003,Z3318,Z3318⟩⟩,⟨⟨(R u46 Z661 46),Z4661,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1555,Z5473,Z1555,Z1555⟩,⟨(R u46 Z2458 46),(R (R Z6194 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3501,Z7417,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R (R Z7758 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨Z910,(R Z4928 u78 78),Z910,Z910⟩,⟨Z1788,Z5640,Z1788,Z1788⟩,⟨(R u126 Z2813 126),(R Z6514 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4059 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1126,Z5210,Z1126,Z1126⟩,⟨(R u7 Z1995 7),(R (R (R Z5788 u42 42) u106 106) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z6798,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z546,(R Z4500 u117 117),Z546,Z546⟩,⟨Z1288,(R (R Z5376 u42 42) u106 106),Z1288,Z1288⟩,⟨Z2274,Z5984,Z2274,Z2274⟩,⟨Z3352,(R (R Z7118 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4750 u78 78) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1584,(R (R (R Z5511 u42 42) u93 93) u106 106),Z1584,Z1584⟩,⟨(R u57 Z2515 57),Z6244,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3550,(R (R Z7527 u28 28) u92 92),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3613,Z7612,(R u1 Z7 1)⟩,⟨Z791,(R (R Z4825 u93 93) u127 127),Z791,Z791⟩,⟨(R Z1653 u92 92),(R (R (R Z5548 u42 42) u93 93) u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2611,Z6328,Z2611,Z2611⟩⟩,⟨⟨(R u84 Z187 84),Z3823,Z7799,(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z4975 u78 78) u93 93) u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1825,Z5685,Z1825,Z1825⟩,⟨Z2848,Z6572,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4274 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),(R (R Z5268 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),(R Z5819 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6857,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z581,(R (R Z4570 u42 42) u106 106),Z581,Z581⟩,⟨Z1361,(R (R Z5427 u93 93) u117 117),Z1361,Z1361⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3417,Z7242,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R (R Z7691 u28 28) u92 92),(R u65 Z28 65)⟩,⟨(R u1 Z830 1),(R (R Z4865 u42 42) u106 106),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1694 65),(R Z5578 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6400,Z2658,Z2658⟩⟩,⟨⟨(R u102 Z292 102),Z3862,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1070 u93 93),(R (R (R Z5018 u42 42) u78 78) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1866 u104 104),(R (R (R Z5760 u42 42) u106 106) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2928 u104 104),Z6652,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4373 u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1208 u20 20),(R Z5306 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2212,Z5841,Z2212,Z2212⟩,⟨Z3231,Z6923,Z3231,Z3231⟩⟩,⟨⟨Z620,Z4594,Z620,Z620⟩,⟨Z1461,(R Z5450 u117 117),Z1461,Z1461⟩,⟨Z2412,(R (R Z6132 u28 28) u92 92),Z2412,Z2412⟩,⟨Z3469,Z7326,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R (R Z7742 u28 28) u92 92),(R u1 Z45 1)⟩,⟨Z884,Z4891,Z884,Z884⟩,⟨(R u102 Z1757 102),(R (R (R Z5613 u42 42) u106 106) u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6464,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3990,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R (R (R Z5053 u78 78) u117 117) u127 127),Z1105,Z1105⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R Z5776 u42 42) u106 106),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z2958 121),Z6725,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z522,Z4434,Z522,Z522⟩,⟨(R u57 Z1239 57),(R Z5337 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2249,(R Z5872 u127 127),Z2249,Z2249⟩,⟨Z3322,(R (R Z7043 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u46 Z670 46),(R Z4709 u117 117),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1560,Z5481,Z1560,Z1560⟩,⟨(R u46 Z2467 46),Z6204,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3517,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R (R (R Z7763 u28 28) u92 92) u111 111),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R Z4937 u78 78),Z935,Z935⟩,⟨Z1793,(R Z5646 u127 127),Z1793,Z1793⟩,⟨Z2825,(R Z6524 u111 111),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z344 7),(R Z4073 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R Z5222 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2019 71),Z5793,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6825,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z551,(R Z4511 u127 127),Z551,Z551⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5380 u42 42) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2285,(R (R Z5992 u28 28) u92 92),Z2285,Z2285⟩,⟨Z3359,(R (R Z7131 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),Z4782,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5516 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2524 57),(R (R Z6256 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3568,Z7540,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3617,(R Z7623 u104 104),(R u1 Z15 1)⟩,⟨Z803,(R Z4834 u117 117),Z803,Z803⟩,⟨(R Z1657 u92 92),(R Z5552 u93 93),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2631,Z6348,Z2631,Z2631⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3827,(R Z7823 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z4987 u78 78) u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1833,(R Z5701 u127 127),Z1833,Z1833⟩,⟨(R Z2874 u117 117),(R Z6592 u111 111),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4309 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5272 u42 42) u106 106),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z5824 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6865,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z590,(R (R Z4578 u42 42) u106 106),Z590,Z590⟩,⟨(R Z1365 u28 28),Z5431,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6062 u28 28) u92 92),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3427,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,Z7699,(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4869,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2695 116),(R (R Z6412 u28 28) u92 92),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5030 u78 78),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1893 u38 38),(R (R (R Z5764 u42 42) u106 106) u117 117),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),(R Z6674 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4389 u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1217,(R Z5311 u127 127),Z1217,Z1217⟩,⟨Z2223,(R Z5847 u117 117),Z2223,Z2223⟩,⟨(R u126 Z3301 126),Z6953,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4618 u127 127),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5465 u42 42) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2420,Z6154,Z2420,Z2420⟩,⟨Z3488,(R (R Z7356 u28 28) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3727,(R (R Z7748 u28 28) u92 92),(R u65 Z65 65)⟩,⟨(R u84 Z892 84),(R Z4899 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1770,Z5620,Z1770,Z1770⟩,⟨Z2735,Z6480,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),Z4014,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,(R Z5194 u93 93),Z1114,Z1114⟩,⟨Z1977,(R (R Z5780 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6758,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z529,(R (R Z4473 u42 42) u106 106),Z529,Z529⟩,⟨(R u57 Z1248 57),Z5347,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z5962,Z2259,Z2259⟩,⟨Z3327,Z7062,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z713 7),(R Z4732 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1566,(R Z5493 u127 127),Z1566,Z1566⟩,⟨(R (R (R Z2501 u104 104) u110 110) u111 111),(R Z6214 u104 104),(R (R (R Z2501 u104 104) u110 110) u111 111),(R (R (R Z2501 u104 104) u110 110) u111 111)⟩,⟨Z3524,Z7468,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3783,Z7775,Z141⟩,⟨(R Z942 u20 20),(R Z4950 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1805,(R Z5652 u127 127),Z1805,Z1805⟩,⟨Z2829,(R (R Z6538 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4084 u42 42) u78 78) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),(R Z5228 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,Z5799,Z2038,Z2038⟩,⟨(R u57 Z3034 57),(R (R Z6841 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z559,(R (R Z4556 u42 42) u106 106),Z559,Z559⟩,⟨Z1322,Z5401,Z1322,Z1322⟩,⟨(R Z2290 u106 106),Z6004,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3376,(R (R Z7136 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z764,(R Z4799 u93 93),Z764,Z764⟩,⟨Z1606,(R (R Z5520 u93 93) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6272,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,Z7572,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R (R Z7645 u28 28) u92 92),(R u65 Z19 65)⟩,⟨(R Z807 u78 78),Z4840,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u1 Z1666 1),(R (R Z5562 u93 93) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u52 52),(R (R Z6362 u28 28) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3833,(R Z7837 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R (R Z4998 u78 78) u117 117),Z1032,Z1032⟩,⟨Z1848,(R Z5706 u127 127),Z1848,Z1848⟩,⟨Z2878,(R Z6612 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z436,Z4323,Z436,Z436⟩,⟨Z1197,(R (R (R Z5276 u42 42) u106 106) u127 127),Z1197,Z1197⟩,⟨Z2189,Z5829,Z2189,Z2189⟩,⟨(R u126 Z3200 126),Z6880,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4582 u42 42) u106 106),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1384,Z5436,Z1384,Z1384⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6080,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3434,Z7258,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3691,(R Z7727 u111 111),(R u1 Z37 1)⟩,⟨Z859,(R Z4875 u127 127),Z859,Z859⟩,⟨Z1715,Z5593,Z1715,Z1715⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6432 u104 104),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3882,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,(R (R Z5038 u78 78) u117 117),Z1082,Z1082⟩,⟨(R u102 Z1899 102),(R (R Z5768 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2950 121),(R Z6690 u111 111),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4408 u93 93) u117 117),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1223,(R (R Z5317 u42 42) u106 106),Z1223,Z1223⟩,⟨(R Z2237 u111 111),(R (R Z5859 u117 117) u127 127),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 Z3305 126),(R (R Z6995 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z654,(R Z4636 u117 117),Z654,Z654⟩,⟨(R u126 Z1544 126),(R (R (R Z5469 u42 42) u106 106) u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2427,Z6180,Z2427,Z2427⟩,⟨Z3495,(R (R Z7361 u28 28) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3743,(R (R Z7753 u28 28) u92 92),(R u65 Z69 65)⟩,⟨(R u84 Z904 84),(R Z4922 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1777,(R Z5631 u127 127),Z1777,Z1777⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6496 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4038,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5205,Z1121,Z1121⟩,⟨(R u7 Z1987 7),(R (R (R Z5784 u42 42) u106 106) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6783 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z541,Z4490,Z541,Z541⟩,⟨(R u121 Z1270 121),(R Z5362 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2264 u42 42),Z5974,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3337,(R (R Z7085 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z720 7),(R Z4738 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1574,(R (R Z5505 u117 117) u127 127),Z1574,Z1574⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6224 u111 111),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3534,Z7495,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3789,(R Z7779 u111 111),(R Z164 u20 20)⟩,⟨(R u84 Z952 84),(R Z4954 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1815,(R (R Z5666 u42 42) u106 106),Z1815,Z1815⟩,⟨Z2833,(R (R Z6548 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨Z387,Z4221,Z387,Z387⟩,⟨(R u7 Z1148 7),Z5235,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2053 u38 38),Z5809,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z3058 121),(R (R (R Z6845 u28 28) u92 92) u111 111),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4561 u42 42) u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1338 u92 92),(R Z5416 u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2294 u106 106),(R Z6012 u104 104),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3384,(R Z7158 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z774,Z4807,Z774,Z774⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5530 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6296,Z2570,Z2570⟩,⟨Z3593,(R (R Z7589 u28 28) u92 92),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R (R (R Z7594 u28 28) u92 92) u111 111),(R u1 Z4 1)⟩,⟨Z780,(R Z4817 u93 93),Z780,Z780⟩,⟨Z1642,(R (R (R Z5545 u42 42) u93 93) u106 106),Z1642,Z1642⟩,⟨(R u116 Z2589 116),(R (R Z6312 u28 28) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u84 Z183 84),Z3806,(R Z7787 u104 104),(R u84 Z183 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4965 u78 78) u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1820,(R (R (R Z5671 u42 42) u106 106) u127 127),Z1820,Z1820⟩,⟨Z2839,(R (R (R Z6560 u28 28) u92 92) u111 111),Z2839,Z2839⟩⟩,⟨⟨(R u1 Z404 1),Z4248,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1165 71),Z5253,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R Z5816 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6852,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z576,(R (R Z4566 u42 42) u106 106),Z576,Z576⟩,⟨Z1355,(R Z5424 u93 93),Z1355,Z1355⟩,⟨(R u46 Z2302 46),Z6036,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3412,Z7209,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3645,Z7659,(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z4862 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1677 1),(R (R Z5573 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2649 116),Z6380,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3859,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1047,(R (R (R Z5015 u42 42) u78 78) u106 106),Z1047,Z1047⟩,⟨Z1859,(R (R (R Z5757 u42 42) u106 106) u117 117),Z1859,Z1859⟩,⟨(R u116 Z2911 116),(R Z6636 u104 104),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z452,Z4362,Z452,Z452⟩,⟨(R Z1205 u20 20),(R Z5303 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2204,Z5835,Z2204,Z2204⟩,⟨(R u126 Z3208 126),Z6911,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z609,(R (R (R Z4587 u42 42) u106 106) u127 127),Z609,Z609⟩,⟨(R Z1391 u92 92),(R (R Z5444 u42 42) u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2404,Z6124,Z2404,Z2404⟩,⟨Z3446,Z7298,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3699,(R (R (R Z7738 u28 28) u92 92) u111 111),(R u1 Z42 1)⟩,⟨Z881,Z4886,Z881,Z881⟩,⟨(R u102 Z1744 102),(R (R Z5610 u42 42) u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z6454 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3915,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5047 u78 78) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1960 102),(R (R (R Z5773 u42 42) u106 106) u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2955 121),Z6717,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z515,(R (R Z4430 u42 42) u106 106),Z515,Z515⟩,⟨Z1228,(R (R (R Z5330 u42 42) u93 93) u106 106),Z1228,Z1228⟩,⟨Z2242,(R Z5869 u117 117),Z2242,Z2242⟩,⟨Z3319,Z7008,Z3319,Z3319⟩⟩,⟨⟨Z663,Z4665,Z663,Z663⟩,⟨Z1557,Z5476,Z1557,Z1557⟩,⟨Z2459,(R (R Z6196 u28 28) u92 92),Z2459,Z2459⟩,⟨Z3503,(R (R Z7444 u28 28) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R (R (R Z7759 u28 28) u92 92) u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨Z915,(R (R Z4933 u78 78) u117 117),Z915,Z915⟩,⟨Z1789,(R Z5642 u127 127),Z1789,Z1789⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6516 u104 104),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4061 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1127,(R (R Z5212 u42 42) u106 106),Z1127,Z1127⟩,⟨(R u7 Z1996 7),Z5789,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R (R Z6808 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z547,Z4502,Z547,Z547⟩,⟨Z1296,(R (R Z5377 u42 42) u106 106),Z1296,Z1296⟩,⟨Z2275,Z5986,Z2275,Z2275⟩,⟨Z3353,(R (R Z7128 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4774 u42 42) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1585,(R Z5513 u93 93),Z1585,Z1585⟩,⟨(R u57 Z2518 57),Z6248,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R (R Z7530 u28 28) u92 92),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,Z7614,(R u1 Z10 1)⟩,⟨Z794,Z4826,Z794,Z794⟩,⟨(R Z1654 u92 92),(R (R (R Z5549 u42 42) u93 93) u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2613,(R Z6332 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z189,Z3824,(R Z7808 u104 104),Z189⟩,⟨(R u84 Z1008 84),(R (R Z4977 u78 78) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1827,(R Z5686 u127 127),Z1827,Z1827⟩,⟨Z2850,Z6576,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4275 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),(R (R Z5269 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2105 u42 42),Z5820,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u116 Z3105 116),Z6859,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z583,(R (R Z4571 u42 42) u106 106),Z583,Z583⟩,⟨(R Z1362 u28 28),(R Z5428 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2313,Z6052,Z2313,Z2313⟩,⟨Z3422,(R (R Z7248 u28 28) u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R (R (R Z7692 u28 28) u92 92) u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R (R Z4866 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z6404,Z2659,Z2659⟩⟩,⟨⟨(R Z294 u78 78),Z3863,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1072 u117 117),(R (R (R Z5019 u42 42) u78 78) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1871,(R (R Z5761 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z6656 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4375 u93 93),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u84 Z1209 84),(R Z5307 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2213,(R Z5842 u127 127),Z2213,Z2213⟩,⟨(R (R Z3232 u61 61) u64 64),Z6926,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z621,Z4595,Z621,Z621⟩,⟨Z1464,Z5452,Z1464,Z1464⟩,⟨Z2413,Z6136,Z2413,Z2413⟩,⟨Z3470,Z7337,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R (R (R Z7743 u28 28) u92 92) u104 104),(R u65 Z62 65)⟩,⟨(R Z885 u20 20),(R Z4893 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1762 u106 106),(R (R Z5614 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6468,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4010 u42 42) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,(R (R Z5055 u78 78) u127 127),Z1107,Z1107⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z5777 u42 42) u106 106),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u121 Z2959 121),(R (R Z6738 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z523,(R Z4453 u117 117),Z523,Z523⟩,⟨(R u57 Z1242 57),(R (R Z5339 u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,Z5954,Z2250,Z2250⟩,⟨Z3323,Z7046,Z3323,Z3323⟩⟩,⟨⟨Z705,(R Z4712 u117 117),Z705,Z705⟩,⟨Z1562,Z5483,Z1562,Z1562⟩,⟨(R u46 Z2469 46),Z6206,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3519,(R (R Z7449 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R (R Z7765 u28 28) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z4938 u78 78) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1796,(R Z5647 u117 117),Z1796,Z1796⟩,⟨Z2826,Z6532,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4081 u42 42) u78 78) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5223 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z5794,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),(R (R Z6829 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z553,(R (R Z4553 u42 42) u106 106),Z553,Z553⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5381 u42 42) u106 106) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2286,Z5996,Z2286,Z2286⟩,⟨Z3372,(R (R (R Z7132 u28 28) u92 92) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z4784,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5517 u93 93) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),Z6260,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,Z7546,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7627 u111 111),(R u1 Z16 1)⟩,⟨Z804,Z4835,Z804,Z804⟩,⟨(R Z1658 u92 92),(R (R Z5558 u93 93) u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2632,Z6352,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3828,(R Z7833 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4989 u78 78),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1836,(R Z5702 u117 117),Z1836,Z1836⟩,⟨(R (R Z2875 u117 117) u127 127),Z6600,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z4319,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,(R (R (R Z5273 u42 42) u106 106) u117 117),Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z5826,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3195 126),Z6868,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4579 u42 42) u106 106),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1366 u28 28),(R (R Z5433 u42 42) u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6064 u28 28) u92 92),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3428,(R (R Z7253 u28 28) u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,Z7704,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),Z4870,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R (R Z5585 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6416,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z3875,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R Z5031 u78 78),Z1076,Z1076⟩,⟨(R Z1895 u38 38),(R (R Z5765 u42 42) u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2947 57),(R Z6676 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4390 u93 93),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u84 Z1219 84),(R Z5312 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2224,(R Z5851 u127 127),Z2224,Z2224⟩,⟨(R u126 Z3302 126),(R (R Z6961 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4624,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5466 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,Z6168,Z2423,Z2423⟩,⟨Z3489,(R (R (R Z7357 u28 28) u92 92) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R (R (R Z7749 u28 28) u92 92) u104 104),(R u65 Z66 65)⟩,⟨Z899,(R (R Z4900 u117 117) u127 127),Z899,Z899⟩,⟨Z1771,(R Z5621 u117 117),Z1771,Z1771⟩,⟨Z2738,(R Z6484 u111 111),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z333 71),Z4028,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1116,Z5196,Z1116,Z1116⟩,⟨(R u7 Z1981 7),(R (R Z5781 u42 42) u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6760,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z535,(R (R Z4474 u42 42) u106 106),Z535,Z535⟩,⟨(R u57 Z1250 57),(R (R Z5353 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2260,Z5964,Z2260,Z2260⟩,⟨Z3328,(R (R Z7072 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z714 7),(R Z4734 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1568,(R Z5498 u127 127),Z1568,Z1568⟩,⟨(R (R (R Z2502 u104 104) u110 110) u111 111),(R Z6216 u104 104),(R (R (R Z2502 u104 104) u110 110) u111 111),(R (R (R Z2502 u104 104) u110 110) u111 111)⟩,⟨Z3528,(R Z7474 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z159,Z3784,Z7776,Z159⟩,⟨Z943,(R (R Z4951 u78 78) u127 127),Z943,Z943⟩,⟨Z1808,(R (R Z5663 u42 42) u106 106),Z1808,Z1808⟩,⟨Z2830,(R (R Z6542 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z366 71),(R Z4114 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R (R Z5231 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2047,Z5800,Z2047,Z2047⟩,⟨(R u121 Z3046 121),(R (R Z6842 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z561,(R (R Z4557 u42 42) u106 106),Z561,Z561⟩,⟨Z1331,(R Z5402 u127 127),Z1331,Z1331⟩,⟨(R Z2291 u106 106),Z6006,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3378,Z7139,Z3378,Z3378⟩⟩,⟨⟨Z768,Z4800,Z768,Z768⟩,⟨Z1614,(R (R (R Z5522 u42 42) u93 93) u106 106),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6276 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,(R (R Z7578 u28 28) u92 92),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R Z7646 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R Z808 u78 78),Z4842,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1668 1),(R Z5563 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2642 116),(R (R Z6364 u28 28) u92 92),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R Z5000 u78 78),Z1038,Z1038⟩,⟨(R u116 Z1852 116),(R (R Z5753 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2888,Z6614,Z2888,Z2888⟩⟩,⟨⟨Z440,(R (R Z4330 u42 42) u106 106),Z440,Z440⟩,⟨Z1198,(R Z5288 u117 117),Z1198,Z1198⟩,⟨Z2194,(R Z5831 u127 127),Z2194,Z2194⟩,⟨(R u126 Z3201 126),(R (R Z6891 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4583 u42 42) u106 106),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1386,Z5437,Z1386,Z1386⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6084 u104 104),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3437,Z7259,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3692,(R (R Z7734 u28 28) u92 92),(R u1 Z38 1)⟩,⟨Z864,Z4876,Z864,Z864⟩,⟨Z1728,(R Z5594 u117 117),Z1728,Z1728⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6436,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3883,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R (R Z5041 u78 78) u127 127),Z1088,Z1088⟩,⟨(R u102 Z1902 102),(R (R Z5769 u42 42) u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2951 121),(R Z6692 u111 111),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4412 u93 93),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1224,Z5320,Z1224,Z1224⟩,⟨(R Z2238 u111 111),(R Z5863 u117 117),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u126 Z3306 126),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4646 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5470 u42 42) u106 106),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2454,Z6184,Z2454,Z2454⟩,⟨Z3496,Z7369,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R (R (R Z7754 u28 28) u92 92) u104 104),(R u65 Z70 65)⟩,⟨(R u84 Z905 84),(R (R Z4923 u78 78) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1779,(R Z5634 u117 117),Z1779,Z1779⟩,⟨(R (R Z2744 u54 54) u61 61),Z6500,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4042,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1123,(R Z5207 u127 127),Z1123,Z1123⟩,⟨(R u7 Z1990 7),(R (R (R (R Z5785 u42 42) u106 106) u117 117) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6787,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z543,Z4492,Z543,Z543⟩,⟨(R u121 Z1271 121),(R (R Z5373 u42 42) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2267,Z5976,Z2267,Z2267⟩,⟨Z3339,(R (R Z7097 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4741 u42 42) u78 78) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1577,(R Z5507 u127 127),Z1577,Z1577⟩,⟨Z2507,Z6232,Z2507,Z2507⟩,⟨Z3545,(R (R Z7524 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3792,(R Z7782 u104 104),(R Z165 u20 20)⟩,⟨Z958,(R (R (R Z4956 u42 42) u78 78) u106 106),Z958,Z958⟩,⟨Z1816,(R (R Z5667 u42 42) u106 106),Z1816,Z1816⟩,⟨Z2834,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2834,Z2834⟩⟩,⟨⟨(R u1 Z389 1),Z4224,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R (R Z5237 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2054 u38 38),(R Z5810 u127 127),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z3059 121),(R (R Z6847 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4562 u42 42) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1339,(R Z5419 u93 93),Z1339,Z1339⟩,⟨Z2295,Z6014,Z2295,Z2295⟩,⟨Z3385,(R Z7160 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z775,(R Z4809 u117 117),Z775,Z775⟩,⟨Z1634,(R (R Z5531 u93 93) u127 127),Z1634,Z1634⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6300,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3594,(R (R Z7590 u28 28) u92 92),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R (R Z7596 u28 28) u92 92),(R u1 Z5 1)⟩,⟨Z783,(R Z4818 u93 93),Z783,Z783⟩,⟨Z1646,(R (R (R Z5546 u42 42) u93 93) u106 106),Z1646,Z1646⟩,⟨(R u116 Z2598 116),Z6316,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u84 Z184 84),Z3809,(R (R Z7788 u104 104) u111 111),(R u84 Z184 84)⟩,⟨(R u84 Z1002 84),(R (R Z4966 u78 78) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1822,Z5673,Z1822,Z1822⟩,⟨Z2840,(R (R Z6566 u28 28) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z405 1),Z4265,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1167 71),(R Z5254 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z5817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6853 u111 111),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z577,(R (R Z4567 u42 42) u106 106),Z577,Z577⟩,⟨Z1358,(R Z5425 u93 93),Z1358,Z1358⟩,⟨(R u46 Z2304 46),Z6040,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3413,(R (R Z7217 u28 28) u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3647,(R Z7682 u111 111),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R (R Z4863 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,(R Z6384 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R Z271 u38 38),Z3860,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1049,(R (R (R Z5016 u42 42) u78 78) u106 106),Z1049,Z1049⟩,⟨(R u116 Z1860 116),(R (R Z5758 u42 42) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2917 116),Z6638,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z457,(R Z4367 u127 127),Z457,Z457⟩,⟨Z1206,Z5304,Z1206,Z1206⟩,⟨Z2206,(R Z5836 u127 127),Z2206,Z2206⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6920,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z615,(R (R (R Z4588 u42 42) u106 106) u127 127),Z615,Z615⟩,⟨(R Z1392 u92 92),Z5446,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2407,Z6128,Z2407,Z2407⟩,⟨Z3447,Z7301,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3703,(R (R Z7740 u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z882,Z4887,Z882,Z882⟩,⟨(R u102 Z1750 102),(R (R Z5611 u42 42) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6456 u28 28) u92 92),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3976 u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5048 u78 78),Z1103,Z1103⟩,⟨(R u102 Z1969 102),(R (R Z5774 u42 42) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2956 121),Z6719,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,(R (R Z4431 u42 42) u106 106),Z518,Z518⟩,⟨Z1232,(R Z5333 u93 93),Z1232,Z1232⟩,⟨Z2247,(R (R Z5870 u117 117) u127 127),Z2247,Z2247⟩,⟨Z3320,Z7010,Z3320,Z3320⟩⟩,⟨⟨(R u46 Z665 46),Z4666,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1558,Z5479,Z1558,Z1558⟩,⟨Z2461,Z6200,Z2461,Z2461⟩,⟨Z3505,(R (R Z7446 u28 28) u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R (R (R (R Z7760 u28 28) u92 92) u104 104) u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,(R Z4934 u78 78),Z917,Z917⟩,⟨Z1790,(R Z5643 u117 117),Z1790,Z1790⟩,⟨(R u126 Z2816 126),Z6518,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4065 u78 78) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1128,(R Z5218 u117 117),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z5790,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6812,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z548,(R Z4509 u127 127),Z548,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5378 u42 42) u106 106) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2277,Z5988,Z2277,Z2277⟩,⟨Z3355,(R (R Z7129 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z739 71),Z4775,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1600 u93 93),(R Z5514 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2521 57),Z6252,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,Z7533,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3615,Z7619,(R u1 Z12 1)⟩,⟨Z801,(R (R Z4828 u42 42) u106 106),Z801,Z801⟩,⟨(R Z1655 u92 92),(R (R (R (R Z5550 u42 42) u93 93) u106 106) u127 127),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2626,Z6334,Z2626,Z2626⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3825,(R Z7818 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1829,(R Z5698 u117 117),Z1829,Z1829⟩,⟨(R (R Z2872 u117 117) u127 127),Z6580,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4276 u42 42) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R (R Z5270 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z5821,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u116 Z3114 116),(R Z6860 u111 111),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z585,(R (R (R Z4573 u42 42) u106 106) u117 117),Z585,Z585⟩,⟨(R Z1363 u28 28),(R Z5429 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,Z6056,Z2339,Z2339⟩,⟨Z3424,(R (R Z7250 u28 28) u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R (R Z7693 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4867 u42 42) u106 106) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6408,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z303 7),Z3864,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R (R Z5020 u42 42) u78 78) u106 106) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1885,(R (R Z5762 u42 42) u106 106),Z1885,Z1885⟩,⟨(R u57 Z2941 57),(R Z6664 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z469,(R (R (R Z4381 u42 42) u93 93) u106 106),Z469,Z469⟩,⟨(R u84 Z1213 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2217,Z5844,Z2217,Z2217⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6936 u28 28) u92 92),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z625,Z4610,Z625,Z625⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5453 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2415,Z6146,Z2415,Z2415⟩,⟨Z3471,Z7347,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R (R Z7744 u28 28) u92 92),(R u65 Z63 65)⟩,⟨(R Z887 u20 20),(R Z4894 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,(R (R Z5615 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6472,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4011 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R Z5056 u78 78) u127 127),Z1108,Z1108⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R (R Z5778 u42 42) u106 106) u127 127),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2960 121),Z6742,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z525,Z4464,Z525,Z525⟩,⟨(R u57 Z1244 57),Z5340,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2251,Z5956,Z2251,Z2251⟩,⟨Z3325,(R (R Z7058 u28 28) u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),(R Z4716 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1563,(R Z5487 u127 127),Z1563,Z1563⟩,⟨Z2472,Z6208,Z2472,Z2472⟩,⟨Z3521,Z7455,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,Z7769,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),(R Z4939 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1797,(R (R Z5649 u117 117) u127 127),Z1797,Z1797⟩,⟨Z2827,(R (R Z6534 u28 28) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4082 u42 42) u78 78) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5225 u42 42) u93 93) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5795 u127 127),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z3032 57),(R (R Z6839 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z555,(R (R Z4554 u42 42) u106 106),Z555,Z555⟩,⟨Z1319,(R Z5389 u127 127),Z1319,Z1319⟩,⟨Z2287,Z5998,Z2287,Z2287⟩,⟨Z3373,(R (R Z7133 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R Z754 u111 111),(R Z4785 u93 93),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1604 u127 127),(R Z5518 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2541 121),Z6264,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7551,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,Z7637,(R u1 Z17 1)⟩,⟨(R Z805 u78 78),(R Z4837 u127 127),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1659,(R Z5559 u93 93),Z1659,Z1659⟩,⟨(R Z2634 u52 52),Z6356,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3829,(R (R Z7834 u104 104) u111 111),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R (R Z4990 u78 78) u127 127),Z1023,Z1023⟩,⟨Z1846,(R Z5703 u117 117),Z1846,Z1846⟩,⟨(R Z2876 u127 127),Z6602,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u65 Z430 65),Z4321,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1191,(R (R Z5274 u42 42) u106 106),Z1191,Z1191⟩,⟨(R u121 Z2128 121),(R Z5827 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3197 126),(R Z6874 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4580 u42 42) u106 106),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1378,Z5434,Z1378,Z1378⟩,⟨(R Z2347 u111 111),Z6068,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3430,(R (R (R Z7254 u28 28) u92 92) u111 111),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z35,Z3689,Z7714,Z35⟩,⟨(R u65 Z854 65),(R Z4872 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2697 116),Z6424,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3880,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1077,(R (R Z5032 u78 78) u117 117),Z1077,Z1077⟩,⟨Z1897,(R (R Z5766 u42 42) u106 106),Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6680 u104 104) u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4392 u93 93),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R u84 Z1220 84),Z5314,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2230,(R Z5852 u127 127),Z2230,Z2230⟩,⟨(R u126 Z3303 126),Z6965,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4630,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1539 126),(R (R Z5467 u42 42) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2425,Z6172,Z2425,Z2425⟩,⟨Z3491,(R (R Z7358 u28 28) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R (R Z7750 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z4901,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1773,Z5622,Z1773,Z1773⟩,⟨(R (R Z2740 u54 54) u61 61),Z6492,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4030,Z334,Z334⟩,⟨Z1118,(R (R Z5198 u42 42) u106 106),Z1118,Z1118⟩,⟨(R u7 Z1984 7),(R (R (R Z5782 u42 42) u106 106) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),(R (R Z6769 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z538,Z4477,Z538,Z538⟩,⟨(R u57 Z1254 57),Z5358,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2261,Z5968,Z2261,Z2261⟩,⟨Z3333,Z7073,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z716 7),(R Z4735 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1571,Z5500,Z1571,Z1571⟩,⟨(R (R Z2503 u110 110) u111 111),Z6218,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3530,(R Z7476 u111 111),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3786,(R Z7777 u104 104),(R Z162 u20 20)⟩,⟨(R u84 Z945 84),(R (R Z4952 u78 78) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1813,(R (R Z5664 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2831,(R (R Z6544 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z368 71),Z4208,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),(R Z5232 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2048,(R Z5801 u127 127),Z2048,Z2048⟩,⟨(R u121 Z3047 121),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z564,(R (R Z4558 u42 42) u106 106),Z564,Z564⟩,⟨(R Z1336 u92 92),Z5409,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2292 u106 106),Z6008,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3380,Z7144,Z3380,Z3380⟩⟩,⟨⟨Z770,(R (R Z4803 u42 42) u106 106),Z770,Z770⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5524 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z6284 u111 111),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,Z7582,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R (R Z7647 u28 28) u92 92) u104 104),(R u65 Z21 65)⟩,⟨Z809,(R (R Z4859 u42 42) u106 106),Z809,Z809⟩,⟨(R u1 Z1672 1),(R (R Z5565 u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2645 116),Z6368,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z247,Z3837,Z247,Z247⟩,⟨Z1041,(R (R (R Z5012 u42 42) u78 78) u106 106),Z1041,Z1041⟩,⟨Z1853,(R (R Z5754 u42 42) u106 106),Z1853,Z1853⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6620 u111 111),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z441,(R (R Z4331 u42 42) u106 106),Z441,Z441⟩,⟨Z1202,(R Z5299 u117 117),Z1202,Z1202⟩,⟨Z2196,(R Z5832 u117 117),Z2196,Z2196⟩,⟨(R u126 Z3203 126),Z6892,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z599,(R (R Z4584 u42 42) u106 106),Z599,Z599⟩,⟨(R Z1388 u92 92),Z5438,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6104,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3441,(R Z7278 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3694,(R (R Z7735 u28 28) u92 92),(R u1 Z39 1)⟩,⟨Z869,(R Z4879 u117 117),Z869,Z869⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5597 u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6440 u111 111),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3884,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5044 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1923 u117 117),(R (R (R Z5770 u42 42) u106 106) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),Z6698,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,(R Z4416 u93 93),Z493,Z493⟩,⟨(R u84 Z1225 84),Z5321,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2239,(R Z5864 u117 117),Z2239,Z2239⟩,⟨(R Z3315 u127 127),(R (R Z6997 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z657,(R Z4648 u127 127),Z657,Z657⟩,⟨Z1553,(R (R Z5471 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u46 Z2455 46),Z6188,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3498,Z7377,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R (R Z7755 u28 28) u92 92),(R u65 Z71 65)⟩,⟨Z908,(R Z4924 u78 78),Z908,Z908⟩,⟨Z1782,(R Z5637 u127 127),Z1782,Z1782⟩,⟨(R u126 Z2809 126),Z6508,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4046 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1124,(R Z5208 u93 93),Z1124,Z1124⟩,⟨(R u7 Z1992 7),(R (R Z5786 u42 42) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3018,Z6794,Z3018,Z3018⟩⟩,⟨⟨Z544,Z4494,Z544,Z544⟩,⟨(R u121 Z1276 121),(R (R Z5374 u42 42) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2268 u42 42),Z5978,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3341,Z7101,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4747 u78 78) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1578,(R Z5508 u127 127),Z1578,Z1578⟩,⟨(R u57 Z2509 57),Z6236,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,(R (R Z7525 u28 28) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3801,Z7783,(R Z166 u20 20)⟩,⟨Z969,(R Z4960 u78 78),Z969,Z969⟩,⟨Z1817,(R (R (R Z5668 u42 42) u106 106) u117 117),Z1817,Z1817⟩,⟨Z2836,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),Z4236,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5241,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2055,(R Z5811 u117 117),Z2055,Z2055⟩,⟨(R u121 Z3060 121),Z6848,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4563 u42 42) u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1340 u92 92),(R (R (R Z5421 u42 42) u93 93) u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u46 Z2297 46),Z6016,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3386,Z7162,Z3386,Z3386⟩⟩,⟨⟨Z776,(R Z4812 u127 127),Z776,Z776⟩,⟨Z1635,(R (R (R Z5542 u42 42) u93 93) u106 106),Z1635,Z1635⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6304,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3596,(R (R Z7591 u28 28) u92 92),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,Z7604,(R u1 Z6 1)⟩,⟨Z790,(R Z4824 u93 93),Z790,Z790⟩,⟨Z1652,(R (R (R (R Z5547 u42 42) u93 93) u106 106) u117 117),Z1652,Z1652⟩,⟨(R u116 Z2602 116),Z6324,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u84 Z186 84),Z3821,Z7793,(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R (R Z4969 u42 42) u78 78) u93 93) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1823,Z5675,Z1823,Z1823⟩,⟨Z2843,(R (R Z6568 u28 28) u92 92),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4273 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),(R Z5257 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z5818,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6855,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z579,(R (R Z4569 u42 42) u106 106),Z579,Z579⟩,⟨Z1359,(R Z5426 u93 93),Z1359,Z1359⟩,⟨Z2308,Z6044,Z2308,Z2308⟩,⟨Z3415,(R (R Z7238 u28 28) u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3649,(R (R Z7690 u28 28) u92 92),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4864 u42 42) u106 106) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2655,(R Z6392 u111 111),Z2655,Z2655⟩⟩,⟨⟨(R u102 Z289 102),Z3861,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1050,(R (R (R (R Z5017 u42 42) u78 78) u106 106) u117 117),Z1050,Z1050⟩,⟨(R u116 Z1864 116),(R (R Z5759 u42 42) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2922 116),(R Z6644 u111 111),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z461,(R Z4371 u93 93),Z461,Z461⟩,⟨(R Z1207 u20 20),Z5305,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2207,(R Z5837 u127 127),Z2207,Z2207⟩,⟨Z3229,(R (R Z6922 u28 28) u92 92),Z3229,Z3229⟩⟩,⟨⟨Z618,Z4590,Z618,Z618⟩,⟨Z1393,Z5449,Z1393,Z1393⟩,⟨Z2409,(R (R Z6130 u28 28) u92 92),Z2409,Z2409⟩,⟨Z3449,(R (R Z7322 u28 28) u92 92),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3706,(R (R Z7741 u28 28) u92 92),(R u1 Z44 1)⟩,⟨Z883,(R Z4888 u127 127),Z883,Z883⟩,⟨(R u102 Z1751 102),(R (R Z5612 u42 42) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2709 116),Z6460,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3986,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,(R (R Z5051 u78 78) u117 117),Z1104,Z1104⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R Z5775 u42 42) u106 106) u117 117),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u121 Z2957 121),(R (R Z6721 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,(R (R Z4432 u42 42) u106 106),Z519,Z519⟩,⟨Z1235,(R (R Z5336 u93 93) u117 117),Z1235,Z1235⟩,⟨Z2248,(R (R Z5871 u117 117) u127 127),Z2248,Z2248⟩,⟨Z3321,Z7016,Z3321,Z3321⟩⟩,⟨⟨(R u46 Z667 46),(R Z4693 u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1559,(R Z5480 u127 127),Z1559,Z1559⟩,⟨Z2463,Z6202,Z2463,Z2463⟩,⟨Z3506,(R (R Z7447 u28 28) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R (R (R Z7762 u28 28) u92 92) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z932,(R (R Z4936 u78 78) u127 127),Z932,Z932⟩,⟨Z1791,Z5644,Z1791,Z1791⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6520,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4069 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,(R Z5221 u127 127),Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z5792 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3029 57),Z6814,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z550,(R Z4510 u127 127),Z550,Z550⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5379 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2278,(R (R Z5990 u28 28) u92 92),Z2278,Z2278⟩,⟨Z3357,(R (R Z7130 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),(R Z4780 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5515 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2522 57),(R (R Z6254 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3566,Z7538,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R Z7620 u111 111),(R u1 Z13 1)⟩,⟨Z802,Z4829,Z802,Z802⟩,⟨Z1656,(R Z5551 u93 93),Z1656,Z1656⟩,⟨Z2629,(R Z6340 u111 111),Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3826,(R Z7820 u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z4981 u42 42) u78 78) u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1831,Z5699,Z1831,Z1831⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6584 u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),Z4306,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R (R Z5271 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5822 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3120 u92 92),Z6863,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z587,(R (R (R Z4575 u42 42) u106 106) u117 117),Z587,Z587⟩,⟨(R Z1364 u28 28),(R (R Z5430 u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u111 111),Z6060,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3425,(R (R Z7251 u28 28) u92 92),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R (R Z7696 u28 28) u92 92),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4868,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R (R Z5582 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2693 116),(R (R Z6410 u28 28) u92 92),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z304 7),Z3866,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5021 u78 78),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1888,(R (R Z5763 u42 42) u106 106),Z1888,Z1888⟩,⟨(R u57 Z2945 57),Z6672,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z480,(R (R (R Z4383 u42 42) u93 93) u106 106),Z480,Z480⟩,⟨(R u84 Z1215 84),Z5310,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2219,(R Z5846 u127 127),Z2219,Z2219⟩,⟨(R (R Z3234 u61 61) u64 64),Z6937,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4614,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5464 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2418,(R Z6152 u104 104),Z2418,Z2418⟩,⟨Z3472,(R (R Z7355 u28 28) u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R (R Z7747 u28 28) u92 92),(R u65 Z64 65)⟩,⟨(R Z888 u20 20),(R Z4898 u117 117),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1768,(R (R (R Z5616 u42 42) u106 106) u127 127),Z1768,Z1768⟩,⟨(R u116 Z2713 116),(R Z6476 u104 104),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4012 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,Z5193,Z1112,Z1112⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R Z5779 u42 42) u106 106) u117 117),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u121 Z2961 121),(R (R Z6754 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z526,(R Z4467 u127 127),Z526,Z526⟩,⟨(R u57 Z1245 57),(R (R Z5342 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2252,Z5960,Z2252,Z2252⟩,⟨Z3326,Z7059,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),Z4724,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1565,(R Z5490 u117 117),Z1565,Z1565⟩,⟨Z2499,Z6212,Z2499,Z2499⟩,⟨Z3522,Z7457,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R Z7771 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z941 u20 20),(R (R (R Z4942 u42 42) u78 78) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1799,(R Z5651 u127 127),Z1799,Z1799⟩,⟨Z2828,(R (R Z6536 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4083 u42 42) u78 78) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),(R Z5227 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,Z5796,Z2036,Z2036⟩,⟨(R u57 Z3033 57),(R (R Z6840 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z557,(R (R Z4555 u42 42) u106 106),Z557,Z557⟩,⟨Z1320,Z5391,Z1320,Z1320⟩,⟨(R Z2289 u106 106),Z6002,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3375,(R (R (R Z7134 u28 28) u92 92) u111 111),Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z4789 u42 42) u106 106),Z758,Z758⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),Z6268,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R (R Z7568 u28 28) u92 92),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R (R Z7643 u28 28) u92 92),(R u1 Z18 1)⟩,⟨(R Z806 u78 78),(R (R Z4839 u42 42) u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u1 Z1663 1),(R Z5561 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z6360,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3830,(R Z7836 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1027,(R (R (R Z4992 u42 42) u78 78) u106 106),Z1027,Z1027⟩,⟨(R u116 Z1847 116),(R (R Z5704 u117 117) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6610 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4322,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1196,(R (R Z5275 u42 42) u106 106),Z1196,Z1196⟩,⟨(R Z2131 u106 106),(R Z5828 u117 117),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z3199 126),(R Z6878 u111 111),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4581 u42 42) u106 106),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1379,Z5435,Z1379,Z1379⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6076,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3433,(R (R Z7256 u28 28) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3690,(R Z7720 u111 111),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4873,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R (R Z5588 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u116 Z2698 116),Z6428,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3881,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1079,(R (R Z5035 u78 78) u127 127),Z1079,Z1079⟩,⟨(R u102 Z1898 102),(R (R (R Z5767 u42 42) u106 106) u127 127),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u121 Z2949 121),(R Z6688 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4402 u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1221 84),Z5315,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2236 u111 111),Z5855,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 Z3304 126),(R (R Z6994 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z653,(R Z4633 u117 117),Z653,Z653⟩,⟨(R u126 Z1541 126),(R (R Z5468 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2426,Z6176,Z2426,Z2426⟩,⟨Z3493,(R (R (R Z7359 u28 28) u92 92) u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3742,(R (R (R Z7751 u28 28) u92 92) u111 111),(R u65 Z68 65)⟩,⟨(R u84 Z903 84),(R Z4903 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1776,(R Z5628 u117 117),Z1776,Z1776⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6494 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4036 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1119,Z5203,Z1119,Z1119⟩,⟨(R u7 Z1986 7),(R (R (R Z5783 u42 42) u106 106) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6773,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z540,Z4485,Z540,Z540⟩,⟨(R u121 Z1265 121),Z5361,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2262,Z5972,Z2262,Z2262⟩,⟨Z3335,Z7076,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4737 u78 78) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1572,(R Z5502 u127 127),Z1572,Z1572⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),Z6220,(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,⟨Z3531,(R (R Z7491 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z163,Z3787,Z7778,Z163⟩,⟨(R u84 Z948 84),(R Z4953 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1814,(R (R Z5665 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2832,(R (R Z6546 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4213 u42 42) u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1146 7),(R (R Z5234 u93 93) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2052 u38 38),(R Z5806 u127 127),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z3048 121),(R (R Z6844 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4560 u42 42) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1337 u92 92),(R Z5411 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2293,(R Z6010 u104 104),Z2293,Z2293⟩,⟨Z3382,Z7152,Z3382,Z3382⟩⟩,⟨⟨Z771,Z4804,Z771,Z771⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5527 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6292,Z2560,Z2560⟩,⟨Z3591,(R (R Z7588 u28 28) u92 92),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7648 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R Z810 u78 78),(R (R Z4860 u42 42) u106 106),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u1 Z1674 1),(R (R Z5568 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2646 116),Z6372,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z268,Z3854,Z268,Z268⟩,⟨Z1044,(R (R (R Z5013 u42 42) u78 78) u106 106),Z1044,Z1044⟩,⟨(R u116 Z1854 116),(R (R Z5755 u42 42) u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6628,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z443,Z4334,Z443,Z443⟩,⟨(R Z1203 u20 20),Z5301,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2198,(R Z5833 u117 117),Z2198,Z2198⟩,⟨(R u126 Z3204 126),Z6895,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z602,(R (R (R Z4585 u42 42) u106 106) u127 127),Z602,Z602⟩,⟨(R Z1389 u92 92),(R Z5439 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2402,Z6112,Z2402,Z2402⟩,⟨Z3443,(R Z7280 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R (R (R Z7736 u28 28) u92 92) u104 104),(R u1 Z40 1)⟩,⟨Z871,Z4884,Z871,Z871⟩,⟨(R Z1735 u38 38),(R (R Z5608 u42 42) u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2704 116),Z6448,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3885,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5045 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1956 102),(R (R Z5771 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2953 121),Z6700,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z503,Z4421,Z503,Z503⟩,⟨(R u84 Z1226 84),Z5324,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2240 u111 111),Z5866,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3317,(R (R Z7000 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u46 Z659 46),Z4649,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1554,(R (R (R Z5472 u42 42) u106 106) u127 127),Z1554,Z1554⟩,⟨(R u46 Z2456 46),Z6192,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3500,(R (R Z7413 u28 28) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3752,(R (R (R Z7756 u28 28) u92 92) u111 111),Z88⟩,⟨Z909,(R (R (R Z4927 u42 42) u78 78) u106 106),Z909,Z909⟩,⟨Z1787,(R Z5639 u117 117),Z1787,Z1787⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6512,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4057 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1125,Z5209,Z1125,Z1125⟩,⟨(R u7 Z1993 7),(R (R (R Z5787 u42 42) u106 106) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3019 57),(R (R Z6796 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z545,(R Z4498 u117 117),Z545,Z545⟩,⟨(R u121 Z1277 121),(R (R Z5375 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2273,Z5980,Z2273,Z2273⟩,⟨Z3351,(R (R Z7108 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z725 7),(R Z4748 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,(R Z5509 u93 93),Z1579,Z1579⟩,⟨(R u57 Z2512 57),Z6240,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3803,(R Z7784 u111 111),(R u84 Z179 84)⟩,⟨(R u84 Z997 84),(R Z4963 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1818,(R (R Z5669 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2837,(R (R Z6554 u28 28) u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z396 1),(R Z4240 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1161 71),(R Z5246 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5814,Z2083,Z2083⟩,⟨(R Z3069 u127 127),Z6849,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z573,(R (R Z4564 u42 42) u106 106),Z573,Z573⟩,⟨Z1341,(R Z5422 u93 93),Z1341,Z1341⟩,⟨(R u46 Z2299 46),(R Z6020 u111 111),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3388,(R (R Z7178 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z777,(R Z4813 u93 93),Z777,Z777⟩,⟨Z1640,(R (R (R Z5543 u42 42) u93 93) u106 106),Z1640,Z1640⟩,⟨(R (R Z2585 u54 54) u58 58),Z6308,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3606,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3606,Z3606⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38781 ok38781)
