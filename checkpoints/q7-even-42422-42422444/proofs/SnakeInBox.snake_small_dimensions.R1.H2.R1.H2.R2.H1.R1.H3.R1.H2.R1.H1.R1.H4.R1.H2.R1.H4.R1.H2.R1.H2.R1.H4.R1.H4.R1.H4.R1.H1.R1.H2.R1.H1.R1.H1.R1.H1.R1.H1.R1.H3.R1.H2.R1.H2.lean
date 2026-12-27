import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39359 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375485) (lf 7969930285327948841008) (lf 90117)) (node (lf 8486285992611741450374) (lf 126458870415456) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129206509478091) (lf 7896044233139708969014) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355080093864) (lf 5682272789415183171592) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 1663115) (lf 864785695783780396) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 9150449853951027707962) (lf 132506252353743) (lf 132506252353743)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 131950724382820) (lf 10403111059) (lf 10403111059)) (node (lf 12282388647) (lf 7896017206044386557996) (lf 12282388647) (lf 12282388647)) (node (lf 1777753) (lf 9150666030031676768320) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 7453367392674450538516) (lf 3195163) (lf 3195163))) (node (node (lf 88521223348365) (lf 131953475846196) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161600707) (lf 1035922479141126188) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 972852294155173896) (lf 15101206689) (lf 15101206689)) (node (lf 3391821) (lf 7453367399271520305184) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597575) (lf 12214919222) (lf 7969930297422576746566) (lf 1597575)) (node (lf 11342766217) (lf 6641602571436743295004) (lf 11342766217) (lf 11342766217)) (node (lf 1495239061920104516) (lf 7822338321638029361206) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177963) (lf 7305631303900850290696) (lf 16175177963) (lf 16175177963))) (node (node (lf 139275) (lf 963869285364187188) (lf 139275) (lf 139275)) (node (lf 91882494582086001678942224) (lf 9150359772062875484200) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107586627) (lf 1035930175722520634) (lf 6107586627) (lf 6107586627)) (node (lf 8121147481) (lf 7453178237092054122508) (lf 8121147481) (lf 8121147481))) (node (node (lf 117110136348821) (lf 112160655638556) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405189058061565992) (lf 8633895976193365557292) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123159866687700) (lf 8634040113371674230868) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162411) (lf 7453232285785140805654) (lf 3162411) (lf 3162411))) (node (node (lf 10625756950164884652048) (lf 116560715481146) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561454579844) (lf 8855256909476329340980) (lf 116561454579844) (lf 116561454579844)) (node (lf 1053968771877191842) (lf 765696606900404250) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3440987) (lf 7231916401692590342182) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 1106020) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267569981440010) (lf 7822230220953321111580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 963870382527004726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856913457) (lf 7969759126551875895304) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1695919) (lf 1053947875249963072) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 8043645199630836695080) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308436063486509076) (lf 9150503900445091135552) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3195139) (lf 7674638245168773726220) (lf 3195139) (lf 3195139))) (node (node (lf 117659959222406) (lf 117659019165736) (lf 117659959222406) (lf 117659959222406)) (node (lf 4362575925) (lf 8265006130714777223212) (lf 4362575925) (lf 4362575925)) (node (lf 990912328639266970) (lf 9150566962934502342742) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473717) (lf 7969903249436533407766) (lf 3473717) (lf 3473717))) (node (node (lf 1466531) (lf 128655746220096) (lf 1466531) (lf 1466531)) (node (lf 1035945575865442438) (lf 864790091213045812) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 127558852821190) (lf 909820591069544490) (lf 127558852821190) (lf 127558852821190)) (node (lf 3539301) (lf 909818391576526886) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1630343) (lf 981870490002604060) (lf 1630343) (lf 1630343)) (node (lf 1351112876781576234) (lf 8264979100320919928860) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 13893198023) (lf 1053942375477182518) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 7969885227341442498568) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 1117009264881107028) (lf 14026940557) (lf 14026940557)) (node (lf 12282388643) (lf 963862685945610280) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 981890278594658368) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 7231817312605183361044) (lf 3260685) (lf 3260685))) (node (node (lf 8043618171440365453450) (lf 123156845821996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 8634031084182186917932) (lf 1581121) (lf 1581121)) (node (lf 1843407) (lf 1035951066443448416) (lf 1843407) (lf 1843407)) (node (lf 3408193) (lf 7453250302382673575962) (lf 3408193) (lf 3408193))) (node (node (lf 94569275605124) (lf 131955623329876) (lf 94569275605124) (lf 94569275605124)) (node (lf 5973254153) (lf 9150548929844295155764) (lf 5973254153) (lf 5973254153)) (node (lf 7584161893) (lf 5460866824533992112136) (lf 7584161893) (lf 7584161893)) (node (lf 3482023) (lf 909820590599782442) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3473789) (lf 7674737355146901635140) (lf 548875)) (node (lf 1384489) (lf 15435874404) (lf 1384489) (lf 1384489)) (node (lf 129206509461699) (lf 8633913996089433210934) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076604459) (lf 7305586267904576503816) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000833945388945089052676) (lf 963864887586111532) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353681) (lf 7896161328929044070458) (lf 132506252353681) (lf 132506252353681)) (node (lf 958549) (lf 7674512144379207122956) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 1117019160754192486) (lf 14161240211) (lf 14161240211)) (node (lf 4362526773) (lf 8486313016404165951532) (lf 4362526773) (lf 4362526773)) (node (lf 6510288983) (lf 8043744298613848326220) (lf 6510288983) (lf 6510288983)) (node (lf 3522845) (lf 7674737328758622568468) (lf 3522845) (lf 3522845))) (node (node (lf 720662262378037388) (lf 112162400469046) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8338874188302428700867) (lf 9150620983040286703660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709622460577) (lf 720652914045222924) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244369) (lf 7453376406470775062560) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335443) (lf 12886007872) (lf 8560226109981379395658) (lf 1335443)) (node (lf 128104447402121) (lf 7527046286976412385308) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912724082885) (lf 8486421108292781178934) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 720650714552205320) (lf 16175177901) (lf 16175177901))) (node (node (lf 253963) (lf 954863185621057590) (lf 253963) (lf 253963)) (node (lf 132503030849709) (lf 8043591156435308150824) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 8634112156672061128762) (lf 14295916691) (lf 14295916691)) (node (lf 16712106200) (lf 7231844329804901122060) (lf 16712106200) (lf 16712106200))) (node (node (lf 954862087519248530) (lf 10469802012) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 32439015923739) (lf 7527109346167288709164) (lf 32439015923739) (lf 32439015923739)) (node (lf 136354476007636) (lf 9150566961834990714964) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309867) (lf 7231916392896497319958) (lf 3309867) (lf 3309867))) (node (node (lf 123705863938193) (lf 12483067962) (lf 123705863938193) (lf 123705863938193)) (node (lf 6912860231) (lf 7822257255745224917044) (lf 6912860231) (lf 6912860231)) (node (lf 1603345245998456900) (lf 909815093511405600) (lf 1603345245998456900) (lf 1603345245998456900)) (node (lf 3375457) (lf 7969786164642314584102) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155205) (lf 15436177510) (lf 1155205) (lf 1155205)) (node (lf 129205167055019) (lf 8633886960198017777692) (lf 129205167055019) (lf 129205167055019)) (node (lf 8707854107422429315212) (lf 9150548930943806783542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662138928) (lf 7453277314084833198088) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214731789) (lf 981896878281670732) (lf 2214731789) (lf 2214731789)) (node (lf 8855301943827497320592) (lf 8855301938875533361192) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510330785941) (lf 954868680830386240) (lf 121510330785941) (lf 121510330785941)) (node (lf 3416479) (lf 7453376395475658784780) (lf 3416479) (lf 3416479))) (node (node (lf 50031738724379) (lf 126455112319016) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 8855301941074556616748) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 1117010363385938006) (lf 14832853149) (lf 14832853149)) (node (lf 3211577) (lf 8560226081394077073430) (lf 3211577) (lf 3211577))) (node (node (lf 15235080355) (lf 119860458373196) (lf 15235080355) (lf 15235080355)) (node (lf 7047012421) (lf 9150449850652492824628) (lf 7047012421) (lf 7047012421)) (node (lf 127008761233574) (lf 1103492972534120516) (lf 127008761233574) (lf 127008761233574)) (node (lf 3359083) (lf 1044926380397887526) (lf 3359083) (lf 3359083)))) (node (node (node (lf 756683911430455428) (lf 1080949681804935196) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304007577771) (lf 9150422815860589019164) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465229) (lf 9150620988537844842550) (lf 5436465229) (lf 5436465229)) (node (lf 974947) (lf 8560199052099731406856) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 1117010364661170262) (lf 11879587985) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 1035920280117870632) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12618104419557713788950) (lf 1008911876358930496) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3244303) (lf 7969687075554907602964) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 136350985551916) (lf 18143888236557) (lf 18143888236557)) (node (lf 1441187618913386528) (lf 8634040091381441675308) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1761487) (lf 9150621011627589025888) (lf 1761487) (lf 1761487)) (node (lf 3211591) (lf 8560181047596826542106) (lf 3211591) (lf 3211591))) (node (node (lf 56628540153895) (lf 14362116182) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047094281) (lf 9150566944242804670516) (lf 7047094281) (lf 7047094281)) (node (lf 7047258153) (lf 6124949611188743929864) (lf 7047258153) (lf 7047258153)) (node (lf 3424627) (lf 7453367408067613327408) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 7969903274725300846660) (lf 1106053)) (node (lf 2751782921) (lf 128658296356966) (lf 2751782921) (lf 2751782921)) (node (lf 8634058124478226456714) (lf 7896071254737473241142) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130307900334251) (lf 8559964864919107715080) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 112711552868493) (lf 1116987274916986924) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433767) (lf 9150638988642703196188) (lf 1433767) (lf 1433767)) (node (lf 8855446076609906966672) (lf 8634031091878768312378) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007221) (lf 5682272791614206427148) (lf 2007221) (lf 2007221))) (node (node (lf 10182836931262867980292) (lf 1117024658043895920) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120705079) (lf 6863008545114027376684) (lf 8120705079) (lf 8120705079)) (node (lf 66526963769429) (lf 9150593979034708475980) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 909808495971876884) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489035404) (lf 123157516910646) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6778626117) (lf 7084369478396991160372) (lf 6778626117) (lf 6778626117)) (node (lf 7181475939) (lf 909804098797781004) (lf 7181475939) (lf 7181475939)) (node (lf 3473749) (lf 7674755349754201849888) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1089541) (lf 14228185172) (lf 1044953868188581976) (lf 1089541)) (node (lf 128104984289417) (lf 774704904525938716) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871693) (lf 8043735279319965663286) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856897103) (lf 7305658325498614562824) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187979) (lf 864793392365174842) (lf 1187979) (lf 1187979)) (node (lf 106114751766697) (lf 819747497869492264) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569923) (lf 9150639005135377612858) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 7969714092754625363980) (lf 1007675) (lf 1007675))) (node (node (lf 10256777031044682629126) (lf 136349911810076) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824107) (lf 8486340038001930223660) (lf 12550824107) (lf 12550824107)) (node (lf 1558312547387064346) (lf 1080980466318475348) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3522861) (lf 7305793441184017317910) (lf 3522861) (lf 3522861))) (node (node (lf 123156108116112) (lf 136351925076026) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217821735768159698950) (lf 8486340042399976734772) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029808136231) (lf 972865488697360416) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 7674728331454972461094) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1613957) (lf 16107266160) (lf 1613957) (lf 1613957)) (node (lf 8633913991695816810634) (lf 7822239228152575868956) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 8855419040162426601526) (lf 5436465223) (lf 5436465223)) (node (lf 132507057856689) (lf 7305793433487435923464) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288473609) (lf 1117004867103031372) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 918826689671823400) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 9150539929242110165056) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 8560199054298754662412) (lf 3178761) (lf 3178761))) (node (node (lf 85232590831888008332066826) (lf 98967589650476) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581243) (lf 8043699245025388494892) (lf 1581243) (lf 1581243)) (node (lf 14832804045) (lf 1008926170010091610) (lf 14832804045) (lf 14832804045)) (node (lf 3359035) (lf 6125039693076896153626) (lf 3359035) (lf 3359035))) (node (node (lf 12148088995) (lf 131955086458956) (lf 12148088995) (lf 12148088995)) (node (lf 5436399625) (lf 8043735278220454035508) (lf 5436399625) (lf 5436399625)) (node (lf 7047274597) (lf 936857582399258694) (lf 7047274597) (lf 7047274597)) (node (lf 3244399) (lf 7674728333653995716650) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1138699) (lf 92368305684520) (lf 1138699) (lf 1138699)) (node (lf 15906250925) (lf 864776897073512476) (lf 15906250925) (lf 15906250925)) (node (lf 6510223437) (lf 7527136375461634375738) (lf 6510223437) (lf 6510223437)) (node (lf 1007699) (lf 8560262102494514708488) (lf 1007699) (lf 1007699))) (node (node (lf 1204243) (lf 1080983766665396314) (lf 1204243) (lf 1204243)) (node (lf 11363716799950764785684) (lf 9150620980841263448104) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564384967) (lf 9150593972437638709312) (lf 14564384967) (lf 14564384967)) (node (lf 3195157) (lf 7453205263087864905748) (lf 3195157) (lf 3195157))) (node (node (lf 10478020867438799962124) (lf 112162266251316) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4765294659) (lf 981879283478380588) (lf 4765294659) (lf 4765294659)) (node (lf 193520556769360) (lf 1117019159478976612) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408201) (lf 909811794506760218) (lf 3408201) (lf 3408201))) (node (node (lf 88859811120685952352403462) (lf 136353804124246) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1080962874132430900) (lf 1663051) (lf 1663051)) (node (lf 8121032745) (lf 7674476113383164837896) (lf 8121032745) (lf 8121032745)) (node (lf 3375481) (lf 7453376415266868084784) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 11543830572) (lf 936856482015215684) (lf 1597573)) (node (lf 7046832169) (lf 136355146301546) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921925) (lf 8486367065097252634678) (lf 44535388921925) (lf 44535388921925)) (node (lf 129758144512170) (lf 6272586614173472079880) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 7526974222789667537028) (lf 837768490630152203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 7084324435803647606824) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 8634058113476532584506) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 6125012663782550487052) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120606761) (lf 7896026213243641315372) (lf 8120606761) (lf 8120606761)) (node (lf 136903762043093) (lf 9150666036628746534988) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 7453178242589612261398) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 8043600170231632674868) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 891795197846405142) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 7969930276531855818784) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 14630838362) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 9150359765465805717532) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301325) (lf 8634031089679745056822) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503521126143398363182) (lf 8560036922513145774088) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433739) (lf 1116994971498381370) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 8264979106917989695528) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 8043699256020504772672) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941725) (lf 7231889365801174908940) (lf 1941725) (lf 1941725))) (node (node (lf 118209782145171) (lf 102265856147496) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575931) (lf 7527136367765052981292) (lf 4362575931) (lf 4362575931)) (node (lf 121510733373595) (lf 8855491114249139077204) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309873) (lf 8560172038198548529174) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 119859653066816) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 7822284277342989189172) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608643271) (lf 909818392046288934) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391845) (lf 7969885243834116915238) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 810733704162213916) (lf 581639) (lf 581639)) (node (lf 33538393350187) (lf 9150404801462079504412) (lf 33538393350187) (lf 33538393350187)) (node (lf 7449731143) (lf 8634085132875273601078) (lf 7449731143) (lf 7449731143)) (node (lf 132506990739632) (lf 8560172030501967134728) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 5436219409) (lf 116557561495636) (lf 5436219409) (lf 5436219409)) (node (lf 12550840499) (lf 954855486690852904) (lf 12550840499) (lf 12550840499)) (node (lf 9002984002601856041108) (lf 8486466149786613104704) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 5682272796012252938260) (lf 3293449) (lf 3293449))) (node (node (lf 120409073885339) (lf 112161729380396) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532087) (lf 7896161321232462676012) (lf 1532087) (lf 1532087)) (node (lf 15101288663) (lf 1117012562409193562) (lf 15101288663) (lf 15101288663)) (node (lf 3506491) (lf 7674566195271317061658) (lf 3506491) (lf 3506491))) (node (node (lf 12148088965) (lf 123159530176596) (lf 12148088965) (lf 12148088965)) (node (lf 5973352517) (lf 9150539922645040398388) (lf 5973352517) (lf 5973352517)) (node (lf 8121032807) (lf 972891876976427088) (lf 8121032807) (lf 8121032807)) (node (lf 3375473) (lf 891806192090267690) (lf 3375473) (lf 3375473)))) (node (node (node (lf 614411) (lf 1116985075893731368) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 9150449837458353291292) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 864793389747929146) (lf 7584096337) (lf 7584096337)) (node (lf 2007267) (lf 5682263784414951669772) (lf 2007267) (lf 2007267))) (node (node (lf 10134659219) (lf 1080987065200279648) (lf 10134659219) (lf 10134659219)) (node (lf 3691405351) (lf 6862999537914772619308) (lf 3691405351) (lf 3691405351)) (node (lf 14430134423) (lf 1116998268758032448) (lf 14430134423) (lf 14430134423)) (node (lf 3227927) (lf 7674593213570546450452) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397517) (lf 123157382692916) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624713411) (lf 1008900881242652716) (lf 13624713411) (lf 13624713411)) (node (lf 15101305049) (lf 9150639029324633423974) (lf 15101305049) (lf 15101305049)) (node (lf 3244363) (lf 7453232291282698944544) (lf 3244363) (lf 3244363))) (node (node (lf 127005875314855) (lf 128657491050586) (lf 127005875314855) (lf 127005875314855)) (node (lf 99740291233317385855918090) (lf 9150639001836842729524) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136905372803241) (lf 7231790284410349322248) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473785) (lf 7674755358550294872112) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 8560226095687728234544) (lf 155653)) (node (lf 8486322021408760414342) (lf 128657893703776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410282221763) (lf 8043618185729653817398) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117024664621465768) (lf 6272568599774962565128) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1155085) (lf 918828891312324652) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 9150548916650155622428) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 8043699252721969889338) (lf 132506252353741) (lf 132506252353741)) (node (lf 134155586912434) (lf 7231790286609372577804) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 12013723795) (lf 136348502524004) (lf 12013723795) (lf 12013723795)) (node (lf 12282388631) (lf 8043591158634331406380) (lf 12282388631) (lf 12282388631)) (node (lf 53332287348821) (lf 7896161338824648720460) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277083) (lf 7674728321559367811092) (lf 3277083) (lf 3277083))) (node (node (lf 121506840682645) (lf 136351522422836) (lf 121506840682645) (lf 121506840682645)) (node (lf 15235342531) (lf 1080958476085919788) (lf 15235342531) (lf 15235342531)) (node (lf 123709890961617) (lf 666609718516678668) (lf 123709890961617) (lf 123709890961617)) (node (lf 3440973) (lf 7674728328156437577760) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1204363) (lf 12214951990) (lf 8560226107782356140102) (lf 1204363)) (node (lf 15637749927) (lf 6715389547731715719196) (lf 15637749927) (lf 15637749927)) (node (lf 1495239061920104460) (lf 8043699250522946633782) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726093) (lf 7453205256490795139080) (lf 15906726093) (lf 15906726093))) (node (node (lf 253969) (lf 1008905281906409524) (lf 253969) (lf 253969)) (node (lf 91882494649641645491159056) (lf 6862999535715749363752) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14430150867) (lf 1053944574500438074) (lf 14430150867) (lf 14430150867)) (node (lf 13872496543863466164312) (lf 7674539165976971395084) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117110136283269) (lf 116558702215196) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405189058732671016) (lf 8855256905078282829868) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1117015867454570708) (lf 9150548947436481200212) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195179) (lf 7674593214670058078230) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516225552) (lf 117660227125306) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 954875284410613892) (lf 9150404814656219037748) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13134604255219359170628) (lf 909811794976522266) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3473755) (lf 7305703377987562766374) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122437) (lf 1138788) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 8264952078723155656732) (lf 129204361732267) (lf 129204361732267)) (node (lf 8117504253868195217548) (lf 8486466144289054965814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856716849) (lf 8560054936911655288840) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 927837190414745734) (lf 1116998269764829248) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 7084346957107568115856) (lf 8265006128515753967656) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 121510599237843) (lf 7896161332227578953792) (lf 121510599237843) (lf 121510599237843)) (node (lf 3227907) (lf 7453367388276404027404) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 119858042454056) (lf 1269787) (lf 1269787)) (node (lf 4362575917) (lf 864785693166534700) (lf 4362575917) (lf 4362575917)) (node (lf 15101305051) (lf 8486511197877514797142) (lf 15101305051) (lf 15101305051)) (node (lf 3506485) (lf 8560199059796312801302) (lf 3506485) (lf 3506485))) (node (node (lf 1859747) (lf 131954281152576) (lf 1859747) (lf 1859747)) (node (lf 8486466157489704943750) (lf 8486367063997741006900) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127558852821158) (lf 1103492970789290026) (lf 127558852821158) (lf 127558852821158)) (node (lf 3359079) (lf 7969930279830390702118) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740061023700435124228) (lf 1008892087766876188) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1351112876580225036) (lf 837755299309240348) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1695947) (lf 1080963973644058678) (lf 1695947) (lf 1695947)) (node (lf 958563) (lf 8560181037701221892104) (lf 958563) (lf 958563))) (node (node (lf 10805715081) (lf 1117009265149542484) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 9150548923247225389096) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 8634058116775067467840) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 7305604288900155785236) (lf 3293453) (lf 3293453))) (node (node (lf 981886983751221386) (lf 11543543852) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4362575905) (lf 9150539918246993887276) (lf 4362575905) (lf 4362575905)) (node (lf 14698602703) (lf 1053965465221365856) (lf 14698602703) (lf 14698602703)) (node (lf 3522881) (lf 7453277323980437848090) (lf 3522881) (lf 3522881))) (node (node (lf 98967322116228) (lf 136353669906516) (lf 98967322116228) (lf 98967322116228)) (node (lf 7046995977) (lf 8265123228703135580212) (lf 7046995977) (lf 7046995977)) (node (lf 62129454227497) (lf 5534653800828964536328) (lf 62129454227497) (lf 62129454227497)) (node (lf 3506545) (lf 8560226092389193351210) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 286739) (lf 3506557) (lf 7969885260326791331908) (lf 286739)) (node (lf 3288670247) (lf 15704342628) (lf 3288670247) (lf 3288670247)) (node (lf 129207314768067) (lf 8855274924974350483510) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355992209000575549514) (lf 7453160220494521352200) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 95117487743109) (lf 1035922481624170540) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450159) (lf 1080949679992897564) (lf 1450159) (lf 1450159)) (node (lf 1080987069898670284) (lf 8043735281518988918842) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 958517) (lf 7969660049559096819724) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 1080992562758418538) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421737) (lf 8633886968994110799916) (lf 3691421737) (lf 3691421737)) (node (lf 66526963769431) (lf 8265123241897275113548) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178785) (lf 7674755343157132083220) (lf 3178785) (lf 3178785))) (node (node (lf 990879889489084564) (lf 116560447045686) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 8855491092258906521644) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 720652914447876108) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375445) (lf 7674737335355692335136) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 12886040640) (lf 8560262142076933308496) (lf 1597587)) (node (lf 11879653513) (lf 7822194192156302082076) (lf 11879653513) (lf 11879653513)) (node (lf 121510062301387) (lf 8633995060882726027318) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 6272640657369000624136) (lf 15906480301) (lf 15906480301))) (node (node (lf 385055) (lf 963870384875814966) (lf 385055) (lf 385055)) (node (lf 106114751783081) (lf 7822239234749645635624) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 8855473085556978401338) (lf 14698602707) (lf 14698602707)) (node (lf 136905574121688) (lf 7305631306099873546252) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 954862087049461892) (lf 126454307012636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104750433446281258) (lf 7822257251347178405932) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1794139) (lf 1008922871475208276) (lf 1794139) (lf 1794139)) (node (lf 3375405) (lf 7305703369191469744150) (lf 3375405) (lf 3375405))) (node (node (lf 123708011454621) (lf 126456320278586) (lf 123708011454621) (lf 123708011454621)) (node (lf 6912925767) (lf 8043618184630142189620) (lf 6912925767) (lf 6912925767)) (node (lf 1892455) (lf 1103492970118201376) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 8560081975002093977638) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221601413) (lf 15704580202) (lf 13221601413) (lf 13221601413)) (node (lf 129205167022243) (lf 8855247889082935050268) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854109071898083468) (lf 8265123229802647207990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792661942320) (lf 7674638242969750470664) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 3288473613) (lf 1008918476045942860) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497287824) (lf 9150449844055423057960) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 117112149942421) (lf 8486457142587358347328) (lf 117112149942421) (lf 117112149942421)) (node (lf 3482023) (lf 7674737324360576057356) (lf 3482023) (lf 3482023))) (node (node (lf 32437673615379) (lf 128654135607336) (lf 32437673615379) (lf 32437673615379)) (node (lf 4094009373) (lf 9150449846254446313516) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 8634112172065223917654) (lf 15101305045) (lf 15101305045)) (node (lf 3227961) (lf 936831193247776790) (lf 3227961) (lf 3227961))) (node (node (lf 12013887651) (lf 123158993305676) (lf 12013887651) (lf 12013887651)) (node (lf 4765294601) (lf 8043699249423435006004) (lf 4765294601) (lf 4765294601)) (node (lf 1908841) (lf 936856482887630916) (lf 1908841) (lf 1908841)) (node (lf 3391851) (lf 7305703380186586021930) (lf 3391851) (lf 3391851)))) (node (node (node (lf 92368171745412) (lf 1116978478823964700) (lf 92368171745412) (lf 92368171745412)) (node (lf 11611234445) (lf 7527136358968959959068) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412365) (lf 8855491097756464660534) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 909801898902110216) (lf 974931) (lf 974931))) (node (node (lf 14027071633) (lf 1008926172627337306) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 1080956277062664232) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 8486511185782886891584) (lf 14564384979) (lf 14564384979)) (node (lf 3260687) (lf 6125039689778361270292) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 100067638165556) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953460897) (lf 8855401020266358947884) (lf 12953460897) (lf 12953460897)) (node (lf 123159933796558) (lf 9150639026026098540640) (lf 123159933796558) (lf 123159933796558)) (node (lf 3227975) (lf 7674755346455666966554) (lf 3227975) (lf 3227975))) (node (node (lf 88858040197222780681601030) (lf 126458199326806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047159817) (lf 8634085131775761973300) (lf 7047159817) (lf 7047159817)) (node (lf 8121098345) (lf 7231754255613330292744) (lf 8121098345) (lf 8121098345)) (node (lf 3473779) (lf 7674728336952530599984) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 1138821) (lf 10470121500) (lf 8560199085085080240196) (lf 1138821)) (node (lf 7046766631) (lf 131956831289446) (lf 7046766631) (lf 7046766631)) (node (lf 8634058123378647646346) (lf 8043645207327418089526) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130307900137643) (lf 675614718278418440) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112710479093893) (lf 819754097288069172) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 9150666010240467468316) (lf 1450033) (lf 1450033)) (node (lf 1080987069898670224) (lf 9150539925943575281722) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 8121147495) (lf 7231799293808627335180) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981046450943836164) (lf 1117024658312331376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8120623145) (lf 7084369473998944649260) (lf 8120623145) (lf 8120623145)) (node (lf 8120901717) (lf 1117004865827799116) (lf 8120901717) (lf 8120901717)) (node (lf 3293473) (lf 8560226080294565445652) (lf 3293473) (lf 3293473))) (node (node (lf 2214846491) (lf 12214632502) (lf 2214846491) (lf 2214846491)) (node (lf 6778691653) (lf 7527091336166825705524) (lf 6778691653) (lf 6778691653)) (node (lf 7181492323) (lf 1044912087619141644) (lf 7181492323) (lf 7181492323)) (node (lf 3490133) (lf 7969903254934091546656) (lf 3490133) (lf 3490133)))) (node (node (node (lf 872488965) (lf 14228217940) (lf 872488965) (lf 872488965)) (node (lf 1044931881915957384) (lf 8486276978811053899804) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 121510062301381) (lf 8265096208204882935862) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503521126143666995246) (lf 7453232278088559411208) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1187975) (lf 981886982677020730) (lf 1187975) (lf 1187975)) (node (lf 97318390276241) (lf 8855256902879259574312) (lf 97318390276241) (lf 97318390276241)) (node (lf 14698569875) (lf 9150666026733141884986) (lf 14698569875) (lf 14698569875)) (node (lf 1007677) (lf 7231871351402665394188) (lf 1007677) (lf 1007677))) (node (node (lf 10256777044238822162438) (lf 94569274638376) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824091) (lf 8633913990591875072044) (lf 12550824091) (lf 12550824091)) (node (lf 1558312547386998810) (lf 1117009263874310228) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3178801) (lf 7453367393773962166294) (lf 3178801) (lf 3178801))) (node (node (lf 123158188531868) (lf 112163071557696) (lf 123158188531868) (lf 123158188531868)) (node (lf 118211393151171) (lf 8633913994989921583156) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 1044923082332766240) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 7969876236634862157862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (node (lf 8633913990596238000266) (lf 819740900799725596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449747535) (lf 9150566945342316298294) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 7453367386077380771848) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957257) (lf 963886877818667092) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 8855355982071061905448) (lf 3959857203) (lf 3959857203)) (node (lf 121510330671253) (lf 8043744292016778559552) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 909804097925365772) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957988797898440714) (lf 100067101294636) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953510063) (lf 918828888695078956) (lf 12953510063) (lf 12953510063)) (node (lf 14832803997) (lf 8486511200076538052698) (lf 14832803997) (lf 14832803997)) (node (lf 3391803) (lf 7231844337501482516506) (lf 3391803) (lf 3391803))) (node (node (lf 12148121763) (lf 136353133035596) (lf 12148121763) (lf 12148121763)) (node (lf 7047159879) (lf 8265096207105371308084) (lf 7047159879) (lf 7047159879)) (node (lf 57731273498665) (lf 972886379418288198) (lf 57731273498665) (lf 57731273498665)) (node (lf 3285391) (lf 7969876238833885413418) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 1035920282600914984) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 8486367050803601473564) (lf 130304007577741) (lf 130304007577741)) (node (lf 7583965261) (lf 7822284280641524072506) (lf 7583965261) (lf 7583965261)) (node (lf 811091) (lf 972852293685411848) (lf 811091) (lf 811091))) (node (node (lf 1543675923) (lf 1117012563684425818) (lf 1543675923) (lf 1543675923)) (node (lf 12148170901) (lf 9150638995239772962856) (lf 12148170901) (lf 12148170901)) (node (lf 14564384919) (lf 1035933474257403968) (lf 14564384919) (lf 14564384919)) (node (lf 3227925) (lf 7674566191972782178324) (lf 3227925) (lf 3227925))) (node (node (lf 10478020865789331144716) (lf 116560312827956) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5033730115) (lf 8634058105779951190060) (lf 5033730115) (lf 5033730115)) (node (lf 193520556769312) (lf 1080992560946430052) (lf 193520556769312) (lf 193520556769312)) (node (lf 3457353) (lf 7969930273233320935450) (lf 3457353) (lf 3457353))) (node (node (lf 100616656707747) (lf 123159932829786) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979623499) (lf 8634112153373526245428) (lf 58829979623499) (lf 58829979623499)) (node (lf 136905372803303) (lf 5534689829625983565832) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408249) (lf 7674737344151785357360) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138823) (lf 11543863340) (lf 8560262135479863541828) (lf 1138823)) (node (lf 57727649128457) (lf 136355548954736) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388921869) (lf 8633941017687197483062) (lf 44535388921869) (lf 44535388921869)) (node (lf 129758144315562) (lf 7453178234893030866952) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 7527046280383705464964) (lf 864790093561856052) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446953) (lf 7527046293573482151976) (lf 62126769446953) (lf 62126769446953)) (node (lf 6107603027) (lf 8855419042361449857082) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 6272586616372495335436) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120705065) (lf 8043600165833586163756) (lf 8120705065) (lf 8120705065)) (node (lf 136904298930391) (lf 8265105231896812109908) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260711) (lf 7305631311597431685142) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793629) (lf 136351656640566) (lf 53328528793629) (lf 53328528793629)) (node (lf 116561924366530) (lf 8264961099116549947444) (lf 116561924366530) (lf 116561924366530)) (node (lf 15504007331) (lf 909809595953266710) (lf 15504007331) (lf 15504007331)) (node (lf 3490135) (lf 8560262115688654241824) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 14630871130) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 6715425576528734748700) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323533) (lf 8855392018564662329398) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503516619794991923246) (lf 747672312316477448) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695883) (lf 918839886428602432) (lf 1695883) (lf 1695883)) (node (lf 106114751733905) (lf 9150422822457658785832) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308436063486623812) (lf 8265060184905422045248) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16376496348) (lf 7453250294686092181516) (lf 16376496348) (lf 16376496348))) (node (node (lf 100065692762246) (lf 105564391079976) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094124085) (lf 7822284272944942678060) (lf 4094124085) (lf 4094124085)) (node (lf 14698569931) (lf 9150639019429028773972) (lf 14698569931) (lf 14698569931)) (node (lf 3375413) (lf 7453376400973216923670) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 123158187999296) (lf 2886000675) (lf 2886000675)) (node (lf 963883583311200390) (lf 7896071253637961613364) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108608643239) (lf 1103492970520854566) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424613) (lf 7674755353052736733222) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 864776899690758172) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 7084387479601361141788) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 8855446061760190873654) (lf 14027448523) (lf 14027448523)) (node (lf 132506990543024) (lf 882780301137838088) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 9731940489) (lf 1035944471588290644) (lf 9731940489) (lf 9731940489)) (node (lf 12148170915) (lf 8634031081983163662376) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 8634040102376557953088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178765) (lf 7453160227091591118868) (lf 3178765) (lf 3178765))) (node (node (lf 837755303000948874) (lf 116559775957036) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1532079) (lf 8043735273822407524396) (lf 1532079) (lf 1532079)) (node (lf 15101288655) (lf 9150621008329054142554) (lf 15101288655) (lf 15101288655)) (node (lf 3522875) (lf 7969714100451206758426) (lf 3522875) (lf 3522875))) (node (node (lf 12148121733) (lf 14227898452) (lf 12148121733) (lf 12148121733)) (node (lf 7047094341) (lf 8043744285419708792884) (lf 7047094341) (lf 7047094341)) (node (lf 66527500754985) (lf 1044949471014486096) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408241) (lf 7674755355251759988778) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155211) (lf 810742499986800684) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 8265060165114212745244) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 8486367067296275890234) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007219) (lf 5903624713299868942348) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 1117015862219309152) (lf 10403094675) (lf 10403094675)) (node (lf 3691405335) (lf 7084360466799689891884) (lf 3691405335) (lf 3691405335)) (node (lf 118211661586583) (lf 9150620994035402981440) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 7453250299084138692628) (lf 3277079) (lf 3277079))) (node (node (lf 121506840682651) (lf 12080414772) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161584323) (lf 8486511174787770613804) (lf 14161584323) (lf 14161584323)) (node (lf 15101305041) (lf 9150666050922397696102) (lf 15101305041) (lf 15101305041)) (node (lf 3293515) (lf 7453250305681208459296) (lf 3293515) (lf 3293515))) (node (node (lf 127005875298467) (lf 131956025983066) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 7084387493895012302902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136355549880550) (lf 7305577260705321746440) (lf 136355549880550) (lf 136355549880550)) (node (lf 3506553) (lf 7969903263730184568880) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 8560262124484747264048) (lf 286725)) (node (lf 8486322024707362447494) (lf 131956428636256) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 129206375243971) (lf 8264979114614571089974) (lf 129206375243971) (lf 129206375243971)) (node (lf 136355549880488) (lf 6493929528659879837704) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 42334217805837) (lf 954857688331354156) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 8855419025868775440412) (lf 7449468967) (lf 7449468967)) (node (lf 123709085556881) (lf 8633995063081749282874) (lf 123709085556881) (lf 123709085556881)) (node (lf 991349) (lf 7305577262904345001996) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 136348770959460) (lf 14161207443) (lf 14161207443)) (node (lf 12282290327) (lf 8264952087519248678956) (lf 12282290327) (lf 12282290327)) (node (lf 5973401685) (lf 8634031101774372962380) (lf 5973401685) (lf 5973401685)) (node (lf 3391773) (lf 7969876226739257507860) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 102266795671606) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 1116987273641754668) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 1103463281961631756) (lf 123709890961569) (lf 123709890961569)) (node (lf 3457357) (lf 7969876233336327274528) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1335435) (lf 12483354682) (lf 936857581526843462) (lf 1335435)) (node (lf 97318121824393) (lf 6862963500321660567580) (lf 97318121824393) (lf 97318121824393)) (node (lf 1495237412451287052) (lf 8265060179407863906358) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 7674566185375712411656) (lf 15906726061) (lf 15906726061))) (node (node (lf 385041) (lf 98965107015732) (lf 385041) (lf 385041)) (node (lf 97318524526761) (lf 7084360464600666636328) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698586323) (lf 1080966172667314234) (lf 14698586323) (lf 14698586323)) (node (lf 136905574121688) (lf 7969687071156861091852) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 810733704834072708) (lf 117658213859356) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1405189058732654632) (lf 9150404810258172526636) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 136354006221012) (lf 981901273710936148) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244331) (lf 747680008897871894) (lf 3244331) (lf 3244331))) (node (node (lf 10625756967207516209168) (lf 119859250413626) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 116561924366468) (lf 7084387492795500675124) (lf 116561924366468) (lf 116561924366468)) (node (lf 1603345245998456930) (lf 1103492969715548186) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 3490139) (lf 7453277330577507614758) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 15436144742) (lf 13221568645) (lf 13221568645)) (node (lf 129204227498147) (lf 810733701544968220) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707800064226900869260) (lf 8634040096878999814198) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 7231916385199915925512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1187857) (lf 954875280517398604) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320616) (lf 864783494143279144) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 119311307530437) (lf 8043735284817523802176) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293443) (lf 7674728317161321299980) (lf 3293443) (lf 3293443))) (node (node (lf 32437673631771) (lf 123156577386536) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362575901) (lf 8486367059599694495788) (lf 4362575901) (lf 4362575901)) (node (lf 14832853205) (lf 9150593984532266614870) (lf 14832853205) (lf 14832853205)) (node (lf 3522869) (lf 909809595483504662) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 136352327729216) (lf 11476983971) (lf 11476983971)) (node (lf 5436399685) (lf 8633941016587685855284) (lf 5436399685) (lf 5436399685)) (node (lf 1044962122311188646) (lf 909820591472197674) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3408231) (lf 8560226090190170095654) (lf 3408231) (lf 3408231)))) (node (node (node (lf 756683911430455428) (lf 85771235917852) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1351112876781576204) (lf 8633913981795782049820) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 1695943) (lf 1116992771199893558) (lf 1695943) (lf 1695943)) (node (lf 958547) (lf 7674755336560062316552) (lf 958547) (lf 958547))) (node (node (lf 11879456905) (lf 1008923973604081750) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 9150566937645734903848) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 8855419045659984740416) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 7453178241490100633620) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 128654404042796) (lf 1286173) (lf 1286173)) (node (lf 35738221944865) (lf 8043744281021662281772) (lf 35738221944865) (lf 35738221944865)) (node (lf 1794263) (lf 1080987063388242016) (lf 1794263) (lf 1794263)) (node (lf 3547567) (lf 7453367395972985421850) (lf 3547567) (lf 3547567))) (node (node (lf 98967590551684) (lf 119861129461846) (lf 98967590551684) (lf 98967590551684)) (node (lf 7047159889) (lf 981883681524891700) (lf 7047159889) (lf 7047159889)) (node (lf 8121032805) (lf 5682227753418909384712) (lf 8121032805) (lf 8121032805)) (node (lf 3359091) (lf 8560262121186212380714) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 8560181070686570725444) (lf 548899)) (node (lf 26940786663433) (lf 16107044964) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 7527136373262611120182) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355992209000575549482) (lf 7674521149379438624776) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 95118293082253) (lf 1053936880133685292) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 1116978477548732444) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322190992) (lf 8265096210403906191418) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2040053) (lf 8559955859918876213260) (lf 2040053) (lf 2040053))) (node (node (lf 1220629) (lf 1117021359509012586) (lf 1220629) (lf 1220629)) (node (lf 8120623157) (lf 8855247897879028072492) (lf 8120623157) (lf 8120623157)) (node (lf 8120901719) (lf 9150566957436944203852) (lf 8120901719) (lf 8120901719)) (node (lf 3211553) (lf 7969903248337021779988) (lf 3211553) (lf 3211553))) (node (node (lf 990879889489084556) (lf 117659958689846) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412128323) (lf 9150638997438796218412) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 909804098395127820) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 7969885240535582031904) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 13691314252) (lf 972891876104011856) (lf 1597603)) (node (lf 15637815465) (lf 7895981168451274506268) (lf 15637815465) (lf 15637815465)) (node (lf 130306155323595) (lf 9150503894947532996662) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218401956012) (lf 6494001586253917896712) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 647199) (lf 100064618643510) (lf 647199) (lf 647199)) (node (lf 132503030849705) (lf 8043600163634562908200) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 9150620990736868098106) (lf 14430134467) (lf 14430134467)) (node (lf 1007723) (lf 7453205258689818394636) (lf 1007723) (lf 1007723))) (node (node (lf 954862087519248516) (lf 128653330300956) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11585104750433446281242) (lf 8264979109117012951084) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 50033349713947) (lf 8486511196778003169364) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391789) (lf 7453277321781414592534) (lf 3391789) (lf 3391789))) (node (node (lf 123708011454609) (lf 128655343566906) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630151012419) (lf 8264979113515059462196) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029942616103) (lf 909815093914058784) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440993) (lf 7305793449980110340134) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1220741) (lf 15704612970) (lf 1220741) (lf 1220741)) (node (lf 6862972516324592599178) (lf 6863008536317934354460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 981884781036519478) (lf 1695823) (lf 1695823)) (node (lf 1657386792259289136) (lf 7969786148149640167432) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5435957261) (lf 112159514984524) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827363070096) (lf 7822338313941447966760) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 121510599237829) (lf 8634031095177303195712) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 7674755338759085572108) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 131952670539816) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953542839) (lf 7822338316140471222316) (lf 12953542839) (lf 12953542839)) (node (lf 15101305037) (lf 9150639020528540401750) (lf 15101305037) (lf 15101305037)) (node (lf 3277113) (lf 8560262110191096102934) (lf 3277113) (lf 3277113))) (node (node (lf 15235113123) (lf 13691027532) (lf 15235113123) (lf 15235113123)) (node (lf 5973352519) (lf 8633995059783214399540) (lf 5973352519) (lf 5973352519)) (node (lf 62129454243941) (lf 1103500669115629636) (lf 62129454243941) (lf 62129454243941)) (node (lf 3441003) (lf 7453277332776530870314) (lf 3441003) (lf 3441003)))) (node (node (node (lf 92368641532038) (lf 819747500486737960) (lf 92368641532038) (lf 92368641532038)) (node (lf 15906218155) (lf 7822284264148849655836) (lf 15906218155) (lf 15906218155)) (node (lf 7583965263) (lf 9150639002936354357302) (lf 7583965263) (lf 7583965263)) (node (lf 974899) (lf 7969930263337716285448) (lf 974899) (lf 974899))) (node (node (lf 14027202705) (lf 119856096378970) (lf 14027202705) (lf 14027202705)) (node (lf 3557187605) (lf 1116985074618499112) (lf 3557187605) (lf 3557187605)) (node (lf 119311441748167) (lf 8634085138372831739968) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293455) (lf 7231844334202947633172) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 102266661453876) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953452704) (lf 9150548925446248644652) (lf 12953452704) (lf 12953452704)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 7969903251635556663322) (lf 3293511) (lf 3293511))) (node (node (lf 88859811084653856798556166) (lf 128657222615126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532535098593296452) (lf 9150593965840568942644) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 66528037642281) (lf 7305541231908302716936) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506547) (lf 7969876242132420296752) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1204357) (lf 11275395112) (lf 7969930296323065118788) (lf 1204357)) (node (lf 57727112241161) (lf 136354877866086) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058124478159274122) (lf 8265006136212335362102) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207851638955) (lf 5903651732698609958920) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 112711552966797) (lf 837768490630152199) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605737) (lf 6641602578033813061672) (lf 35737416605737) (lf 35737416605737)) (node (lf 1080987069898653840) (lf 8265105217603160948794) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 8121147479) (lf 7453160222693544607756) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981059645083369476) (lf 92369446043676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362510377) (lf 7527091331768779194412) (lf 4362510377) (lf 4362510377)) (node (lf 8120967257) (lf 9150621000632472748108) (lf 8120967257) (lf 8120967257)) (node (lf 3162407) (lf 8560262109091584475156) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 126456051843126) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 7822239241346715402292) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 720657312494387220) (lf 6913024067) (lf 6913024067)) (node (lf 3539285) (lf 8560199065293870940192) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409359877) (lf 14362402902) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 8633850931400998748188) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 954863183272247350) (lf 130306155323589) (lf 130306155323589)) (node (lf 110620845065368920025317422) (lf 7674593206973476683784) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433745) (lf 1053944576715079738) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 7084387486198430908456) (lf 106114751766673) (lf 106114751766673)) (node (lf 8043744303020015894674) (lf 7822338327135587500096) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 208915397509180) (lf 7453232280287582666764) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 10256777044239291965446) (lf 98967321215016) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550758555) (lf 8855274919476792344620) (lf 12550758555) (lf 12550758555)) (node (lf 12765696388194831515674) (lf 8634112170965712289876) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211569) (lf 7674728322658879438870) (lf 3211569) (lf 3211569))) (node (node (lf 1008911880453062800) (lf 116561118134336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 127007486173379) (lf 8855274923874838855732) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 1044923082735419424) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539297) (lf 7453376409769309945894) (lf 3539297) (lf 3539297)))) (node (node (node (lf 188423) (lf 16644137080) (lf 188423) (lf 188423)) (node (lf 8633913991695749628042) (lf 8486322014807327686684) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302214727) (lf 1008906378800791606) (lf 5302214727) (lf 5302214727)) (node (lf 132506789224625) (lf 7674728314962298044424) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3288604689) (lf 981901276328181844) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 9150503887250951602216) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 8265105220901695832128) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 8560226075896518934540) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 102266124582956) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581239) (lf 8486421102795223040044) (lf 1581239) (lf 1581239)) (node (lf 14832738461) (lf 8634085152666482901082) (lf 14832738461) (lf 14832738461)) (node (lf 3440955) (lf 7305631313796454940698) (lf 3440955) (lf 3440955))) (node (node (lf 12148121769) (lf 117661971955796) (lf 12148121769) (lf 12148121769)) (node (lf 5973270537) (lf 954862083760619572) (lf 5973270537) (lf 5973270537)) (node (lf 66528037642343) (lf 1103496271471706186) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309935) (lf 7453376411968333201450) (lf 3309935) (lf 3309935)))) (node (node (node (lf 221195) (lf 1053934681110429736) (lf 221195) (lf 221195)) (node (lf 15906218125) (lf 8633941003393546321948) (lf 15906218125) (lf 15906218125)) (node (lf 62128917192781) (lf 8043645209526441345082) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 1044909887723470856) (lf 811059) (lf 811059))) (node (node (lf 1812111379) (lf 123154631262304) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751380) (lf 9150666016837537234984) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441649815) (lf 1053947873035321408) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162391) (lf 7969714097152671875092) (lf 3162391) (lf 3162391))) (node (node (lf 10478020867438799912972) (lf 117659824472116) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 5033746499) (lf 8855419034664868462636) (lf 5033746499) (lf 5033746499)) (node (lf 193520556703776) (lf 1117021358502264932) (lf 193520556703776) (lf 193520556703776)) (node (lf 3490121) (lf 8560262112390119358490) (lf 3490121) (lf 3490121))) (node (node (lf 127004935774371) (lf 14630551642) (lf 127004935774371) (lf 127004935774371)) (node (lf 99739700883462732043010058) (lf 9150620987438333214772) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132506789404841) (lf 5682263782215928414216) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424633) (lf 8560181059691454447664) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204359) (lf 12080701492) (lf 7674755370644922777670) (lf 1204359)) (node (lf 7046766601) (lf 6346436651858344083484) (lf 7046766601) (lf 7046766601)) (node (lf 42336231399437) (lf 8855301946572114755638) (lf 42336231399437) (lf 42336231399437)) (node (lf 1062978719843958954) (lf 7674539163777948139528) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 7527046286980976582794) (lf 864790093830291508) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91880723694654925561987088) (lf 8043555127638289121320) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933443) (lf 9150566947541339553850) (lf 5704933443) (lf 5704933443)) (node (lf 7986667575) (lf 7231817308207136849932) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626117) (lf 102265050841116) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271735988264) (lf 8264961094718503436332) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 136904298930389) (lf 963886875201421396) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309863) (lf 7453205264187376533526) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 105565599039546) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 819754094939258932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15772442819) (lf 1103492969447112726) (lf 15772442819) (lf 15772442819)) (node (lf 3359067) (lf 7453250308979743342630) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630683653) (lf 15033491552) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 6862999529118679597084) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793800333) (lf 9150539923744552026166) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 7453250292487068925960) (lf 1974385) (lf 1974385))) (node (node (lf 1433735) (lf 981890281211904064) (lf 1433735) (lf 1433735)) (node (lf 132504104607913) (lf 7527136365566029725736) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308436063486623764) (lf 918839883811356736) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 7674611223571009454092) (lf 3162371) (lf 3162371))) (node (node (lf 117657878806662) (lf 112161460944936) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094124077) (lf 7896071249239915102252) (lf 4094124077) (lf 4094124077)) (node (lf 14698569883) (lf 9150666041026793046100) (lf 14698569883) (lf 14698569883)) (node (lf 3391797) (lf 7674737329858134196246) (lf 3391797) (lf 3391797))) (node (node (lf 1368227) (lf 12885721152) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 8043645206227906461748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608413863) (lf 909818392448942118) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457381) (lf 7969903258232626429990) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1237127) (lf 918820095219302428) (lf 1237127) (lf 1237127)) (node (lf 33538124898317) (lf 7527109337371195686940) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448519) (lf 9150593966940080570422) (lf 14027448519) (lf 14027448519)) (node (lf 132506722107568) (lf 7453376393276635529224) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 10805715085) (lf 1053958870366240852) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 9150539916047970631720) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834291348) (lf 9150548936441364922432) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195149) (lf 6125012668180596998164) (lf 3195149) (lf 3195149))) (node (node (lf 981870491076804746) (lf 117659287601196) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1499311) (lf 954857685714108460) (lf 1499311) (lf 1499311)) (node (lf 1843419) (lf 9150639022727563657306) (lf 1843419) (lf 1843419)) (node (lf 3350935) (lf 7453232287984164061210) (lf 3350935) (lf 3350935))) (node (node (lf 810742502202294404) (lf 126458065109076) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 5436383241) (lf 8265105214304626065460) (lf 5436383241) (lf 5436383241)) (node (lf 7047274537) (lf 1103509466550960216) (lf 7047274537) (lf 7047274537)) (node (lf 3441009) (lf 7969903260431649685546) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1269899) (lf 819749699241558060) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 8855355975473992138780) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 8633941019886220738618) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 126452897726564) (lf 12013707411) (lf 12013707411)) (node (lf 3691307031) (lf 7527082324569524437036) (lf 3691307031) (lf 3691307031)) (node (lf 14430036119) (lf 8855491103254022799424) (lf 14430036119) (lf 14430036119)) (node (lf 3293463) (lf 7453277320681902964756) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 126455917625396) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 8634085127377715462188) (lf 15235326147) (lf 15235326147)) (node (lf 15101272273) (lf 9150666053121420951658) (lf 15101272273) (lf 15101272273)) (node (lf 3342667) (lf 7453277327278972731424) (lf 3342667) (lf 3342667))) (node (node (lf 127005875364007) (lf 136354072559706) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455107) (lf 7527109351664846848054) (lf 113813212455107) (lf 113813212455107)) (node (lf 1117024664621465768) (lf 7453151213295266594824) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3187075) (lf 8560199074089963962416) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286731) (lf 3441021) (lf 972874283917967408) (lf 286731)) (node (lf 8486322024707295297670) (lf 136354475212896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 837769592960401462) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 7231799291609604079624) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 963864887317676076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1008892085149630492) (lf 11879702699) (lf 11879702699)) (node (lf 132505178579089) (lf 9150503897146556252218) (lf 132505178579089) (lf 132505178579089)) (node (lf 958565) (lf 7453151215494289850380) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 1080990363735162982) (lf 12013756563) (lf 12013756563)) (node (lf 100617260679318) (lf 810742497637990444) (lf 100617260679318) (lf 100617260679318)) (node (lf 66526426882133) (lf 9150539935839179931724) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490077) (lf 7453376399873705295892) (lf 3490077) (lf 3490077))) (node (node (lf 121506572181645) (lf 105565330604086) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235375299) (lf 8634112148975479734316) (lf 15235375299) (lf 15235375299)) (node (lf 123709890896033) (lf 666609718919331852) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490125) (lf 882793495277371424) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597579) (lf 12483387450) (lf 8560262136579375169606) (lf 1597579)) (node (lf 128104984289447) (lf 7084324429206577840156) (lf 128104984289447) (lf 128104984289447)) (node (lf 1495239061920055308) (lf 918834386253217846) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177933) (lf 7969714090555602108424) (lf 16175177933) (lf 16175177933))) (node (node (lf 647185) (lf 1080962875944468532) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 7822230227550390878248) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 1116994970223149114) (lf 14295916739) (lf 14295916739)) (node (lf 16712106216) (lf 6125039685380314759180) (lf 16712106216) (lf 16712106216))) (node (node (lf 954848892909928580) (lf 123155772080156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1531963) (lf 7084387488397454164012) (lf 1531963) (lf 1531963)) (node (lf 136354476007638) (lf 8634058127770183745620) (lf 136354476007638) (lf 136354476007638)) (node (lf 3260715) (lf 7453250300183650320406) (lf 3260715) (lf 3260715))) (node (node (lf 106113677893777) (lf 123157785346106) (lf 106113677893777) (lf 106113677893777)) (node (lf 1630279) (lf 7527109350565335220276) (lf 1630279) (lf 1630279)) (node (lf 1603345245797105732) (lf 909811795379175450) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3318163) (lf 7674638259462424887334) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 129205167038635) (lf 8486313007608072929308) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898132620) (lf 8855401025763917086774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662138960) (lf 7305703361494888349704) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1140957193) (lf 963882479772155980) (lf 1140957193) (lf 1140957193)) (node (lf 8855234388183685070992) (lf 8633941009990616088616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307530389) (lf 8265096213702441074752) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 7969876222341210996748) (lf 3318163) (lf 3318163))) (node (node (lf 32437539397651) (lf 11275108392) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094074925) (lf 8633941012189639344172) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 1035945568885309526) (lf 14832853197) (lf 14832853197)) (node (lf 3178809) (lf 7969930271034297679894) (lf 3178809) (lf 3178809))) (node (node (lf 12013854883) (lf 116561923440716) (lf 12013854883) (lf 12013854883)) (node (lf 5973270597) (lf 8855301945472603127860) (lf 5973270597) (lf 5973270597)) (node (lf 127558852591782) (lf 1103492971191943216) (lf 127558852591782) (lf 127558852591782)) (node (lf 3457383) (lf 8560262118987189125158) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79174032212100) (lf 1053928084040663068) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879686315) (lf 8855274910680699322396) (lf 11879686315) (lf 11879686315)) (node (lf 1712209) (lf 8855473083357955145782) (lf 1712209) (lf 1712209)) (node (lf 1007735) (lf 7969903241739952013320) (lf 1007735) (lf 1007735))) (node (node (lf 14026940553) (lf 1080981567642140758) (lf 14026940553) (lf 14026940553)) (node (lf 12550824083) (lf 8855446054063609479208) (lf 12550824083) (lf 12550824083)) (node (lf 12618104419557713788998) (lf 9150566950839874437184) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3211535) (lf 7674539170375017906196) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 131952938975276) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362477601) (lf 963864884968865836) (lf 4362477601) (lf 4362477601)) (node (lf 1794255) (lf 1117015860944076896) (lf 1794255) (lf 1794255)) (node (lf 3162439) (lf 7453376403172240179226) (lf 3162439) (lf 3162439))) (node (node (lf 98967590600836) (lf 123159664394326) (lf 98967590600836) (lf 98967590600836)) (node (lf 5973352457) (lf 8634058110177997701172) (lf 5973352457) (lf 5973352457)) (node (lf 66527500738601) (lf 5903588682303826657288) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391859) (lf 7305793455477668479024) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 7674755369545411149892) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 16643981412) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 7822284278442500816950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13355992207350703931434) (lf 7969669054559328321544) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 112710479126669) (lf 1116987274648551468) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433771) (lf 9150620974244193681436) (lf 1433771) (lf 1433771)) (node (lf 1080978823360118928) (lf 954865382295502906) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2007253) (lf 666609718046916620) (lf 2007253) (lf 2007253))) (node (node (lf 46732801187861) (lf 1117021359777448042) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362526761) (lf 9150395803058917769260) (lf 4362526761) (lf 4362526761)) (node (lf 6510288981) (lf 1008918473428697164) (lf 6510288981) (lf 6510288981)) (node (lf 3244321) (lf 8560199058696801173524) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 119858981978166) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5704884293) (lf 6863008549512073887796) (lf 5704884293) (lf 5704884293)) (node (lf 6913040483) (lf 1103492968776024076) (lf 6913040483) (lf 6913040483)) (node (lf 3424597) (lf 891800694532128800) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7158066364012550996100) (lf 13691347020) (lf 1044949470142070864) (lf 7158066364012550996100)) (node (lf 15637749897) (lf 8264916049926136627228) (lf 15637749897) (lf 15637749897)) (node (lf 130305886871749) (lf 7896161326730020814902) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856929895) (lf 7231871349203642138632) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 81605370723245044590002182) (lf 1080963975456096310) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 8264961092519480180776) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 8855491099955487916090) (lf 14430134419) (lf 14430134419)) (node (lf 1007707) (lf 7674566187574735667212) (lf 1007707) (lf 1007707))) (node (node (lf 10256632915856606773254) (lf 131951865233436) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 94905178115550791936065562) (lf 837764095402262572) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547387064394) (lf 9150593983432754987092) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3457325) (lf 7674638250666331865110) (lf 3457325) (lf 3457325))) (node (node (lf 105563922071696) (lf 131953878499386) (lf 105563922071696) (lf 105563922071696)) (node (lf 56630687948871) (lf 837768493448773684) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 936836691678330912) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473761) (lf 7453367402570055188518) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221666949) (lf 16107233392) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 7084369465202851627036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 8634058111277509328950) (lf 5436465227) (lf 5436465227)) (node (lf 132507057856721) (lf 8560081958509419560968) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214731785) (lf 1080976070084001868) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 8265060171711282511912) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 8855392024062220468288) (lf 121510599237781) (lf 121510599237781)) (node (lf 3383707) (lf 7969903243938975268876) (lf 3383707) (lf 3383707))) (node (node (lf 85231410240267290920763402) (lf 136350717116456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953542831) (lf 7896125292435443646508) (lf 12953542831) (lf 12953542831)) (node (lf 15101304989) (lf 9150666042126304673878) (lf 15101304989) (lf 15101304989)) (node (lf 3309881) (lf 1044917584304865302) (lf 3309881) (lf 3309881))) (node (node (lf 11611218083) (lf 128656551526476) (lf 11611218083) (lf 11611218083)) (node (lf 7047094343) (lf 9150503893848021368884) (lf 7047094343) (lf 7047094343)) (node (lf 66527500755045) (lf 1044942873944719428) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457387) (lf 7453367404769078444074) (lf 3457387) (lf 3457387)))) (node (node (node (lf 92368641532036) (lf 963862688562855976) (lf 92368641532036) (lf 92368641532036)) (node (lf 11879686285) (lf 8043645193033766928412) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192783) (lf 9150666024534118629430) (lf 62128917192783) (lf 62128917192783)) (node (lf 1007715) (lf 8560226073697495678984) (lf 1007715) (lf 1007715))) (node (node (lf 7674638256168252833928) (lf 1053962168901124186) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094074901) (lf 8855473075661373751336) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748119) (lf 8855446067257749012544) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326223) (lf 7305631310497920057364) (lf 3326223) (lf 3326223))) (node (node (lf 10478020867438799962132) (lf 105565196386356) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1597507) (lf 8265123224305089069100) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1080990361923141732) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 8560199061995336056858) (lf 3342663) (lf 3342663))) (node (node (lf 88859811120685952419553286) (lf 131955757547606) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12101532535098593280008) (lf 1053941275965554740) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7584161833) (lf 7453115184498247565320) (lf 7584161833) (lf 7584161833)) (node (lf 3252619) (lf 8560172052492199690288) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 11275427880) (lf 8560226106682844512324) (lf 1335429)) (node (lf 3288670217) (lf 131957099724906) (lf 3288670217) (lf 3288670217)) (node (lf 1679437) (lf 864791190724673590) (lf 1679437) (lf 1679437)) (node (lf 129758144512202) (lf 6125012661583527231496) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 6346382602072256233604) (lf 837768495797583924) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695672361) (lf 6862963506918730334248) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 981886980059775034) (lf 1728595) (lf 1728595)) (node (lf 8121147447) (lf 7674521151578461880332) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 94568469331996) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120705077) (lf 7822239236948668891180) (lf 8120705077) (lf 8120705077)) (node (lf 123709622509781) (lf 9150639015030982262860) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211559) (lf 5903651740395191353366) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 128655075131446) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 7896026217641687826484) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772475619) (lf 1103492969312894996) (lf 15772475619) (lf 15772475619)) (node (lf 3359063) (lf 909815093041643552) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 14362435670) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 8855211860285916020764) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724033677) (lf 8486457137089800208438) (lf 114912724033677) (lf 114912724033677)) (node (lf 13503521126143666798638) (lf 7969741112153366380552) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695889) (lf 1080966174479351866) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 7822257249148155150376) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 7896125303430559924288) (lf 1744981) (lf 1744981)) (node (lf 2007277) (lf 7674593209172499939340) (lf 2007277) (lf 2007277))) (node (node (lf 84023517546408279781031942) (lf 100066832859176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816283967642) (lf 9150422824656682041388) (lf 102816283967642) (lf 102816283967642)) (node (lf 14832853195) (lf 9150621005030519259220) (lf 14832853195) (lf 14832853195)) (node (lf 3244337) (lf 7969876227838769135638) (lf 3244337) (lf 3244337))) (node (node (lf 123158188531856) (lf 117660629778496) (lf 123158188531856) (lf 123158188531856)) (node (lf 127008023044291) (lf 7527136372163099492404) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214755541699262988326) (lf 891803993939427366) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375461) (lf 7674737338654227218470) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 774704907143184412) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 8633895967397272535068) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8486511180285328752694) (lf 7449731147) (lf 7449731147)) (node (lf 132506990739664) (lf 7969876220142187741192) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 5436088337) (lf 1008922874092453972) (lf 5436088337) (lf 5436088337)) (node (lf 12282405043) (lf 8043735271623384268840) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834406036) (lf 963875880085143616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 8560262104693537964044) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 105564659515436) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581231) (lf 9150503889449974857772) (lf 1581231) (lf 1581231)) (node (lf 8265136760400524181660) (lf 8855446081551400173658) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3473723) (lf 7453205266386399789082) (lf 3473723) (lf 3473723))) (node (node (lf 11611218053) (lf 119860995244116) (lf 11611218053) (lf 11611218053)) (node (lf 7047012361) (lf 8634031088580233429044) (lf 7047012361) (lf 7047012361)) (node (lf 7584161895) (lf 1103509465611436106) (lf 7584161895) (lf 7584161895)) (node (lf 3342703) (lf 7674737340853250474026) (lf 3342703) (lf 3342703)))) (node (node (node (lf 352267) (lf 1080956278874701864) (lf 352267) (lf 352267)) (node (lf 1062946280693907596) (lf 8855301932278463594524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843418129) (lf 8265006138411358617658) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 5534689831825006821388) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812127763) (lf 1053965467436007520) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 6715425585324827770924) (lf 1499191) (lf 1499191)) (node (lf 14430134471) (lf 1080969471202197568) (lf 14430134471) (lf 14430134471)) (node (lf 3211543) (lf 7453232284685629177876) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397525) (lf 119858847760436) (lf 88521223397525) (lf 88521223397525)) (node (lf 13356277955) (lf 9150566939844758159404) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401054597152) (lf 1117024657037197412) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195211) (lf 7305658338692754096160) (lf 3195211) (lf 3195211))) (node (node (lf 127005338443943) (lf 126458467762266) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291179273090748661770) (lf 8855491096656953032756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915945) (lf 5903624711100845686792) (lf 136904835915945) (lf 136904835915945)) (node (lf 3449251) (lf 891809490625151024) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 12080734260) (lf 7969903275824812474438) (lf 1335431)) (node (lf 11879653543) (lf 6641584557038233780252) (lf 11879653543) (lf 11879653543)) (node (lf 44535388872717) (lf 9150449851752004452406) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207784521898) (lf 7231844327605877866504) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 7527046286980775231620) (lf 954862086109429812) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494649641645491191848) (lf 8264916056523206393896) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 6107619411) (lf 1008908577824047162) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 105563585773596) (lf 117108525670533) (lf 117108525670533)) (node (lf 11511308769138041061416) (lf 819749696892747820) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 1117015867454570708) (lf 8486466160781729382484) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326247) (lf 6494001593950499291158) (lf 3326247) (lf 3326247))) (node (node (lf 10625612834976808796176) (lf 112162668904506) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 112163408068740) (lf 8633895980591412068404) (lf 112163408068740) (lf 112163408068740)) (node (lf 15772442787) (lf 936831193717538838) (lf 15772442787) (lf 15772442787)) (node (lf 3391835) (lf 8560054953404329705510) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 15033524320) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 7084360458003596869660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 8265105215404137693238) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913489) (lf 7674611221371986198536) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695879) (lf 105562445217856) (lf 1695879) (lf 1695879)) (node (lf 132503030800529) (lf 7822284270745919422504) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308434414017740820) (lf 8633995066380284166208) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3187075) (lf 7453277316283856453644) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 116559507521576) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 8043645201829859950636) (lf 4094124061) (lf 4094124061)) (node (lf 14698504347) (lf 8634058128869695373398) (lf 14698504347) (lf 14698504347)) (node (lf 3424565) (lf 7674755344256643710998) (lf 3424565) (lf 3424565))) (node (node (lf 1400995) (lf 126456722931776) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 8265006135112823734324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 127008828350631) (lf 936839989810561062) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 8560199068592405823526) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1368199) (lf 954848892238331932) (lf 1368199) (lf 1368199)) (node (lf 33538393350157) (lf 7822257242551085383708) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712335) (lf 1035927976699265078) (lf 1712335) (lf 1712335)) (node (lf 1085497268139327664) (lf 7674737322161552801800) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456909) (lf 1080980468130512980) (lf 11879456909) (lf 11879456909)) (node (lf 12550856883) (lf 8043744278822639026216) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 8265123235300205346880) (lf 1761367) (lf 1761367)) (node (lf 3244301) (lf 6272586620770541846548) (lf 3244301) (lf 3244301))) (node (node (lf 981886983818403978) (lf 119858310889516) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105565600006318) (lf 8486457131592242069548) (lf 105565600006318) (lf 105565600006318)) (node (lf 1843415) (lf 9150666044325327929434) (lf 1843415) (lf 1843415)) (node (lf 3375425) (lf 7674593216869081333786) (lf 3375425) (lf 3375425))) (node (node (lf 98967590600866) (lf 128657088397396) (lf 98967590600866) (lf 98967590600866)) (node (lf 7047159877) (lf 8486466143189543338036) (lf 7047159877) (lf 7047159877)) (node (lf 66528037642341) (lf 1044953869060997208) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457393) (lf 8560199070791429079082) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1400971) (lf 864785695515344940) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 8855392004271011168284) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 8855301948771138011194) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 128652189450340) (lf 14161191059) (lf 14161191059)) (node (lf 7986405399) (lf 7822230229749414133804) (lf 7986405399) (lf 7986405399)) (node (lf 972895731106496662) (lf 9150639008433912496192) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162395) (lf 7305793440084505690132) (lf 3162395) (lf 3162395))) (node (node (lf 121506572230805) (lf 128654940913716) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624729795) (lf 9150593961442522431532) (lf 13624729795) (lf 13624729795)) (node (lf 15101272225) (lf 1103492968507588616) (lf 15101272225) (lf 15101272225)) (node (lf 3375437) (lf 7305793446681575456800) (lf 3375437) (lf 3375437))) (node (node (lf 6715398561535624495238) (lf 15033204832) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120410416455883) (lf 7822257256844736544822) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033582760) (lf 7674512142180183867400) (lf 131957033582760) (lf 131957033582760)) (node (lf 3219847) (lf 909823889134665776) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p39359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fc27f51ad82ca06ba8d5c257053946a62688126a27344e405751a7850244423b4c7690eef1ffc3bb51a580fe0a1c06144118102104215cc2b90185468e07481b0a34313cc183513b815e44ec0984415810210528cfc05f0512030a8cdd19b0829467636a8724a337008406146ef8dde02ba8ccc0530261465e37280aea32b444c0f647e7900a1f9c33b519381a204ba8c8c6550595447e36a87368e3b033c106827d025f014c09787a70e3a07ac0058005223d04be02986d90dfa04ba89cd13903dd463e137918d8caa0b1a8c5c7a70e5146260608492a30f0174279813c8edf1d743b746e78dce02ba8b7d16f033d461624f8530a147017c851423d80ee08f23a9c8050ea5460e3e98726a3031ca43d386e2a2c3037c13782c2a20b01ec06f826f22c11b363668792a1470a2488247f5892a15ca3cfc8050f3d1e363fb87f48ddb1bb4057475f900a1e32390c72121460a723a8c75f0ea145fe884836ca2fb00fc8bdc0db2101442606e9108a2f30cb4367c6cf0ea145de021806aa2eb0104035517381b6455a895c23f015e44ac39151718ffa1c82858c04321611c663f78718a2df1c3c36ac7ef0da944be02b820d225d45b602a80af227604da399c733054545ae06c80aea2d3203c3a8516781d616240db42a18e46450c15046dd8ffe1b728b2d10d0541415e33b86b520ae1f9288dc67722361eda8b1d0910b49201e40386b4a2c3012404b515f80ee015c0dd914f047e1c5c8aec7ff0e4544e689c8718a2b706ac1b6515980ae453a8abc07b007e025a8aac03f0082063a8a9c6e9015d1dae3f7876aa2a31c743d3876ca29f06ec0f6406780ba019a8a6c0c52233016c88c514b80aa00cc063910aa2930104841473980aa1ce2097c063000604ba8a3c04320dd4516043829d0dba450e3ff8734a2830104071806ea27f020422d80c28e731ce4057513d8fde1be2887c0d506ce443a89dc6f922731fbc37447398dd6426c09746c78d8e1ce2884c07b0302442289bc7470deb1ff437a510b80c602bc88586d0a26b1f4c38150a5a14a0a72899c20903fe0bdc0975131832e04ba897c03500c544b63fe871480cb016c03247018ffe1c023b3c7fd0ecd44ae3ff86e68d7f1afc38581a0a25301dc13d836701aa448a893c05704160d9c0f5819f0e2a1ff43855125889a448e0cf80af22161c2a0afc07d02bd448607c813a8df71bec3e9871aa23f04bc031911d8dea1ff436846f18ffe1bc288dc80f0fc9079e03f81e6a23300fc033508b8102422a88bc055025d4456363871c8f9720143e551138e3a02bc36386ec83cf0a3c12841df83be005c0f3416380fa058a888c1bb03d5058e0808162a21f0a74886c0af0e66442e3fe86e4a213011c04b510780be0a44882c1bd03fd01ae02d806a8fbf017c14881bd04011b2e36587dea207119c22050bd80fa058a354c51508f217ac85e41c98d1e146435441c7838e072434146cd8d9a1fea880c68f0d7543fe23c8570a1fb023c22550fb811e15541c5844aa1f31a4c2ec86a2a1ef05240b750f58d461a14879c6c90fe51cf6402873c90071a4440150f181d606d2367c6cf1003200435a508fa1da15c2273c6990756139a401c2d705e915d635a8575211e200a877c57321db1eac364c6c910061ad2352c68d0d4943ae0e0802e8ebf1b3c3af50e98ae61a2424c87ad0f1e12f2873c68d0946146409084d6a1cb15c4871c78d211f20143d5473f8d6a423c39f50e18a8e1aea3f4c7e90ced437e243865a8f1f1fdc3c750dd820e1a0a86dc68d0be61a9a86cc78b0f3b203c3ce46a58be61a9286bc149146143560d5858aa1a714c433b87a10fee1fa2868c4e70f161e5e4078796a19f432434150cd8fee1cfa865c2c1055e030a864c02900561682863c555011e06a40c650c58cf2417a861c28f04994306146824ea17f188c2a38407088142f63518571092b1fd43fb87ac8917122c05b8494a1771a242828499097542e600a802b073942de19b90b580fe06fc147824ea167152c0d850b180b608bc03550af8a9a06c2856c2f301fa0492836c37f20d942ae040846106fe1052854d0a91cda0f3c73050a9a13a39bc1e98e5ea14f0a84852c71521471ff439950a188ca13f42b5509f816e06c284ec3e5079a398a84dc7d30df542661de90978b721a0a84ac0bb017e00ba849c6870b52424635a87bb211f1fdc40341c18382070c341508d80c211841dd508b88c61052844c0e3035d421e07f84b4a10b1534223508381c6420602d8066a0ff03e4093507d8a9a112a83dc62b0d751aae34686aaa0f31a3435450778b0241d622f8492a0e71aa4302507180b603941158068a0df016c1178068a0db0204230840ca0d7161c35d506381020de4831506988ba419e03083770779419602d80e700cd418e214845b0819418622e83baa0bf155435d505d8d5e0fcc82dc52f20b31ad43ce9057901e200282ac1c50499414e3f987b9900a1ee2828c2610d6a1cbc3f08808a09f18ac826c54d0d75412e35783f30a694126084815ca08f19f42e04a7794ee0ce41a28a6694ef29dc19f8c7ea08b0d141a58b48946f29dc1a18a36a087129c254802ea0830a64326503f8d620b5419c832aa07b1abc24f852ea07714242389032a073143428a8cd4987f143428a8c3ea06f0a6413046a38d0a1a8a81ac47308f23442819c3ab07d9) (ReplayFast.packedGroup 6 0x36e44049195041242b6071806c90133ad4065825b10123bdc0b58039010e1b7c36a91cd00c638ca404ceb5229238cc01980cb04b636ec13d91e706c247b405880b301d63eec4048f2101f204f48f580f9009a42b40d9907f0946152c28b81c10d0613541be802e9013065c40491ef88a63f028f6c033035e47ae0b291e9810e427436f51e78066032c12d827b053a478684e8736a3b703ac0d84db99b72082410b912f1c65465610b8e329b7336e48ca51d5a3321aea8e7c37d06f61a0a8ccc04904ea10fc04d505b84ea1aea6dcd1991dee012406e8dbb235a05940c286f91c66034401a8db900c63c8436c83030d8e0bd482d91c98d76471e0248275236e026c31189650532270282dcdbb04f6416c01481c109f204f28dbc04904ea026c3138623142d46666dd8714a23b018c88e9130a32b45f4719821722fa38cc6dd9195006a034403186d90d8e1b4c37880f5009203746dd827b235a059408882eb1b723c8409d81410052416c8cbc55f036d416e0248361053a36f612b81e49b7300d406880630da61bc407a811105de044c36890a50dea36f46dc81970262054424c905aa32b1c5477b515f8f6215c28a5d1150db2018a8a2c0eb091944e63c387eca24f010c84050b38926473c2474715808e1c52857c0d1041a370c8e880631df600c438a50a985d6472284ec6d500c51ba602f86e88dcb015c372509981aa449a250c27b0941411600c91c6a06f01cc8a24a3780ae4652407c05722712036030909890170104840480980e6452a402c5cb21511ffe2aa90ae8ffb154c859406980c201a23fbc061236d1fbe0ca91988e3b065438e47e98502457a3f0c3e72139018e02980628c1f1ab4307460d8d5a1832305c6ad0c1514ce35785328a5f1abc29745a78d0e169a0a7c075029d07ae02b81ea847f01dc11f415180ea0542043c073010d0fde03c83f6876301641d841f180ae07c20f6c05703d907be02b81ee826f015409b413180aa04c2099c055026504d602a813487eb01e41fa43f980f20fe2044c07301111f5e23a842085e31a2c17844c18d12130225fc689097d12f634484bc848301dc12043fb80f20fea195c6b1065514d635785348a631abc298432f8d620cba196c6b1065912ee34484ba82a701d40a947d5a08a28da3e9c343206d16a634385a88b471a1c2d145a58d0e16923ddc7f70fd11e663fb87988f671fdc3dd4781900a1e02396c8050e591c1640287048d871fbc361474b8fde1d2a379c7ef0de51d963fe91968d7b1ff435e47638eca1d8a3adc7650eb51d163b287448e631d9439847098eca1c223d8c7b30f611e963d987a48f371ecc3cd47938f661e4a3c3c7b30f0d1dd63d987748e0f1ecc38347cf8fc21f3a3e3c7e10f8d1e163f087848ee71f843b947bd8fc21ef2362c80f0d891f2640787c88f87203c3e1475d8eba1f5a3d3c7a70fa91d3e3d3874e8e9b1f4c3a647118fa61c42360c7ff0d811ad640686b48fdb202c35a47eb90121ad233bc7ed0ced1f963f586768d8b1f9433b400f8d8a003a361c6c3001d1b06360800e8d7b1af4007516f819e014c8b751a780a6064c068820d006a059c8b7518580ae469a898c0f700aa44c28a7c19323b544be06d803f00c944463579184a1cf154c87350c180fe4302861c07f218542b602690aca0df0144837506180c2418283bc0eb20ed1036040840c813f01ec04f409b80f6026a0ffc05f03fd103e040840e88270204209420780be081a101c05f0405080602f8200840b017c102425580fe0952126c07f0499093e03f824e84a301fc128505580fe4152129c07f04a5135e34784d6877b01841de414180ba0502036c05b00d9026603d8098812f01ec04b409d80f6027209fc05d027d04f602e813c89bb1a3c26e44d98d1e136226ac68f09a9136e34784da85eb1a4417a46a78d1a1a9a824c07d2091057603e815c82b701f40ad416180fa05821dfc061077d0f0603083c0877701841dd508d86fe4232841c0e7228d1c8602290828e2b06048d646ff88761aea250c721047d0d9610680d5032606ec03a827d00ae03d40b391d5006a44bc1b286d10ffa1af437f8715001e476c0a8914f22221654250832923c147962aa818aa3c7044c24ec49d20ad478634d9056a2df45bc03151df9d9e13d476451dd9bfa05ac6f7512180ba44828edc07501ea059c0a751d98b3a00ba8ebc437091d4756068816722de44ba8e9c6230d751cbe3f0872ea3a3034489751cf887641aa8d6c0dd00f6026404b904f036104ee02e813a8e531ca40b481671d0d1ca6756816b1de11c8e11f87230e521ffc3d387350dc60a7404383612359450e8a18722a39b010c84151cb8c5611028e4c29d0546095c2ea8fdf045e07728abc07701b61c3c392819f047e059412b9156a38f00b40f251938afe06c21e1c0610785460e10691928e07460c381516b841645aa8e2c19723870bf4097516b842239223bec75d0ef942963fe86fe8dcb444411c90a48d7f035403c916b0ade1afc37251c180fa46ca8dfc02b002a0e828dec0e500c941c60219070a37706f40f051b988ca1722375c04320c902be37580aea2d7113c8b551b781da117406151b58932415a8d9c0ed2363117c0614069846201a2899c6550bfd1be601f908280df0114118806e8dd3014c05780530dca1ba43fe87ef0da21be48998062a35f)) (q (ReplayFast.packedGroup 6 0x35413e80572252067c38787130e321b1c8ac82a30c6239aa90dc2fd2261460601980c723014866169832aa42f096c8c048099eba20247ce521589fa0eea909c0e1050206ec02b8031006e3fa421b809b04ae08fc3f4915d0b561b9c83483a91fe1483601a819300ea4832908c45d091942ce06e90b2a41f193c35d520d81a60a0402b80630da236a43b2520181c2061c21c8098a3fb1b4436b86d90eca45ec38886c706c248028f2c36122f61b422d7c0b70b5e0f4478391e386ee13c41dd51df86ee0e728e4c02d073d471e0e081e0a36f1a3435d50a784fa16b432090a703d936a62298ffe88a3045c0e8802e86533c2c2298f10801f2024105800e8543095c04d400f901206ec13d800f01a20ca41508da91d590a86194800f10120a8405a80eb01a206ec13d845123521b44896917103d608fc17b825b22421b0a8d4c06300661b0c766919d81f20f9c1e891df027911460dd827b0e061b44896917b03d60bdc228517b837644b48b88f9383d609046d6c2f7064e0d7a381c0d123a2018c0198e8685430ca400788090e060a826d4c25b00664672381c1bb0e06363c068804d0d86448407c830305ee04f48c291150db2018c01b8ec3239e36a476784d1074136a66c783eb07ce0f547688ecd1d92117427d880c875b16ac1b7844d075a3b24391c4fd07850a86194800f101206ec3818e8705420bdc8c291150db24742150c00f06520a82381c0d104f601dc12d80330e450a864048451036e0a840d7445181a206ec03b83610942095c12d86c302760054904432988a2003c0688809065247b478e8da901c23e4407c804902760bdc8c291150db2018c381803707ce023c7c091a91f2536a68f68f1d01f2034413d8d9b80ba01246d5807b037604ec09e82f70606461438b911522ba1b6411f806304ae00dc04d8f81086e473c7c8802f07ce0f440e08f9309da3e22381c063006e0f9c7c08f9309a20e922cac14f0e060902194c451001e01246d68da901a220240dd805704f601dc77880f523a200d436886d3225a45c435e86f103d6456411f82410b2a1a6c12b82590652366c8f14db99b72025a8a6c13b227b00a40f24d9b82ca051404b876501c21cd67c884531f2d11460078451101118de0e081e4893b10dc785445181ba012422882572212025c0c2849d222a1b648e885af1b2e475224ec04901ba114412b809702ca442412c849c8b5f03448e88063006e3c0224ec1bb04f607ac17c91590d360bdc8f6805700ee16bc36886d322e21bc412086b1075e3b6c6cd80f5006a1af40898595093916be8e883af1db5114606881bb04f647f411f83610e4a1b5406e91c7035e06040db854f23a2365c35d43afa41204ea06dc5af08a228da007c809001e031406580db1bde010c03386c281b7003c06280db2232388a06dc0d9018a45346bf8e650092036c12b80970136061437f40db9012453406c8e65018a06ec13d823f22ba1cd406d429f8c6e39aa06dc0491afe46b406d818506c20a7c35d8275241d036e8e3906b036d00f621d809a80770314840400f901206ec13d803d001e3ab412d823f0e4a462c38c86e303d60bdc01d91ed22423c7201dcead0e52036c778400f8376015c13d8077239a37bc12d87e9047e16ac392918b227a1c6437181eb05ee41bc8908e0b032e03dc09886ed09be0ebc2268e5d07860dbc1bb800f0076394a837cdef23ba036c6fe4f958ec61ad274ac71b0e9a0c72361d1ed1d290a862a7818e81b700e4043403d901200f402380db22f6388a06dc1bb00ee0374884818104ae12841b081ae807b20240dd91b71c46036c01f803d23ca09ec150823e807b00fc06d91491de206ec07a803f01b6015c13d807704ae09d43f4823f09421c948c586f30e3207ac8e486c30dda02640cb816503163c742a7854921423e2418485af02223e5401e906f1f011b0e07a8dab23921bb40cb8f1d0d7615342a3843d21423e047c4803d06e21b0a8e4c6311f2d46de40480dd0df237f407a8049241a095c04b8185239235fc06e91b70d7547266fe804901ba03d49068257012e06148e4920f8092037404b8185013635fc0d586bb0876188c7328479140548366bf80dd037609ec03b823f09421c941b086f30e3207ac184920d02ca0614088803d23aa394a906c0491afe03740da80970132153482d51c99afe03748e4520ba122169a904c02902060bd40f252079b3a1bfc79f51ed85fa46568c286fb2261202640491ed232948163cd8676a3ff1e7429751f58dea44c28f6c21921623efa8f5c0f703261b7c36d86e1227a42943889117029e067c17b832723af0d841af480990123de406a91ed1c6647ac06a819306ce01248fd8ef723fa095c8ff80371f5e475c0b2809701c247d47dd52038da21b5c36c87650e221b1c900c1a308de0a8a8ebc36700a6035413d9129033e113438986c7054618f402491f523ad47fe02980d504f601dc031916f0da21b5c36c81650eca1c44363809703460a8c070846f1f7547f613d8077053a128439b8005213947ee0c98167006a45ba8fcc377073d47de21b809aa3eb0f9c1e88fbd1f6a47ce26891f186ee0e828ebcfbb01c2475a8cec23f233a018a8f6c8091ef203548be91eb9d6a05a41b3903784b609ec03b9037000a12828f3c62504ed46060439181047d479612b9149a2e636e68f2809a9013) (q (ReplayFast.packedGroup 6 0x33c0c9805300ea45bc03183610da21b5437a90a51b1a3c8407b91311b5a053a6c6c05d0186113437d91529013154435d473782ca4412394c00f1b760a861b5828b01be4414024826f05411c8e1b581ae8e2b0a2c8d94713807e0a2c072822b220a1c3e13782c701361c0e313905e8e03165c30e46ffa0e2003a37dc2831f810d9626f813c8543026c164818503d7189c35d40db8eba1c7a007c00f1ec601d47e68fa50502015c06d8e4922d647b479683651efa064c06781eb1d7e00cc0b4806322de1b4436986d706c21d9436e871122f6113404481a1016a105c2b6846b091a3fe20f5c0cf032601d4140805705423fc40f587650da2018c90983d11ff10a86067819300ea0a0402b86fb1ff2484c03186d105421d9237dc0cf032601d41408057241a36a477e86ed01f244548c282f707ce04fc27a8ffa871b03e409f43659f9a47b4796828106ca029c06980c71ff23afc7ff838d1fe21be62d891590e3e1d7431d438d9ffe3f341408dc708ba0e342d591590e3e1d7431a863d21650e3622e906907823fa427a83e11ff50d960dd807500ae0d9475f803300c61b44369912d0dba1bc48c282f722423bf407a816b0d7a044c044836f096e105c1c68fe90de701441ce43658de616ac1b28fff0b623fc2379c2810fd2456412b911522121b6477e8323806a018a150c281015a484c03183650da216ac896915881b7036c104917681b7003c8e68f7d1f9a036c06280c922323afa0f5c4591ffd036e7d28f6323da3cb47be8193037601d41408043210202dc0738ff900d608bc7fe81eb01b63fc20f5c4fd027a00ac1dd41a58dba1c32033d1cf0741003e404800f04163d840338f7b03260d9c0d28e3d03d63aec12fc03302d245ba0f5c27d041603540c98367238a3c9c8d38efb04be3f6c02481ea84bf03e41f391871fb907ae06a80e103d605940cf916f0e2600dc3638fcf053a10dc15041eb81c2025c04c8257086e0a747e78737006e42720d2cf7b06ce3d840c980d5041609f40f5804302d2067c38787130e321d2c36381a5213207bc191831d037242a20d2cf611ef6035413e820b06ce069490d8f27032605a40cf870d0e021c4c363829d04be0bdc17c8f611ef605a40c98dc11b8a04ec078814f08df1b3c19541eba2fa3aea0d2c19301aa1bf437a86c70e160a740cf825702ca05a48b98eba80cf2024007820b1ec209f40f580c501b2032c0688fdb1d7638f401f8067034a0ca20f5c809001e3d848e6846f03d63aea236c377077507ae1058e3d04fa471479381eb002a1be20f5c20b1c7a00cc03186d30de21b74368912d04fa4714793846d03d606e400586f31df603e437cc13d230e13f47ee83d51fa91bce71e803302d6044404382eb1b7911b671e803300c61b6436386d30de20bdc09d912101e23bec0b5846d022111be00788091ec2473423746df86061a0a318c4650e45128613e85ad0c8218d2237c27d041638f48e28f2700923f846e190af0e2a46b436886d30db23bec0b2912d0de21b1c07a8035022211b40f785ab0b623f541b2c46506c911b617582f7061246ac8a643af810e044437986de86530bf489886fb03dd06968418fe10b5a3f7a033c0671e4d003e40481bb04fa069412d823f0e4a1c6436a80cb010601dc007820b094246141b0836705ee0bf47ab8f1922423b9438180391c36485c0b29088801f20240dd827d034a096c11f87270e22032c007819302d20d9c0cf41a590120ca41058ea1037601dc1d780d506ce128412b804908da065478c917d1c3611bc31880e11ed63b4c0d246319b4a025c04d8165030e069437f8f6a834b03e409d918705ee3db48c2856f0e361c440d2446f841606ec06a807706ce128412b827d1dca474436c86c7054611bc0708f6b0c863dc2237c049033236e2236c0d504160d9c02481bb00ee128412b86311c3611bc772846d016a03847b58f0b07ce018c7b6803707a23d948f98f6688df035413e8057006a47448b786d10dae1b640b287650e221b1c04b81a3054603842378f6a8c63082c0dd80d500ee0d9c250825704fa015c8b9915702ca1c64894819f22b21c4c36382a30c623dc21d7c3291d4236947ab871506523a847ab880904161be470d8049037609f477291d10da244b48b89185047e0bdc17e8257075e3c621b2c4fd07810ca6404800f0652082c1b38d911b1a064c36187291bde0d94743804d1b923b4e0b2921e8e53082c3618367032606640218dc902ca487c3944dc9841603541b3827d00ae44a40cf870f0e261c643639159054618c47694329801e20248be921d041a064c06a81bb00ee0ca40238f0d06ce128412b846d016a02dc0708dc907ce3c2c031803707a23ccc07c91872022407c1bb92149e673ccc79d91f31e8137261b3820d037609f479f80f90276487c17b8165213111b61b38047041a035413e8057012e026c0b281872252067c8b7844d0e1e1c4c01b87190d8e456415183a90b5611b480e84370876372435d501da01e419c80e4f0d841a47b2785c0d500ee09f402b91fc8b5f11941dd4329841a064c06a81bb00ee09f402b8367234e128412b80490652038478583e71e1a480c2d7432986ce025c04d8165225245bc1948037086e3c0290ec20b06ce01240c991ed1c1648740b281671bfa487e07c813b024a0bdc1758e959d2a461290ec3670416) (ReplayFast.packedGroup 6 0x5948828ebb02d21c3c7bd411184223d8414980f5006a018c36886d3214a1b74378814b0222044c17782ed05423aec04382610e5645a43ce832b02a6126c29742a19ec2084401a80630da21bd490d8f270daa0a2c03a8dc300ae01ec06f82a102a23dec2268193075b454c1428fe0829705940b591051d75051e06d800f20e238f206dc089001e036c0a3814b1d4208441d6463181da46421d6c0331b4e368c14081bb00c61b448969171230a090411f833d05870b548bc414b8422037c0a38da502961b440318037006a44147b28d8d1dc9052e06f807b05160a04896918522b20bf478c815108ca3dc42d88f66828f08440a38193050206ec03b805705860eb43948ead0066018c368912d22e2456412085ab02961af41b78f970b6218c47c443ad85860a2c14080e906d645ec3688063006600d43618d8f1d0e0174724871523510b0e0a38197051601ec161836b093a017438a83a9075a458224ecd9d05410eb61f482a1045a375a1d4cdd505410b0e06f807b03260a2c394805d02a21c542328f9107a23e220a3c211093a0a2c31982c301da1b6c0a38033006a3b348ce8e86828f06ec14083a9048201dc02b80630da21b5c896876522f61c448ac83610e6a097c0cf8147075a1af236dc2810d861bdc019825f23ca018a161c1bb05020ea411f8257051601dc02b86db0da244b43b29185089a0bdc16181510e17008c09d42c38502095c36d86d1225a456436186f704be0d84161822d23da3d0c2d68f448db7018c0188037006600d476186c31b1e3a1c36d8ed1045a0b1c0f08651005a0e84371c4d30d751b6e1eb83eb07d23b247678ecd06ee13d48304633893a0a2c14080e906d645ec36d86d1089a018c01986c31b1e39240a8449d8dc60844145807b01be0a0402b8077093a1b443b2844d02a206ec8b8823f04ae090419386d70e2244b437a918505ee1bdc38586331b791c2e14580df008e025c0b291d7033d1bde8e28f1c893b084406f828b00c600c401b8035093a4414137809b058e155431386bb0d22077a24ec0df05164414137822d02ca026c2aa849d0dee404c6eb91d48def01ec14083e90dee017407c87371b351bde14091c5240d12767878f0107d21272371c28b05020dac37b86d10dc645ea37bc36b05161b8c0318035054244140c08d968dc708248b043a9850201dc02b872522ba1b5438c86e700c64564226803700660ea42d58ec320ce3b22319c0f523f600d40b380630da21b4c89686f1230a0c2408844698c46187206dc089001e036c0a7d0711c35036e1458281037601dc02b80db01ca037c07480ed1bde388c7328169032618cc1048469029e1b9c376915d0f4e08fc12b82c5053f18f414f446981ca03b473280e91c460a0403b805706c211a2319c1930c660d840a786da8c67064c140807700ae11a60cf870b0eca053e2298e6a81b70a2c14081bb00ee015c83886f71c16017406d8e230326053c10482131cd211a46f781690c66067c1b082c30596095c32a823f1cd639948ae84530dcd18ce03b870d0e1645746e3876488d301ec8b0910501860d840b29124829f41c406d8e2303261bdc705805d0516053c6f781691b75053e0c98281037601dc02b807b0e6e030c234814e81b741c40dd82811afe0a2c1b58dc901b60824161825704e208fc35d918b0dc641bc0c181ae81b741c41b5828b01b639a411682c304e2186c4a540dba0e20a2c1b580db0c7a0b2412b87e90b5a39aa06dc2811cd616b431980db22b139261b5828b036e06bc426854f0d7609c431082c89b9335fc15046f785160a040dd807700ae065c90d91ed04261bdc84d82091cd245740578dc7847e095c16386551cd6114c7324dbda4363b6a6ddc73700460a2c14081bb0276213417b91850e2e1c6c8ae8711047e067c12b8361059236e6310861a9b2336ac3894737850201dc02b80c3089a1b6c1b091228e53064c0cb8f1c8df70dac0db805b051601ec370c56101851b6e14081bb00ee015c8a986ed0e32462c7c9446b86d60a2c14081bb032e03dc2ca832706be0bdc8ca913104121bdc161915d04ae08fa234c257089a44aa0d0c20900c9054602e80c2829f05948b980971c46011c0b38dfc81133e7437d800f1eba1bfc719814f1d6a1cdc7bc81930e5205440768fbb018e00cc02983dd07a23ebc7da805106ee36441cf86db082e02220a8cf9d001e3d7437f8e33029e3ad439480c70e6e3de40c9803300a601d40a886d10da61b5c3b286dd0e22113404481a1082e15b4235848d1f75054623481930e520a2c063803300a601d403182091f820b0c12b9181010e002c36d86e1214a1d94388815108b206842958fb50ada42848f58f2088d3064c39480c70066014c03a836122de067c3868711043a1b747df808908d21bec0574469882e11342348fbb01da19542474737801e1bfc0a787371d69194e32986ba9b5b09c435d47379eba38cc1b580e90e520a2c06380330e6e1b4c36e808704ae0b0c1168fbf07d23eec6d4c581036d364603a91ef0ec91cde063836b01d20a2c01981b701d236ec0318209058609c483586bb1f7616141f38fbc8e5305940b48f790e1f03a4391414f9b76003c06f814f04120a2c88280490e1d053e00780df00f61bfc7198f5d1f3a36ec3948f790e6e0a2c0a78037006a3ebc77b91051b1b46640c386ba829f)))) (q (q (ReplayFast.packedGroup 6 0x1a8a80fc1491075404e2ef85cf202540763428ffb1099404e7fe808100fe241c7ffc5970c3d3ff63108f7c9ff70b547a04fdd8c4e3f727fcc3a108911d063de87409fe301ec03f82b71f2d3f3e03d807d1f9d3fa62a585170e4d3f863428f409fbf1ad438481729e2f05b478b46cf84721b3a7eec08100f6120c2234fd58b22169276fc2391dbd23be47788669f9f153c0d5818c9f9b16447e0c5e30b493ef61f9852e9f77126c25e4fab810201f42a28faa9f6b204c40f810f10653ebe2c8823907e6183a3cac7450f29068603d8023002601f40d081889f5712942a04fa58066018a7cec07b00fa3d4476e816d1d3136863f586cb0c8d1b3e358807f00fa0cbc6d086ce9f2f18a413b4f9384720cbc3068f918f9e1d5a7c4c7eb1f031ef42d14f418d620cf47a04f799ef20c72325c7eb0d96192a477c14911dd3df6040807f0c353dee3588f409ef31d3c36c4f71a0e20db27b7c79309793db624984469ed7020403e8f6789561502366c6cd09793a8e0b681671d453d9605d80b109253d8e24d87138e26201a7b0cd9709753d7634286a30fe63d5e3dc86c90cde1692758c16b1d613d1614681c504013d0e14481bd043e0802566cad907222b327a0c23908dd3cee0e581cd0d053cce34181cd066d1da60de822304010fee22a837507621da41fd4f2d88ae0dd42d883b09e4f03dc7644f21866a056a217c54d085e1aea78ec0e901853c6632a845d091d3c4614382671e1f06fc1264e4f80563afc82181269c7338e472782111f5538e610c820b042e38e2786c5d920623f1c2d890269e1716442d34f0780a2019a780ced1018601f419b4efd883610647414efb8d961fe277bc61f0c461032778c0eb01ba3a22772c3e707ba3cda76dc04d02553b4e145835e9da301fc14780c29d9f42ac8368ecd8c461862709c1072179382e70986091c153b2602a913a9d8301440174ebf8b321a0a75ac09104ed08f613d829d228608f2756c643054539ae080813e9cbb13c4724c4650781369e2308da69c7b0cd4711c28f06bd386e19a90c29bfb09cc166c0df01350b1616680b50589375e2aa8095032137561b687150b15372652f834518e5371e28190e89b8b163c2d24dc38932140c25e4dc18f861eda6dec54b0d7536ee2a584d4825b03ec0ad4129825a005409447058e0a1eaa6d5c4a509a936a631086ba9b4f0dfc1de4da588e640526d1c7b30f990e96027839e87370e6c00c83a49b3b1fac365864c9b37038404d4d978f261fb26c8c545094a135a6c7c2d9066d36363af87b90b4619cc25d4d7f894a136a3f4c2d905e91db63c087aa8e6f0af432c473589461362394c7eb0f9e183a393c4a309ad1c9634886ba8e471eac2b847138f1e12f2387c2bd06d91c3638486b48dff047c26d42b985520ae237dc1a901851be615b836c8def091c30c46dd8eb21e9429946db90020b4c8b4832e8dab0adc32d46c385a60cba360c1bf049d1af623a84228c67117c24480c28c63164430745b58c4a1aea2cac49b0a69127602b876d0ed644548a9800703d911ae03d80dd01850eb62a38540875316d40d2c7c70fc9021e0cf81a5010d0bb6208841506f241f2150c0d3018e0344760429f81d646c212fc5970c2d08fe2a78190835f18ac22441858a7a41220a8c22d231901be072806e829f077c0f082db05e9052e16380c1091d051e2cf91d88227168434140db8aa24402044c5530d7500f614582c880770e0c1c08682801f003c06d80c500761bfc71e80cf01a6031c7bd8fdb1d76370c01e403b81b6003c01d80cf01a6031c0448f571ed63a8403d828b0fee3d9c1eb83cb07aa3dbc7b28f6d0caa10dc2c4848a807b441402481850079022606d803b018e034c06780c5001e02247568ecd06d636a2050c2112309022606d803b01a6033c062800f0112011c0a58dab02a23e42044c0db007602240078211051601ec06980cf0376028405280c500ae044c7788f9101ea00d43fb8f971f1216c48ac87e90e2e095c36083711f02012c8fb411380f6034c062836b075206bc0b2846b093a017438a4111a39e0e7201fc45d077900ee007814f01b60224007828b007e044401d8def019a03247328e2306d6051c01f8111007637bc0648e2306d60a2c0dd91ed1c16448417b91850e32044a0d0c12b0aa6063201dc0410075054e25184d4822300fc0888d7f008e03140a58e2301ae39940a8d201007b1aec139803c82970604391403f851606ec05180a5007e41c46fe91dd1bde03d406680c90b2a3994711832706d60d7c17b81130e3246140a3c209042618c4734403f8516029c05280c500f600fc6e48e2301ae39940a387f71cd61be472e41478412084c8c78e688227029c05280c50e4a1f4411f8257053e0b2201fc0c5007e068406280a50df601ec14581bb1b22035c0a387f70296095c11f87e90e4a1c9c38c9135230a0bdc0a8835f064e453c0894151807e0ac4032414b807e45220a3cdd50e25044e78885b11e0d044606280472101036e044800f0526036c6e28dc11ec2051c10881111df6044c0a58ebb0066018c36886d30dea1b7490d80871e4e05447bd819304be0d8c828415181f203a41b591970279052e0888efb04220a2c7b08dc300f6037c8828181030e3dec0a58063006e47547e7414b832601d402b86d10daa1bd490d8f2702a211341d641139ec2) (q (ReplayFast.packedGroup 6 0x44a602f805d05ae0c1a454c05f00ba22a41aa830705ae449640e8815062a20a2454c02100220e8402f88a9102a2104418821107263ec2454c02100220e8402f805d00b622a2456c6a70bf2448a454ce0d1c6a395417e88a9072622b2891c84f107a21048748830a23338bc10b8fa0a1d3228c39150d38d32481427347978932139c2b887970f5142ce118806ca15f0a140f650a5808a01aa850d095077942662de8768a11324c448f8317123141be2cb85c0a03f14f485e501d86a2404e2b290bc9ff3071c0ff4137832e03dc09b4fdd895a3e761c386829efb02cc0588379009e00ba7a7c28103e13c5e348907a9db3063411f80fb21793b0e3d285308f471f3c3d14eb385da4212748c97b1252043c4ed4dbf902220c4087881c9b3f017c1008025018523be4a98085123523ae4ca85cf132523563f987b90b45233e35782d50292434a466c6930d45232e25186829193129c1cf48c7872623162c885a2915f0e442f285a29147143c2f088858726363225cc6730972169a441c7db0c9921761a5885c90f31ae443bc18d0316011c04d4871880e1122436c5d10b1e168c21088698f0e1efa42ec08510b31fac3c284268faf44e43eb48578c56025413b4701810201fc380478b882e0e44239878b073e123c42e478b882e0e44239839f091e3cd2367c0710d9e3fc4385c5ff0d4d1b3e0388ff10bfa01c47f8878b0d9e02e401281ff00e21c2c040807f10aa215c43688590c4a186a431c81b0b49216643988750c5e3d3c17e8fc890af0c4c411481b8f661f72367c5cb00e23fc435386cf0f17244c457831310ed1b3e36785df0bda21c2367c5cb0d4e21e42f189048a5f1b2433884bc80e3209c411852f00e2206c7e7881311463f3c38586cf029241e403e807b1d22021401180130a3a049c76c85850b1220bc296c08100f6009c009852c8d9f157441d40718a5e3f3c4118071112221ac42b878b11220cf47e7886b05aa052442c86cf121d21662a686232202218242bc70b0172020403d807f004a01f4468808510ae08e4487855d11e605247488fff040d215e03d807f00fa3a6c0a4878b8aba23ca297c07110aa208c38580bb016201ec01380131146235442b8ec3119a41e42b286a70a02233c246839d10b2235c47588cb09360e3c25d8eb30f161e74297841b11de217617e8fb090b31c2c41188a311aa215c761802700261a9c467839d017602c42468859067a2214431888290b3233438588231146235442b8ec3004e004c83c86a7119e0e7405d80b1091a14042b286b110ba218c464849b10b1218e238838f10bf3ec417e8f3490bb231423885710f561b246cf82fd1b7d2166344807b00fa43bc3f681990f26062408684bc90af215c7d581c91111215e35880bb0162216442b8863067a41e435381b10a022174249865506d9217642f8689211e020403d8027002611e4238886910ba189c1d0844490b3235445188230e1602c4011801310b206c4093901f1db1222605d856a90b3228c385807b004e004c2b2888911a61a9c42c88c7010a0e3c1ce8eb290b3151c42c4eb39d260bf47594ed980fa01ec7488f9d05fa3c5c76c4ec3839220da74bc69b0b1e1a1c82b48ef91de3a5c20c8e9291df106c20e8f3491db0bf471848d589be233605d88cd0ad5233e2aa8858919b41e47d5852091471a9c05c802503fe17dc103486788ea423a42cc0bb0162020403d802700260e8422184490c9e124a296c3a1088511de163836c8747148483c42c38a3641e2038c071104508de2a68fdc80e3206c80e906f00e2204c7d5868510760cf43588149058501c640d909910364074837852d10b201c447b830d11461a4411b91d3119508de35888d7067a1a1447b88f50fda1e1c04283951efa109c310847311f101c640d901d20de14b442c833d0d0a1ac403886b50eb605140a4855d11a901c640d901d20de0cf434286b100e21ad43ad81450aba23ba038c81b203a41bc29688590d2e0cf434286b110c23df431086c90fe601c446788cd0bbe144c35140718d0a0cf435886b50eb6009c0098861074605140a4855d00e1051616a832c80e3021419e86850d621b243f987ed0f0e020403f870b00f601c403e88f111da0e548098eb91d26109c7618e9d0a0e08dc07b844f08ee05147644861810201ec01380131ff12166040807b004e004c431885f10b2217443088671ff3188c7fc486185aa1a5c19e86850d621574430849b20ae1644432485985aa1a1442c8f4110cd216619e86b110ca0e5418688590d221aec310908910d114b616a881b0d0a3d04296509985aa3f82296c81b203a1c2c83790990a9a150c35c82d50d2e0cf434286b1214a14b47fe90a0a14b020403f885f10c2219c24d90a48a5b0b5419e86850d6214b4850c8ef22f114b634b86850172020403d807f004a01f430e858d0b2e081c00790a1010a201c82b8e910f6614b446a88f111da177c854c3950b454286462905709362322748ce9105fa3a6284cc6b905aa1a5c19e86850d62020403f886311ae42642a388eb0936052485088f7214b18742c69056a1430b5419e86cea133235c16a833d0d0a1ac446590991e8223da84ccffd11ea23e41ca90898bbe424a837cfcf107d419e1ca86778cee41463c984baa0931554223501d9046206c80e8685067a1ac442186c90fe61454809c6972026) (ReplayFast.packedGroup 6 0x43646e152af81d6124a956c31117352e861888ba0a557177c3244fdd9fba1052954c70d02e94a9e2c785cd1f114a9623c90eca5471f6c32352a18b261ca294fc1b106d94a7607682caa5370c244cb5299a10e1a0a402c4af0d051f8640287e0a52f126c2ca90d909754a56087891ea52701441d05291861230d2947c30918914a363ce87a89b9b0e4c6e646db8d161b6a945caa306262e3a361c33b0d853e567ca8368a49f493c44d5289875616ca943c39321754a161dd85c8a507140483c52818612316293fc31724a549f61848c6ca4f70c4461c52799a5e0c5c6634a6186760d2453052778a0a279a394c6ad0e5149d60ce90ec976b0cec1a48a649497292c19f8bb49b47368c2d25273862625aa938c7f30d4548269048ba5067e28fa937c30d063224da936c68724ad49ae2f088c69a3b142468e5269833a15dc382816ea4cf07141468254a4cb02d412a802902b5498e0ce8d00a4c30c445cf525f93c6142c4ea525d86760d2452f525b930649664b7831112d51b6e19d86daa4af1ab42c887288db71ac436d525586760d241a08a5aa4a70c3460d4bb38d621ab45d952518a22140c5f0524f8622224a904c345067228f2524cbb3067e292276cc54f1db111460ec8450a38703e490451958422470a436c39110d93e4e19e8f929d5b036475650a7841e429a81bc0cb206d460e13e91829017039c405518f88ce463a87bc33f21ed46061eb9180a32346448ca452d8a9a14b2438c54710e1493634788ca9e3303b478c4f1d85163c720a8c0ed02a14876028921c9c2b155470a48618a9a2182925c5cd1b8901a60728068a3ef16ec8fb5055851a41527ebc051073d3f467eb8fd1079638fa924c04903c9491e2fa83bca48b104420784a506f2136a921c0fb024949063398534a47f0a3c127523d8b62172442351e388ca478a91dc4750ae148e634586b106761faa91bc64d246b0664149836ca467147483c52318a021a8a917c5f70d4d452e2e586a69def174c6e240ab837a080a052cef70c31028e17e821101e600d405291170156028c8a581ee814b00d410886fd2136445436b81ef014a018a916c681060d428e10f90a29e9f06ec7a7522b86760ce44b74dc99b920ce419f8a6c9943177c2ea8ca09eb70c5c4b64eb1872a3c2a752cea51d623d6a914c54b09ad489e2f085d70bd635c28c7c3d1235920168c688048fc3463473787e11ce146368c7918ca44b13f418352238bde17ac57652219a6e0e5468a51e9806647a280fc109203d487e5148a31072a28aa90ec22d04ce485e0df81e0a4271a0c8e7920d8b3600ba903c37720c148162888f5ca183071486051e9818e47a2901c6230b3a101430b52018a9e39928fed1fd198e141c67851fd8a06142c66851fb837a081a8fbc6790cfa089c0e38289040147ce0258096a3df011484051eb81ca42ca8f2c06d00d602dc00c83baa3bb0d041689056a15f16c485751d98aaa06428ebc55109b5475624d84baa3a31eac2bb50eda1da15da8e2c52b0ad5160e2c186ba81930bdc71e40878192021a8d8c4b50d053a960b681671d4946b68d683dd07c6408a8d6d00907d24032393c5530e4d389629485271c43154425184da9c3f387c71283c51c4146ae1e28e0ca3030f3c8c051a9847240fa8d3c19d0aed4676068820d04fa1d9476486d10006018a8cbc3d307be39428cad19520160fac806519587c20f8c813519187960f5c1ea901aa31f0f541e883d7205545660dd8a3685030a048ac4df7817e02cc21a8df7091d2446488829911853e0e73183c71cb1399631486ba883b399420e8df09eff3dfc1e88f82a31b46341f383e9204d463681083eb2045462e36287f0a3030f2472a517b8cfa13fa8bcc12722d71a4482f4f558aa21c9a755ce7b032a39da74fce9f1eaa05ac7554e9f82da059c74f4f27880e185a70ac62b012a112a6fbc0210022189c1cf4df5832e3c9a6f3cde71bee37840b48df49bcf45ac6f3816b1c2945ae0b681671bc9453e79882fd1f59396e1878814817b02f4008801f1cb620f4238914f105a1544353916b0e4a078a72dce5b0d4d45c62c785a2a2c312642734e5b9cb602f48b58815042245828b5c5f92285458605e806100be008400883d107ba0e847d64e5b817a018402f805b0042004441891430be621141d088410726394471785b11cb5455e2a38724a29f20f48a184710c4e20b26fdc0611bf63bfe1e883dd1dfd37ee030805b1bf337ec1e28df8a29b0bf47035149804200441d05143907a11e4427513b893212ea89cc06100ba128c27f5025902a409441040bd817a41e289ac0bf0166124c898c627091944ae008801f0c560792892c06100be171a812c1e910891e2e2a486ba817b1a9c34680bf016602f4812878b0926123432788088f1722a489481c90d4e1a3405f80b300be01740108011003e2054410856b0a8a1aec89285f3109e21043c5882d0c560782892c06100be211489181e91f6d40960e486a7017e02cc030805f00ba016c10485f70bf2124c8918fb71e7a397c17e882106aa06dc8128f8b050a0654067812ea24721141d58834915b0adc0f040bd8a0202f2454d12506aa44c205ec8ad0d4e1a3405f80b3224622a424686550c9e02f41aa912b2263208440a830b103944ae39287ff06d902f605e801d00224494894835f05b2483c17a8555024d))) (q (ReplayFast.packedGroup 6 0x32f459c9343176d513e91f83370052513aa28c03b0785513e01684b51e75507631686bb283a504aa26c68725c514ce3ce8532a8970e54a24d1d5288f19942d45445872a43f2a21c10d0a0212f2808c01700525022763c38f202a404420d8ec6a88311cc210543f83160634a1ec047025550ee6cd829f031950e60ac9412a6831ab49a0540b8d121fb43c990f50cd6502aa1bc49b284e4442881c38b220550d61d59026a86714042b8543185b20d0c400879d282e4fba62dc31118b550be1a1895ea85b0c4c4c3542b8fc615c2a14c299052e2afaa13d4190f413bee77d864ca84b0d0ca0d54238f26502aa10c143259d192e14c83430c95507e2568682a83b05fc17a541b900e50663c7940aa82f050c85b540ba81612f2a0ac10d1005504e16c90b6a82341649f9540f8f3a14c2a06c50913a9502e08682f4a81304ac9f850e5871e11c428790e523a9501e3d0878f23a91f8e3d887e2a80305642a49400a80b4fc4a01c04b031d14ce1f98532a7bf005c01493dea8031a04259923f002e4f7a9ffc7c30fb14ff61a18bc8a51f140c947452f8ae21eac3af852ea7f7118c20753f9821a062a9fbc38f21752e865d08bc6a7eb126c1f9850f071e11c425d84210f0a1e429f9c49b0a614fc60c5818f01ba026a9f7c49b2095355635786ad1aa94fb63358f60a7d70d0c40353e9a6f62f241a18b0ea7cf1abc3568d26a7cb1a5c3498c36a7c7143c62e53e18a2a331a9efc12b27354f769ee8bed0a1e2f629eec5150a262f4a9edc51318654f6618b831912754f5e503850f13c54f4e18a894ea4b74e7c92d4f6d80f6020405880bb1ed9497e24c8f609a37346c287925e9a37346c28993d29a37346c2868d2ea7ab01f4012923ea7a714146a253d193aa44444eb53cf80b6017c11952cfa59e44429e6c46308214f2e581834317794f26580834317754f1e2c9862f0c194f1635786ad17cd4f0e34b8695172d4f0634b90f4a77f0b649dec12105e94eee2848974a7732c2c1a18bc4a76f2a941a18a94a76b25e42858974a767037c16353b1816206dc0d053afa74e00bc9d6c155247d4eae28689e6a75302dc2b553a785ca0b9c01753a580fa01ec0c753a3930e0c2c49d4c118d2e1a5460853a1836e06329cfd39f06c24dc4184899aa73f4dc44e2539d88f241029cdc18b031e03740db538b88ea4e2a6aec6af0d5a35729cccc53185a417463653978d5e1ab4671538b87e64e2a9cac991061226ea9c9c0c10ad54df61a0937ca72320043ce904aa71f0de4207538d861a26429c5d2cf20791db6210876d0ae14e26251851909a94e1e0cc818aa70b0d1c84953478d5e4d1a211c475010a108a6b9c5eb0bca35ca627cc4f19c54e0e357905920794e061a08347168d4dfe31391b6a6fb0d1c5a05363868e4d8a044c68f011119d633a82f0a6f70d041a38b4aa6f3166c3415377808e4dd606f8096a5cf4b9c67353698cfa4da2582cb0506862efa91fd23f066d4dce1a4834714614dc618b830d130d4dbe2388570a6db179428a85a526d7414c351536983f617229b3c68f1013189c404536587ca0f7c1e99008a6c7201c866d0cd0f660bc49ae85a6a6bf1514252935ea6c30c24592535f89aa36441bc83a4a6bb0e2c08684daa6b7151488053598a8a12949abc051009a136a9aac30b15b54d4e34682df0d054d4624f8b588dab18a436a42fb8a160bea627c309189d4d3e1689066a61b0e4c87ec8c720a341443df4bf3893612646a04a3fa61a28841a18a3e97d70d041a48347144d13a62aa90fc85f740f43d087990f760bec2744bcd97de2fac5e692f317e54ade95b897ea69b0e547b0534b8a1e0e4c25d5349828608d419b534789363d829a2c3951b194d0e1a392e2a6830d0c3f6533f862e4ce299ec2350c614cee97e87bea6134c243e65339861a2c4a990d32119e94cde168869b0d893d863448f60a66b020c1325333857e030a95fc08f257d4cc61868996a65f0af432d532da1960db2995c4830cad4ca615f82ad01854c9e2f288c6a64b06744bc532398720c246664425884a21a42d353218612318298fc31117814c7657b831115f54c6e3d9914b0b494c66024809ea62f1a2498ad309100d3e761c28f9ca62717e43535311a2964b8a987c31115ed4c361a5834515f54c2e1a0834716754c263d98eb0a60f043497e5279a4f22f4a982c04901314b269648b94a6071d0417853018b9e233297fc0e101314bf63c984c0a5f70e1c2d052f9861230b297bc30d18194bd65db831117254bce238886ca5e317cc2e04d979b2e1302977c39522754bb61bf8461081d4bae35686c8a5d30c2461e52e78612314a972c1430a654b8e356859122c54ae605a80b725714b862f885d915d14b7e0ce89fea5bb0c4462c52db8f663c2a96cc311189d4b5e28a89fea5ab06744964495892a1a8a940d28119d91bfe2a883990dfd4b4e23c8576a5a306ac76c52cf8f3e1c8a966c01903c54b2e18b89b4a5930c5c607c30d181d4b1e1868c1299fb33f41888c6aa58b12b40174b9597720c445ca52c3a55a2efa960c31117314afe095818ea57b00ac95dc019025549061c38414976b0ae432d4a49976a2922394c4bf0ccb1e4c3df46638e52198c332860f0f4614d2394c8010e521e7492052b984aa00b420a52b7862e270295ac5d511994ace2f586a2a5630c3460e50d9a07a) (q (ReplayFast.packedGroup 6 0x21b634583090d4e265c436895295931abc3568b7290c710844de89570d164c544e0442188421a3482f86271a3a218c4c0897b12de4f1434386a70b962b244a84863a77e218a5f7c81b0c99218e68e84210d1a417c313886325e22fbc4b94bf187264d1a5f7c689278a1a9c2e58bef06862b243f58bf717e21ef44634bef96162c0c24d92bb160d2b261a1829908f23672431cbef028601f434682d906b6218c56482f50d4e41e4858810d02ee05f42e5822d0a0214842758569017a1a0c061858d01de119c8af86890a5e15c41a187ab0f721e7c2d293f316e1457e8af85a513b5457e8af87bea1d311e48744ac988421a3482f86270d4e17fc5f7807d20f202f416c868d0a4213ac17a8683038204742cc93ae90c70d6c16c8bef028601f4210868d20be189c431850f15920bd43539079216205dc0be85cb045a14842758569017a1a0c061858d01de119c2b887ab0f721e7c2d293f319c12b264e0868d0842417c31388630a1e2fbc0a18ac908f215c43d5879f11464fcc4fa530b88ce110a564ccf719ca2b241c9849b254717a487e48639992333c59d8ccd08f217842c888630d4e17dc2d28ccb0f7218bc9514863a852218c3264bef88421554a098bef05ce50fc9cd81b70256011c05b8019009e10540758442a5e32f145de8bc117722f1c287929b8726178424d90fca52313dc2e44d1d884215543468159252212947d583ad0dfe100c05e939b274e048468e52918aca0e8a92bc3091319371e184898e88630bac345855502b250045f783ad05ce10c4a1f818f0332043492b90ef06820d1c6e38b3ca4af26d4184898aa02344443d293409a3b15542b393d5247e0cdc00b801f00520a3c79d80c3094a4afa65fc55517de0b9ca1f81990d020eb4218818f021a25cc34490ef1b8e4f225f7d3df247d182e670834316e116562ca87a30c152f9ea13853097af00b425a442186a210825e6c34716034c6c403476da80e4fca210c35924ae1db4210932117dd10863b6901124ae0d64356897b0d162c041a0945708e210845e6855313ea0564252908f0a8214049af4bcd9a4a159468e908e88431a2c1a086ad08e21fb43d2878707e6108481e838b2522154c9c489e896031a2c3568cbd16863324a1783470aa61fb43c387a5160233842b2908f0a12335a580c3f3084240f41c5938919ad1dfe2e88dc48edb404492b83590eda4c2c3bf8b0106b24a6a580c68d17ce2f5c0ac8549094a1aec2a085670c5a0fc4976840f179a0e1c978477f86b24c2c6668b0119c632fc60d877f0aa64e042b284a508e20b443378cdb219a14243d68570a6171abc3bf929b12fd1dfe5e28cbf27020e448a590928edb1a1c808925706b21ab43bf930b28aa11c41c8876d0682517a3b6c39108e21ab4343876d28bf201c3d988c50b961aaca1dc501211d1db6238834327962bfc0ac85490aca12943b693c8a6171ab43438b012616201c3d9943b07223c2a985d30b068e154c59f8b3902b21594252847107222cf43b6c76d0a812c065dc8bbd176e154c25281590aca11c41c8854117761db61f885090ed921b62e593428eff1ab4343835910da5154238839107e610843c1877f0f0a1e1c3d9879d0fd64d04462903d06822c042e58aff17871464355486d90da1ab43438bc30fda1e1c4d9847107220fcc2104bc3868e255a436c68d17722edc2a9847107220fcc35d886d084218b45e187850d4a1ebca195011a4ae0d6480854578612309aa29c49921f950ee8a59452a62b452c9a15011896e404498a89f5139a4fd45055315a83a26e44fc86890d5a27244bb834126295076357849b283a51541ca93f50a1e3d841a09456a83b50745e2850f07264e049a3541da7ea26ca92bc68d05b2495ca0e943b13ea05642a4939b0242276aa1dca0b0d1227d40ac8549247e0cdc9cd850f1e76043424b84bd0f261d7c3d58571285e4d044b1542f88e232f2a0ed41d24ae0b644fc942182b242daa0ed2570d5a1644a0e942128be50bc0ac85490aca4e6c09085210d56172ca35895aa85f1a1c1c885a70f7a50bc3f55421a87632d4a108cb8a8770b649ea839108e226e40ac85490aca48fc9cd835b002e007c0168121073a50eca0694638a424052a2fc9c7139250862a2812102b24e6aa0ed25726920b6434684b7283a172c35585210aca17a44a1541da83a27240ac923f066e3cec24b92baa83b0e5446287bf0f624bce287936ea4af4d2492b92f314154d26a0e86a6a5e7495c97986af05b2273c4e0945f0d561404a1093490bd2252aa10cb610aa604848738471273650845b4545f8b964d249de8b60a6931a1c1a188070f664cf61c885a8a5e74bcc3534ac78bd22b1a979c5cb1416273c287944aa4af4bcc35345338d0e0fcc357880124ae4d24299529787e60e548ea92970f22050c3e7933d066d4bce29593cd05b21a342e5941d28be4bcc17a8121023a14840f084eb03814bce3469463138e0fcc4ed94650d4a519ca3592f316bd51ae343946986864b8aa33d2f3199551961cd848b08e20e4480754638aa6048426e805128c3473c1cf541d85b21a342fc941ca8bf51749fa89cca8bb126c95dc50f26192f2e5f28bdb17964f2c92fc39524bd40460ac8549280240442a0923f0ace0b9c20792bb2735516e34e9056a8b31a1c9a1545797de4ee41ca9346a8ab25c41848988a8a7) (ReplayFast.packedGroup 6 0x2fb62ef945d0bbe144416c86ad28160d0c609860f8d2e416212ec15112d205443438a1904ba51a42b2945d19cd0966343825925c509762b286910bc209741a18691143632ec38189d284bb16446738d010e0633041f9839519764c2412e860e84b3096480887da97a70d4498b4b9986b22e625dcc311162d2e664c58b97862226d25cac3591879192e61e931119a10bee3dd87a085cb0d4432582e502a249e417d8b95062e0d640a8864b05ca49e417d92ad172b05446b58d4517da2e541ac8c5c972b12642c886ad0d0e2c9634e91dc85f733c45df83591ef90b9617d82e5062e192c5ca82fb05ca0d64930930f27862c949e285110d0e0d0c9a0831121ea1e944498b99172e177c65d9111207a2e8497a814307e2336a592c31706b2144493083590d5a4c3c1ac93c306860c4487a8b970bbe12645d08f6117720e5497a42e585f62e54325815105ca2f4c592850306120d646244b2582a22f4c1ac86871aba4dec3f6879325ce126c25e810d061235745929399028615549c390ee97a735743438b0f17c22fa49288bf906864d0465d87930f4a43bc9f98bcf1b8606640a1855527f10b9617d8b950c9605441ac8bd324fa05443258b9505f62f4c1ac928f02a2192c5ca82fb17a64dec34386ad100e1ecc356815106b20bec5ca864b1d620c241728c2c97a70d643438b0f17462f845fc83430d3a12643568591181e415a17dcc2f172a2f4c3258c4b06b20bec7bed2532672355634385e526850bee9cb85110d0e226c5e28b9127862eec5de859109320bec1f883f3176e15543138d550286336a6aad2cf22061db266dc7030cf62f743138555066e48fc00b802d257e3b4423f83a10881312e1ac8cdb18964ce266dc511178a2f1c9e190d8985f0d645ca8bd30a22192c3438c2f1772336c6778b3d168e2c4c59c869509321ab42c8934e99df0d1c97b8cbb24fd336e5e28bbb176e12642f29444985f0d642888687185e312c59e8b4716262d2434a84990d5a164416885df197f462c3514c4b8d0e0d1c95885df240a4d0c34b8c1a985f0d643438bc5178e4f0c5dd86ad0b22177c24c86a30fe61f9c607c2cf28412f4e5ca864b0d0e054466e8cff16962f2424c86ad0b220d1c40387bb06b2307a5dcc7030cf650825cac1510c962ee45e9843186b22e52172c1590a925084340854105ce0b941ac9467287e4e6c04780eb1efa112c2188cbe972b0c5c5ca4bd397b20d649744bb999a22dfe5dc8359181d192ea1c864b05b21a440a88c2f19b61c0c5bf8bd31aaa0b6434383590a26312c24d9419285e201a5e9cced19aa47f45e94b7f9ad62dfc6788ccd1a21336e0a882d92872192c6178cdb19de0d642898d550d0e312c24d94552835312e1888c4a99df33b466a8cef23fa1a5486cc5df20b31a8c3f990118f723f5266dc64b196f0544503464ba8721a440a8864b0e0632dc6174ccd868632ea65bc2d906b232dc66685112826050c1889010999b27f44e98a1913e2140c94b4cb785b24df42889413028626e4a1b8cb7252e336a617d4390d0e05441ac89b513c6504c0a18311185d32d61888c308c9750e432582d90d0e05441ac93ad196a144466683111312263c94b8996999b0b64a0b90d8996b4f9c65a94130286416265accc3198a333c65a8ccd23fa4e2a9d6c2d90d0e35744f1937d13a628644fe943112d14df66738cff27923302325d31728720b640a883592826050c325851126fa404286cc51121b1192e2aa864aa023263ca1b898c964b307c6368b2518924044629537d8a220c4486cc9b9286e26da325cd5d138a0bd450d8a1913e227f44b4810d0c964362617cc31185e30e48088b16a0b3256c9e8834320b14c5e1ac8151136a262c988c31113c547fe0ac82d90d222fda66fc7411e151f96168859109321a743f287bd22963f52663c6651e152c168ff87b6957b17a455e4b019972334c210c39509324144758415182a210844ff415182a21084501415188422c04582842102a21a1ca2a931099771ab498b425d84ba1092580c961197616443568687160132ee1a38978960b0d445824bdd80524eb2582c35908422c145ee4be38d8a1edc7ea4b05960a0ccc9de83a297a7337c94b8cba960b0d642108b0517a62f769ca897897a7154c090939a960b1a341ac94570b221ab43438421289e0b3c16c946d0aaa2c149be87eb0f7a331c7589464960b2f8c5cd8bdd160a2f4c24d945aa8db515ca36519b8102466aa36c68d289e0b9c16c93a928cf06dca1f545786a2515aa2fc7b32495515ea2f9456a8cb32ec1848c24998f30cc1848cc6a8bf0d642109394a8af1084a1c8978a8ab26eca17c34312c11eee168869d0f7543a60a1818a9fbb143c87441778eea1efa0a8c68d05b2439ca0982f50d4e05640be811d02ee05fc1b686bb051608b40a8865103c218b4163802d016e0e847ee8442a5df140c97754298aaa4dfaa13c68913b5501e5e08343160d50061c98f60a7bf01348dd53c98a1e4a5a9d3c47521d94c2e87191d49b470d0c4b142598b22192412c8da322bd192e1f8829906861a1c35a873104ca020c3e987eb0f7a3c2c304838b2616192a9d1c29906d14e26343886ca6434e8c1848315126d457e2c8860c9e670d041a38b429a3b218c7ea4bf79e6648fa436c6ad21222312431c7310f8110861a883590842218c43683091325))))) (q (q (q (ReplayFast.packedGroup 6 0x4d241c98abd21f921ee29887a5268226d22cac23d209616545bb8d5d1a52350492f8d0c8b2b412c34383590b2a21ec5b98ac916362d6c5b28b510b220b4434e849920cd21ee1ac8c4f0dc31a1c98a4595a09616545b98b5b16ca2c0c5a88499269251142f48a9c8b2b412c43d85951a7e12646934595a09619c443e93490b2a0d0c37084991976342243dd04b10f61ab44fc487ba09621ec6718d2707260d0c7b0487ba09621f443d859490fb2f2c5e8487b8686412c9a494010dc32b5c2f4946a8b2b2c04662423d86a2165443d823d0d5e1a1c9bd88010f3a230c37087cd828614c2370c25d247e0cdc863801f0ac23b4211ec6af209609745ee93d50d0e1a341ac92530d06163444783a9047a21fc4438b2510f908f634386af04ba153c9bf868d06b24f545ee904b289e494c341858d06b6223c1d487cd064e49f448685a10dc2005c0dc823c8f9b2d245b58b2516451b865c38b4716422da434c91dc8753126c9a8423d82861abc343823d068220043ce853507e20e84370423d8d0e2c4c5a28b3d05a21a743dd85cd0c5e0ea43e687dd0c8e457c32481e90479223e3578687179921ee2ca904b13fa412c12e8bdd27aa1a1c2a7868d26fe0d6492986830b1a313c356887b167e2c6c5ad8b6506820b4434e91b490f71a1c9a185e113f516561a88bdb111e16545ec8b0f177e2fc22cad04b04ba2f749ea854f0d1a4dfca27814324a61a0c1ad858d11362c2c57f887b161a126c93e890d1612173431790fd17da165244dc25d0d1a4f545ee904b24a60d6c341889b12212fb61c583f10dc1226e44d8cdb113d244612e868d20964f5493e890d0b42005c1d086e10ac21052486c25d0b364ebc04985610df649048ec804f0dc1223e1a8888e9187126c24f8d22911f097434887030d5e412c5ee93d50d0e494c9309279121a2384461888f1222126c1a193411f2a1fac3c981990e5e2fb293ed1cf070e1b82930c6910d06498400f80110042168435385f703c12f6e825927d17b64f145e8849906a24f2ca00527da09620e493c42598b9a18bc12c527984ba4f545ee904b0d22494c930c6910d06412c9ea825d06b60bd4348811d0ac2490403386e0a4a712d401091cf070a0d6c370c54f24a2110c04786e0a4a3121423e80c2a097157412e4c498aa6135a3d1c7a3209509760a88c4904ba0b7c16c9204a41b142c4f4520593260c344bd4be5861a2f92172c14323fd0976172815198920974902815105be4cc20a8c25d02a22862902cc4904ba0b644bf425d86a2097462482df02a24e7c16f82d912d60b64188896e84bb05444b481510d0e312416782d90d5a164412e86811306154c9b151ff8d5a4e428fec6832317166490651118b3607d42e25103a6f200ba874c39709b5415e25184db202301441cf8f7d805a078265bc5e510d931266248cb706a235161ac93709a3b43a48884c4986a2312267ec359173d312665b8c4919cb0d6492c4cb786a20d640a88c4918b74e7c4c14c49a77a09725bbcce706862dda60ac1d103b200ba560cac106222ab25dfd37b27f92e761ca933b1d6122762568ebe84bb09744ff8351113a09745ce835916860c4458f4b9d913a09745df8c1518920d641888317173931265e0830d06b2305a60acc1519ea0c441ac8c60982b14444de83590d0a1ab41a1880706220b6460a8c491899305616c91ff092e50625dfcb9706b230d244ec25d05cb0544507425d86a20974172889d177e0d6418b92c2977f2efc18683591829227612e889d18b60d6458e4c5b85ca097444e83111681227644e82e504ba0d644dd92dd06860d643488cb718b61c0c65d89ca996f0d0c619c5df28992f4e2cc802e913b0d4444e4bc98bbe34743e9489d84ba0b941ac8b9718650b9665b825d85ca2f4c12e8bc9113a339211ec0d9047933961a88359267e4c7244ecbd317920b9412e856506a20d64628889d0a22336e1a18bf0913b2f241a88359113a0c346aa8c1a913b2f4c172856504ba2f241a8835918a2126c66d8ba1283a0d4444e8bc51136189c95d85cb18b9336e31e92f098a3303c18b92c0981f4b1c5de4bc982a20b945e9825d06a20d645e48b4b26c22c3a5e4c35902a20b945e9825d1792303c93e8bf8981f15945e486870686357440387b30b22303a5e4c3510aca35745e48cff068e314262ec6590e2a195a628c5910d0e201c3d98c0f8726169a5f6c4bd021a4cd48ec4be7a5f22f3a307d2e717d109761a8860f04b92d5633485a48c1f15941ac8bed0c1e3144615856506b2183c628851105b2303c2e585cf18ba126c94b8cdb17ce2d5266dc3590d221c0c65cc311164531762b28c0c98a3144416c86911692270459f8703252e2ce2307c3590aca177c3078c0f18570c445904c0f8a220b64606849b1faa508c3df4c0d86222c6a307c5df06b21444607860f16252fb61ac85110d2215945f68c0d13820d0c96c9347062233f41ca8703185530365f683590a220b6434885650d0e1ab460683430622201c65d8c4b9846312624d9418984731443818c22981b2fb41ac851105b21a442b285e5185e4a5c82c8697183a1c0c6064c2f9826339434b87030d4632e49a287f297cf30bc0a18be6985f0b643488bf7066e19f486085c297db0d6428882d90aca177c5f68c0f0686502c3339204981f177c1ac851118361a5c35188a30fe5) (q (ReplayFast.packedGroup 6 0x4fec2a04c4f97ce1a0a625c7c90c1930be1bb8bf8984714549d54c1d860e303e0828682981b045c0174bf985b60b740174be785c22f9a5f6c4ef0d052fa65ac93d697cf0b8c0174be388be12325f0c05723392f7621d89c497b712bc171868297b3154c821802f0232135a5e8d3dd062e2f125e7c09520912f36286898c979714344ba4bc7a7c630f25e2cbbf19a2143c6784bbf8a264f825dccc9d207e314a5dbc773174711cc8194ba18a1e50325cfc6250f152e664c193d313892e5618d8934971b27145c3c99b061e253a5bfc311063624da10cce39043a08641098e2c96ef4c8449a4b738a9e46da07ec0fd01fe1a0a297c6890a5d2dae2aa81ae96d30b4c1688c04831306dc0c44b6181f60632461c47111852cfe37d80c3011a3b62461c38f0a1e405243dc08d04ed0d3e1a780c28a6326d428289b688772cfc28389b682f30d441ac817885db14c44ef41a9835242120bcc23d0a0209742a7843b090605e42c541a985da0ff4845417984ba1c0c33d887b0352120c313835b0ac2466c461817921092d6e4c5830912e52d66289895a887710ec11e8b59161d2b260118ac896b30b649de825d0abe2d3a5aac5130a1a2d625a8c5130a1a34825a7c5130a1a275259fc50d19851f9e24b87e6967b0e4c4364b038a0a25d221dc43b169e316a461d23f16060cda298c50513d912fe59f89e2887709742af825d0a9e1a4435d904b277e08f42808b3d0b1610ec0c68191028604345a789fd1186278c29887a10f1e0e4c25f4b4fa50608f259ec23d0a0241e40cc8969167a286259fc50513e12cf69df8b3d0d5a1a1c59f4b3d8d220b6459e9260967f271450d829906863e5259ed04b17ba4f54929825c847b0d4411e4b259e6a381c590c3d11e612c6e4cd8b178616253a3e7c13b09fd08f611e8d45047a1f3c6724b158b2222ba587d37124b12c360ac85409617153c35d4b03803e3b4211ec23d0f9e0d6483c8c5a847b097411e87cf0a3a0d6462d4adf86ee0efa56bc48109123c0255ed12704651f3e9df823c886317446bd42e589322b7a11ec351047a0b9416c82df161610c42c886ad05ca0b7c16c867b059e08f43e78703157a2b5c18b86ad0b222b5c34392f5072a33345818af709361a5c33b4ad795ae33bc99c4ad78d0e2ef45c88bb709361a5c8334abd8cf61c0c56b47cf85ca0b7c16c823d0f9e0c5c987825d161a2e823e7c43105ca0b7c16c82cf047a09742ae8b0f0d0e303c24d87cf2686177c95847cf8b221ab43438bc71722177c34b8cbe886308f417282d905be4b22172c431047a1f3c1ac8abd05ca2c2e5858311062e2e7a585d27f17890b961ac87cf20964f545858c51252e336c99f82e504b92c2e1ac8b0b161f4ce457d4b0b86b2412c9ea8c0f252e09746aa82e5a5ea493c1724abd86b22af2172c62706b60b9255ec23d08624b243e7d04b06b22af43e78b0b25b230ac24d86af0d0e5092585c6910e061a1c3568b0b09364a5ca12831116292c2e31e8c0d0d220d0c1888cbb18451f3e1ac904b27ce49ec3488703196a1f3c5dc47cd8bea1f341ad86328f9f1a1c1a1831126821fac61087a50f9e0fcc318823525ca0cda55ec9b513821a441ac904b157a1a44381929713652af631e85e5185d1f362b0865d06b64cca218c7cd047a10c455e831706b22e8255ecbc7061a0d6460e4431a0961f3411e8b0b08622af4188831719f92af612e8317161a2c0c24d8abc961b1ab42ef868706864d0c87a83590abe4f0a585c23d20961f345bf93970bbe1a1c5858bc5168e0d1c40390f50f662d52585c5df16162bec1ac933896171a1c9a1929b1779221e34a90f48f9b08f412e854f0d22508444d88870f9a0d6418889968f9b221c5cc8ce3093650643d087cd216d221e1ac8b991616221c65c831125362c6a585c6ad06b22e6420b86910d0e097458589c306860c4462588069617177c2af946b18224362173c49b0932334a11ec23d05ce09742af835105be0b64167825d0aba4fa49cf8d5d0d0e2fa45fc8be11746230c580c59128b50b9e12e854f05b20b9c4868333287d2b5e16c82e70d0209742a781590a82156c207801928112b26009812b27492b1e2f0864c957b1b845864a9d893e1b1254dc62f251124460c6890d8afe41e244dc62d0d7508f643f823c911f331c8ea4887967e4a6c5a4487f8abe097243ed40f1001218e431826490f709740ac887b003e48fa43dc159066e431c2ad8ed08fcb164434382d117c51b861c985e121f916569888c3c8a67446c92542fb8b220bea172c4830ac2030c0478eb2847b0d4411e85950a660b945b18b8d252e2d5a172c595047a14cc46186af0d0e1b842c882e505d64dec40387e5252e33041ac8be68fcb230c3578d230f762e52370cd3b19fe345c1a1934c85cb165411e85331186412c34382e5252e2f3c66086912682513c3d287cc85cb230c5ec8cd11a0e1a441a182e5289d14ce35783590a661b841d487e516c24e04a0047e587521abc343859110f64a5c5a787e5162921ee58b8b3b164a2d62370c3590d5e0d1c370932309365002299c53312ca0ea44ad929715fa4d241c992a3153514ce299887b0936127c690487b8d5e277c1c98f6109764ee41a1879126921ef456385a88a6721ec24d849f1986340c1a1853290f7412c346944f02861a1c43d929710fa3b0c9a0487d976e) (ReplayFast.packedGroup 6 0x264434b86b90d6e20fc41e84d7009e04841cf9213124e0ddc16c87cf134e308c96e4f2fa82e0144a0b91c913960afc24586b7073e00ac8e79283057e2814239838b0d72507426b851913ce508416b813f05b2269c35882d713221a7416782bf140a27fc2f086870b521edc3df877507da0fbc35385f7128a078413886251406164436284e3042e3cbaa10d22f03c550361858315281950762689078a393005c8e454178d6e070435c84d509b60afc4ff94172842281ca0e811b284b25e4a11c30d1322502e18b940aa843189450185910a02272c502848b0722178423993c5202e1efc2fb8775128a45d41f683ef074e085c1388cb8a83b0afca0b862514061ae426d89cb140a27fc343883f107a281ca0e802f0246047c4bc892706920e44436541d93fe0afc5028a070bbe1ae426a89cb0b32122c293839108e60edc80b860504461722a0bc6b909b627fca0b8121023e0792a0bc96113962814493808509160e442398ec5196f011c04f42bf996e0afc33c89ff07220e4c4e5880913b132de86d8a07057e165c50189ff0d0e20fc41e9417128a17d462e862912c250741aa89bb068632daa0ed417128a17d486d8a071322507418889baa83b20fc41e8357057a197414f870ea82f436ca0b42bf857e436c50342bf907e20f4a0e8627281e25142fa85c10b86119414881f90186264415f83110cba26ec8a2870ea83b20f441f8c5d0bea506ea078944a8334e344bc5417a81e281aa09c4d513b1436686c802ea81f0c4c18d940d9322502e1aa89baa813144c61184a313b14ff610b8bef97de16a29fdc46304bd2a6e2eb8a9aa7f3014c02a80591c114fa635c818ca7cf1ae413b426984d20b12582c49b0b220e542d183f316094f8e993851326d54f867f4854b0a2e44ee02784d4a1a344ec24c90d09f7b127c7de53db8d121a2c4b953d98b2e419a9eac55309b54f4e48f89310622246a74cc16d02ce3a62888d111267200ba9e8d0c30fd207929e5c29103fd4f2622e83c08cc71ab433153c58722168a7a9c6890d913bd628e86aa90db177c4364ea986a6050274ece9d02d6059c7544e9d9d3a05b47a94ee39dc63a12775ceeb1cf93ba67458ee902d23bd281bcee102d23bb2771ceef02d23b8a775cedd02d23baa2f6c16b206d176e2f785db0bda2bac2ea8ae895df0524a0845ed8b9e177c57745db8bb6179c2f68d6e8bdf17bc57685e115e917be2f785e91aed4ef61069296a773009c1cf40f781ee04c29d7c0fd02494eb679d824ca7573cec861511fa23e0a729c7c5bb0d0544062a5910088b7116c9c753a3810a25a29cfc15b271700549c5539980560054311839ea7230c344c0510d84fe4434756538b80560e7a9c3c02d00560ba48e7538181ce01b29bec62516e50a360e2828d03fd4dee080813ca6e30104095536381c606da9b0c1df23764d4616b804d05e90026004800d146d4d3e4db819d12494d261bc93faa687114c2b85341880e0eb299fc1f701854ce62cc83b70b894cd62ef93338d0e3d74334866722c54c8e0908802a63b15248db531788c6103298ac1211b214c464b0851112b54c3e5aa89689e031a4478053098c4646da40dc4730722191c40d85a2a603038c0d850538bbe0e4c28985a920a64aca0d2c1a50b654be63fc9300a5ef165c2e152f580a2349a978c17d02b9080e0e3820283bb0774974c7e92185028617e80a0a5cf01fc14680c2a5cb094412681cd0c2d4b8e073857d17c54b76358833f21e94b663af8770a59f207496c92bf259d4b661aa8829062e4b3e05e88528def165c37b52c986222082963c3f10c2d4b0e1e590168feb14543fa90f8a583043c26052bf861a2082958c05f00ba19fc18352ad8d6243d2951cdc10b6d1b3636686a2a53718a415b86588def189437b4ead84fe3ab28c1c2fd2305419e310861897d717d48334b6b812a2daa586c549161928fe5f58a3e90e3188c4384dab8a8a36aa727c0f902791b960168e4e888b1a1c877423b84761b92221c4450d72110a66dcc1d060e507c66d51518b623cb48a881eea52f1c6c36b8063000a07b26fac0751be94a3e34386c89eaf1a1c7ab5289856a0a9c061527f809e044293ec04f2172049a93dc51b0d5549e62be9078a4c303b41b6439d809e0e7292cc2dd05e9494e0d691b4a49f0d0c9d152198d620cfc36451dd8baa43d28dac357018546760ce8572a337186482a85c89aab01f403d8d54a2f701ec0408448996b464472b8cb51ce1457e09c917aa1fb04e418350d997ce20120c4c07b01620622833c2ad0cb9412e18b881ea09306ac38750338a2a20fa62dc54918b508fe0d5823e8ac7158c0614ff388b61232671c1a706d92f1e6718bc69fd7129425490bc9db706440c680fb1db53cd6027812a98b73dac62d802e999b02cc05f848c973312b41c44b95973233349ec8b949e6350b449d4e398322063408b8e389e030b5c75f4d419a82196a761c23904c13ace19c8af89c7301f40174d5d80fa01fc19b4d5581624e82693c0811a4d351625586829a830a1c30c4d3f850e0932693c379005d348e28a85131919348619d92189a130a3c12a4d03870a103267ec4db19df1a0417a4ce5827a0c1a671c51527b5336e02e802e99a70a441004ccda7b225ba663c465077932fe16b86829973392c7f583cb1fe532d61e48e6098b71524259815718a7))) (q (ReplayFast.packedGroup 6 0xf341ea8e89291341946f05487a39e00baa42d04b0c7e19047448e8105161fdaa41c55f27ad0dc62d8837108b20ec2046c08d03215206061845f0cb551fea3f8e5707a24052a3fc3c5079639b264cc6ad19314f5e9eb947d8a2614544ec547b9246249c2888930a8f3200ca3bc04d024d51d6a39833d06862e920cfc4ed0d05033e067819ea8e70d041a3833b164d326635786b1193148ae915899d068225b2a38c9d312e20c5c4d9546f88c61102a36c691037a078a910d2211ae150e649a893f021e245293ac34524e9161e2c391449f27261c4c8819d12353dee4a2893b033a2452774c10702b53aee1e883c51cb12f4e1ed902091cb18843558ffd17a6195c2be80bc91af164c0a48f929103048446b485b90b6220246bc5532749234e19c82d51ef5230634290ee916b1ac435688b4917b22f4283851111c922f6469850b11ad22ee23a85769163126428384bc90b7216c46088bd117622c474dc239010201ec03f807d010a3aec74d83f3029222d2752cea51dd1412ea1c85e5108522ce35786b111653e56825882a9c730ce47ca470d8e1a43da00dcfab003601ec013802300260094093812b0a9238e2a35c07b00fe479aa34c6250e01519e315905ea8cb08e495054639b1e0754038545d810201fc7ff4c4b8cfe1702395ccdb0472312c395545783f208caa2ad169207d3e5e03d807f1f2d46b62e583d723593b8e05d8fab0a3a14642b54ea782d63a9a74fce9f1dc5513e1a882b100e150fe05c807106bd150e2a185409abb0b7c6ae4e0b9c16380a715ce2b0c1238ea6c7c07f00fa363aa1cd14b10a950de016802b05d150c631491b6875b00ac258815b075950be9b588c49037178440d54258fd2013412554238b92423430b54218bca33daa0ec2270b91506e2b28976a6f713cc9bd52f98b1e168c3de92f8a82f26f418b897aa82725ac4c5810f1235503e2008616a81b3fc4038540b8bca251aa04c30d13194da62e485faa5fb17243004869884e21a42d452dda25e41c413b52838632251a920c1511401446e88d85a2a463163c7c4510d941e178450d505d8a222802807c0d922193f061698239065d3b0e31287a08497091c12581e0986715449844bd38c4231723d0c5970c3105460a88a070d4e17dc4a287a1281a25e2436c5c9119e0c0434147a190da054450386a70b9641e4280868d0f4227fc12f8a0317a619fc35d82f5021a133c7ea89d90f7e0e4c97e4bd382a2281c83c87a117a6172427884650a424d6c2b54bd38f4221b412f8a0302a2281c35385f720f21a344ff8687107e20f488382d706aa0d640fd86831376269c24b84eb0672148426284c3094a410c4f9804920ba11244e5486d82a2281c35385f720f21e844368aef17a6165c30c828d0b912f4e0a88a0720f21a9c577886d08c617dc34687a108de233c2e485992482455c2074aef89e24232467c2911ff121b61aa89bb02a2281c231868d0f420d644d3833910da11bc78084150a6e1aea237c3850a7610520a8c7a1107e20f40a88a030b2e186412f942312f21a44237899105ae1a0c1c28691100601340df80fd005d21b635885970d220b5c34187a104be27fc34393fb0a76340c4f9856b22d649344938aef13b111bea1189790f420544501825f0b2e186411a89ff0d0e20fc41e831113761c949fd853706a246d44f989a70d5e0b54189894505760db40d38927067e11ba15fc68f060e3074926813c82a321b44ff85910d5a0afc50285df0f421a1c0a889a7067e0cec19c892712f226ec34883550d7645ac4c885530a92272c34b82d513b227cc1ca849b223623120a8c8cf02a225e2467c34106a226ea0a8c15112c20754a0d41518c0e27fc12b886d06960cf44938151134d21b64ff82bf186628123e9c12d07591e8615f8a0513fe1a1c3d086230c56280c4b08bd3119e0e2c3e989a702a2249c1a5907910da281a3e9c7a10c5625843118a0304720cf45e988cf07160afc50289ff20f2281c2ef88c50f6e1f048b4873106560b543e9899097a714047618bd3140d3b0e3d0862b12c2188c50182bf140a27fc35385cb0bee251414b8fd50f821cc43e9899119b6269c1a8830f1375336e19e8ec28fa70d544dd87d304720d644d348cfa0f2281c35c88cf17a7503c4a289ff057e28142ef87a10c46280c41f883d20b21a5c34a899113ce2f4ca05897897a707e435b82d7100607440ec830701f22f4c66d48cfa812144ca0947a1857e1e8446792830f4227fc4e589d9072a0afc245839b140a11cc7e085e1289615944f94fc193b249dca314f2f874e43426d2cd8d24e1233e50389ff139627641ca8a0509160e6c28985291b491eee30383f30826403a3d0c9cb1e5e125c33e84a3094a233c4bc92310f42280c312856b08c6187c861835106b24e523d0c9ff0b2227cc35789e7057e2814343856b1f7a11943d085c90f661eec7e0899103f22512918c8cf12f23cbc25289f30d5e128c4f389cb0cfa125c4ff86872462280c2c8856b1f7a11943d093690f762642467cf2f094a128c41f883d19de048c090904313fe19f49188a030b22249c4f989e70d02125c34381850ad611949b485c91322071434e88cf066e269a918c56b08ca118c2e481c50c3d3cbe7978a07284a27fc15f8a051e5e281c2ef9417071601442d4839f0f7a00ac78087f913224b7434b9230a5bb) (q (ReplayFast.packedGroup 6 0x39e403a8105020601bc01586ed222a52a406080b5051e001c73f8e8d0376451c8578de1044a3a12021c059018202d40808e79020a040c015801d004602b40c98e7b00863c741488e8f1bc23a0473e820d044a3a141e883d51d123a2c2798ea922cd08966c2846109fa3a3484b83c280b300ac1128059242a3a12107c4fd20c10166747820f0046007411280c3018a016473e81011cf201bc2d88459060a39ec0c98278860b523c778427980ea203c17b948a841f008c11280591cfa0414081802b1b0a083c7468279101a3a1213cc023044a016473e90a71d024794134c2111bc108c6a478e88844b02dc00a846508be3a1474483d124c9083e10782151d0247946f04135a0e2378202cc30500b10396a4892ec80b3041408180291b0a081c02c81a31d090166014820703fe040473c806f01ca01646f0845f0e35035622f8e8880b33a3c22c8059074e082403a8043046208a473d8e811d1a064c1b380d50dda1b1c2d640e5805207fc00e8023018603946f0949101ce3a22072c02903fe0f5c1118e8c80df3a3c09a8e8501ca420c13c8029050609fc73f8e8100de37d41348201044a1cca134c25f03f218843128269069a09326face85040e07fc1188733844e378435fc3d71d1901be13f8e81026a03948418279005201bc10381ff044e41ba037c0e5050639fc30a827f1d0204d474290831b0a0b8c34184b31e86170435f8de10e6601bc74446bf87963a0c831871a826b04d4747828304fe39fc7888e80826b1afc6f08465004604d474746bfa3ee420c18282e3005637d474486bf08ba39fc19a810b095e0eea6fad1f705c63a3c841827f1bea3a028fbd08304f2008c014820703fe16f47478e8d04fe3a043fb82251d120fa46f040e5a10609e40148e8f04fe3a048fb81ff044e08947468de101ca4cfe1f48e88a5c7119474251f7a1063a3c1418e7f06b2499a859c5790d75420e73e9065850a3a3a71ec45308b2115c7448e851d0e02043fb4df59b0a0f7474191cf07a20fa41f38e851d1a3a2c8fb85bd033e0efa663c3e71d151cce07690b2846308c411285c687a7420c02d8e8d20960f4c38a8e8087a7117c07383d31d1615f424992e30c4e0a4c32c43d380d23a1484183d31d1902be7688e7e80d302bc00c8cc71d1a419400c80691d020dfc743807906ee3a0c744844f0e660f647454733a90e010c73d80d51cba4dec2de8e8f1cfa190c02b876506ce082c3994cc7815e0ddc7418cc707b63a22663c0af01ce526a057c46500b6331c1dd84f11d1602bc73e85bd1d1a412c1f28e8901ce4cfc9c0413584f209fca5340af88ca0eec27e8e7709ee137c6c281351d1238f406b80af1d1a203474782851bea39e41998107202502be71e81351d1211940218e7b20965254057827904fa529e8f28e80815f331c2d584650776137c27e8e77032a035c8ac8df51cfe02bc73c4e3d826a38f2a4ac20f20e23a0209ac465077613f474780431cf639dc0ca94950269035e06980d7294d093e0df8267049d52ae79d8254a953035406894a79cf6010c6f045ad84fe16b2a52c3c11d09528e2de8200a9431164747549f88b2115c7428aef1d0d16b632082a2894311b4741446180c2412c0618ed104f20a441458e7f1cfa3a040dd85ad03da1c7c3ae83e909423a2430484611d0d52760328de0a92f1afc73f40e5a09609e43fb8e8500da0f5c6f0406d81ca0894036549184521c861e78e8c80df01bca4840438e423a0ca4b8e8d07be010c745549b80324202a4ccda71d0d525e07191468b5b16b474752b99d1e030405a845308b2115c7448e851d0e0edc95c859727b202942ac8492a57315948555265a102378286ec3e71bc1303e0818c0e9dfb03b471ece890efb114c747471b87a23a2235fc2831d1d15be09d8e76815f0cd480f806108ca3b440628d85015e3a040728de10ade465473e456fa0aa0acc1468f450602068e2df8682815f0cd480f84651da236140578e870a7e4ae485e861521b902be38d8335203e119476880c5051e01546c28079089e1bbc3be80af1d16478c2788e831dfa0eec1b983f7005a181c12a40af818a01542278079015e1c4419a807f0ade1afc0d1816506c23c849328e3d002a00ac2cb8c4e8e3701546d38cc71cba3a1c0158e8b1e42059435f413589be04d4a4b85ad21063a3209ac71b21360bf409a5497850a0bf40f7400b801607b2a4ac2092701479602d80e5018545961e883d51d1215f47454ec1a39e3b02021c57f23ca3a148b280431d19479672e84f123ca48bc293537b832a064c73b937b1cf1524e2d88e8ea9230f14741548784fe3a3a021c0e30086419403294871d1145963909164a91f0f441e28de10e423a0aa43c22f25db0f446f0516587923a0a237c46308dd456603b9158860701446c28195032639dc73c845f0afa13cc02e807d020215ac735853d06060704a4350a7841e08347468de1146e420c7444a37879e3a341e890b11bc1116e214845a837310a474140078c8216b4107827d037201dc03a80071cfe39e485381ed066a0a3c12b871f04a21d743038634837309f402b8a370dda45940dc81bb0f4e095c73f86351c36430c3038331247d118623080610c8216b4107827d1da239fc140871f0eba18d430392ed08523a0c1f191271bc1460e8c18e76a91b361435d548b828204ec27980151d16) (ReplayFast.packedGroup 6 0x1c036c06d06ca029c22a81351d0d029e02b80d71cfa09f4a5480a71d1d04d651b8e8908be01a46f083cb22ca06e4246406d80ae035c73e806900d9035e14880d681cb09e49ec845a81af017c02b80691bc2035c744913f1d0e04d4742821701c904d606b8e8900be1174061802720963a342de803e81cb035c744805f07e2117c97380c31cfe3a3c30480e508be0a22072d04b1d1a193c30d822310e9035e02f80d71d1a412c0618465079e3a1206bc0e500d2035c6f0405780d2378474080571d1a04d410a8e89032639f406bc5bd01ad064e0348de104223a0409a806106e6064c7438081041d064e1b88e7f1d02064c1b98305026a018402b8e8d07e20a2c06188730b72187c747860910e90dce740846502690dc610a8e891d02015c74680691bc248741ee8e82860b3a0402b822d1d19085674080571d1a195409a845d1d1e01848d28e7f0506016478c84170326523421684351d0e3a0c22b860906e60fdc3bd87a70c7504d602b8e8d1d0a085409a86550513123c02c80691bc2523421a83cb1d050a1e247805920f509e6214848e84d3152c1cd423180d209a210ace85018202fc05d80691bc20f448d98e888327064c73e821529263a1210ac4650b560a2c03080c3004e0ef20c9c5ab00ae3a34113819322663a220c9c5ab00ae3a3411382891b3e03940348de101ae09e202bc19300d2378403080568327412c0c9820f8516030a0dac1c70401064e0348de107ae4b8a034c06907a604d60728e888207001c09e40e5946e3a1206bce5d198d035673f8f211cf101be17e871c80db460c6f04059891e1534249405787ae3a1202ac05507963a1202ac28929463a34036904b1bc21fdc99f4009a17a39e2003c0591d0a528474780d700ae39e402c8e85002a00740818e8123823a24003820907a246f46f0400781ae007402b8e7902063a048e08e8900b23a140728e7d0b62035402a80071cee01bc0048195291e39ea081c0591d0a039473e85b101ae035402a80071cee01bc00e8023214e00240ca81351cf5035e02a80e51cfa016474280d71d1e16c4145828f1d0239fc8538a3705023a2438f876f1e5a0dc474390631d05035e74780571cf214fc743852b00aa039473e80591d0a16c41fd8609051e39fa02ac05501ae52a474481931d01015602c8e85000e39dc2708e8b09be015c73c801d004601540ca8e7b020604d614f8230820715fc05a80c10ad60d5c0ab81b480ab001c73b80e51cfa0bf4747805501ca39f402b8e7900b23a14037801d0b62040c40790a71d02470474483d10269040e02c8e8501ca39f42d880571cf200ac03b8079108e39fc74384630a7e105430a85c880ab039473e80571cf20164742802b0182015403b80791cfe3a1c29f84151d1e185491e405582063a040728e7d000e39dc02a806f22a61c6474780591d0a01bc2d890a703dd040e0728e7d00b23a140038e7700aa01bc1438e8f1cfe16c403b91131e9d039614880e50206378402b8e7902120164742802b002a007401180291b0a52440ff8201189e16ec390410380b23a141e880e581aa015c73c80591d0a001c73b805500de03c4015801d004600a4744829f08be39ec061819501ce378407284df09c23a2c2be856b0a5614fc743807906ea1b9c3748777006e0fd474184171fad039602b8e7900b23a140038e7700de03c4764807907963a1c741853f20c5029e2d890a70013127400483b080af3a3c0538e7d000e39dc0cb80591d0a01bc2d8845901ca015c10a8de081cb03540038e77014e39f417e80591d0a116408140a7803a008c05380d729523a2474082892365029e1488075000e39dc0cb806f0286029c10780591d0a03c4014820704020bdc17180e522da042c74484df09c212cc745822588be15f42b5420f80b204cea508e84814f016474280290522035405381ff05ee5284081c0071cee065c03a806f01e21ce2053c143000e016411180a681ab007401180c501ae035406140a79896170433e810a80b3001c73b8055014e361409981031cfa083c73c819700de01d42de8e8d1d1e01640fb85ab003a008ca42822484f3117474442258c7211943ae80c3018a1bba107c1070212068a02cc059000e39dc1078100842b0a2c1478e811cfe52a41069158841f016417b80292795040e0038e7705fa0162053c0a700d23782053c0a7089a04cc02c82f7004600a408180b5041e3a3410d82151d02467c73e420f8b7a04c61088e7c820708240ff8e7d041a040c74040a7814e02b422681330b56001c73b806f01e200ac1dd84df0262426c94b8e7d0b7a010e7478e8d293e010a0c9c01d00461c52099c02b077a016417b80071cee00a4060820702030bf473e405988ca00540998e89291200ac1dd84f100b23a04a54802b077a16ac1dd806f1d16040484d93bd1cfa16f41f58e8c80b304cc744802b077a0eec00e802300b203b43fb91a5257104ce01583bb020b13c4745806921b9040e71e8e8e8203001c73b80f109be04ca02cc28b000e39dc03780f1005600740118d8501861fdc8f280c501d23a246f08e7b032a1ce403a8e79020e04241f4880d1d19001e7478059000e0a2c740400780b2001c1488e7c800f016405a8015000e0824106949c80af28dc3758e8880870fac74540078056001c22984591d12083c742400780ae52a402180590202)))) (q (q (ReplayFast.packedGroup 6 0x9723a0c5e90d3a0eac2c781e90b6d1c8e36484790e451cf615d8ce28e73338c8da47338d26173c87a472ba1ea1a8c33788d48e271a2438947218d123d8a38fc6ef250d1c762a78dd48e37052443e47178c56022238ac54f21a91c46080839e8e1b0d1440347058d0e17442c7909127891bbe33285a28ddb0d2c40340d781ae4082375c4a526b2471a374c5a50e821832373c56701851b0e12f861f0c4a415235fc54902b24fc233ac5970b36095231dcba124ee276231ac55109a9185627f80f90f9d1836169833b05e106d618382910369081e14882068bcf43dc38285728b5b05240a2456f8d6238e229fc62320bd14e63dc873d0cea169227ec2390d851386187896e8943179c1898992893b06548b7446189e6050222dc509211d115e22b8a270672289222bc343067a296a22ac34b067e2cda225c061185d10c63448d96885b395420d8e5287f30f4c1fc8ad0885300ec1dd43fb802e00a409343f9871e2b321fac11d022e462a1ebc04f00cd0f4e1c98acc878724ac4ee810f12f90e9e06e809c87330a441af4375831a011c0c54373809a01240c7437184724f1a1b2c8070cde168a182c0ff25890c0e3068f9106550c0631291b6853b0b5c780910285130cfc386428181f6057213cc04725fd026606e80470131099e01d83be84c740fc3a883688483489c11885e50bb235ba118d227042a35da10dc6231e4d08569138430841f01dc2f2936a83df00b4901825283bb101c6dc41c58be6317202ac59f00a906ee014801503c106e643185a4832711d4323414d8aa24dfa09ac627209904ce1568658826318a415b865e825f0e648eb41058cd6199c38941038b320edc2e041018056006409240e9a0ba2772072c08108c6030a06bd47f07ba398206ac5970bf5033e2ce941e819336246c592a8818b03b483a40af871650ba056c2d306923f0411c826302d60bc2054c62f0bae191a053c38b0b51028629384d6811b0ac41b640778bca16a2036c343251d01a600a811727e1015e31282470c390156203846880a7188c315825c8087038404b40318d5e1a24a08400b8c562f3a004c62f0b261caa003c0fb25e10016221862b2156151c22540038c46097a000c00505ee010c73e90a300060002002c00100060004a4b80431cfa001402b8e7700d237840058009018a001c0e280531cf24474018821f04ce0772029c3351e42386c85e85490119010e8328000800b01a46f08131000a014a005c001001203a4001d4871d01000600480010016000c3be8ef08017015474080691bc208340368e7c8007000403480771d0e39eca508e8500ae39dc6f080431cfa000c36886f5225a42346d384df0b56002c3f7407788ae3a3a001ce7b008639f402b8e7700d2378402a800901de3a0400094a11d0a031403180a700063a0c83492070b56137c9de909b0fdd010e0348de1000252847428009016a4264021406d80da000202ac055000101b600480b500d2378402a8e8104363a3484c813280ab3bf40044005801206f410480b3016201a46f080071b0a0c0476082171d0601547404001801202cc05880691bc2001c6c280011cfa001410480530602085c74081bd00da015474140538412441a002c0c9000239f400280571cee002406280691bc2014c8858031000600dc39c8e8305ee02b2002c0071b0a01dc03c80751cfe3a1c73c81c5066a386c93390bd0c4a14e435d40018462015c73b8009018a01a46f080531b06361c0578e8101520d8400086d10dae1b6405087110d8e39ec14e8195019e1d941a580751fbd00061188009018a01a46f080630192000400240a1a25a1bd402b8e77001201a46f08007034e028490d80d4815308c405480050193002402b8e77032a39ec77880691bc20f74741948f07ce3a148f18e8a800b02bc740823100ae39dc00480c5016e01a46f0805322a6442c5f08719000a137c0f683ab0b565292054c0571cee002406280691bc201dc03a80a91cfe39e4064812e815f015c73b8009018a01a46f080e91cf606548ca40ad837a002405a80b3016201a46f0800703fe00bc1bb82230d7e3a12053c0691bc200dc00480c500d2018c6f0406d837a3b0202bc10300ae01a46f0810309e60f54745400980da3a1423280a700123a240368e8500d237841ee84a0814f0024744806d020a3a1202bc4fd1d0900260368e8500d2378402b80d71cfa0834a5480090b5641a47418037014e42743bc40a780da3a1422e80090b560ef41b793c9015a3a1c7478061015e3b4473f8609014e0fdc20b921109fa16047554009815a3a1c747806d1d0a117403080af1da239fc30480d71cfa06ec053805704fa01a46f0820d000e0a0438b871f22ba1ddc3ae82410c6a0c9c31e848f082e0fe4295814d001102be0368e8508ba029c030805701ae39f413e80691bc20834a5480e522b202ba072c05701ae39f413e94a9015a3a1c03c80691bc2014c053806d1d0a08342d590691d0600dc88540ad80da3a1422e806100d237847688da701ca3a0c1f08aef1d15029e0368e850efa3a240538e8f08ae5262053c06d1d0a018474784571d0e44fc2268ed125724232036c007014e02b403640a7800e029c17b856f014e035c08040a781ae39f451b8e89292601a46f08057041a09f40f7871f0eba029c74783cb1d060f5474583031cf641dc31e8638814f) (q (ReplayFast.packedGroup 6 0x1c9411985cb109542b68568852914b1ecc45250ada11e42b428091391ae7143441a484b91561fcc3dc88411ae63f541c8884b0c4620b2856d0991052018402d801d0022456c092836d0afe035c1c591291ae54266847909910a642b425191390a0242ac8698021002242bc1cf50d3905202cc44b929ea15f200c8eb838b1ae720846b98840a15b4264847806100b600840088527259e0bd434080d709ae15441cf509990a6423c84c90aba13a20a4853c35510414276186881ca13320a40598121253d423e84c8829003a0044847915b024d4266847806100b6426484dd14901ad4266414915b213236fc8a48dfaa13320a4030805d05ea0db434091af0a49423e030805b2292420e29480d69bf7018402d8dfb1e123c0c1e58dfea05b40b402f805b1f4e41de1088e4aa0bf214c810905ea0e33f8c0f048ab91561a8a834c8290022007c392836d04e20782832c0110d7609c40a7505f8626208282ecda904b941563138724a05b017c02d8ff7842e3fda812c3cb1f1522b6030805f0042004434682c3205a04d41cf8815108220b41c888ad0be64092456c82900be016c008801f115a0862812d123204a3eb281fc4990dc11c7e1c9858f0e3d40ee3878828a05b20a4059805f057a17e455e502186aa20a2807c5570d753e0609093d49aff15146bf4e5b82421912452c6af100d22861c58daa913f163c7c04897824233bc9ea4829913e44a444b88292592214a44fc81d1052225c18b8852912f396c894805d00be48b435392b126a60c1c16790790b964b3c161851d115217dc42288970d162094420883510621ac42c784990d32403a44bc8a1114a225c44f84990d321a1c2c786b1201f0e4c88d4e5b9042210483c86a71cb617dc030805f00ba008400880bd0586147489183a110620e4c8a74e5b9052396c4105007803a00445b981269fef082c71a4fe38c521c927efc62f0c8d3f662cb85c89f97163c2e685a29f83013ca014fa58d0e4a9a398d373160e0d2c52240ad8f6e1f048b487310e8a02b27cfc5af0b9122ae34a869711553e5635c861690d30e44042847110d13bce19e833f1471177677985dd0bd235c2779caed0ba22bc2757c4031cde4b0c8114ea180a2053a731cf9f0422390a70dc22326d119ee147867a8263172c0988aea9bbb1ac48494403a31e100c7314d738d2e083a13dc34904f519162a984dc89ff386c27f445186b6195c8d9865882d700ac00e84511005059e0b3816b02d23bca0b3c00102ce3aba31fc63f0c8a401a6a9cd731aea17846be4d2d8d1e346c6ee445388a6403a66dc73119b5340e19d8b2a95d717bc2f292230be22baa5e9cd5323aa34b21e4c3c917a51e5683890ad06d90a0e80d9027078a40aa13dd2c1021e1e52110c22122ed01e603c8ff705063f2a03cc27b04fe3f62039c07300f23a8229dc53b08c6340a7c8c6870d1234ca7b1d04309b53c06a0f90d8998b127c66244b38d0603d625984b1005d00e6065803901e90e161c28f0095972bd4550829915953d6e280923a9ea7132c8434f4f8d5e48c2793c39128813c864e18317130135ee6a783ab1af53c76293935e848b18942cf82450c313c662be848a848f091c8f34efda3320642778c50713c13ba61998ee89cfb163c73e4a258676289276ac30d12e53b262ce840b0c3d3aee497810f13013aae1a58b2a9d53262c4cd85071319096e7f18ed504b6400a320d02d0c8240021d7c0390196096c07ac0f502d60eba747c68305ea03fc7604e8d81da124a745d25306d93a2625384a918293a1e1ca933b21513a1633f85c29d07111c8f9844087db141485d92d907d91ea63d485709d0317442c793c49cff10a42e44e7d8ba6168a73dc509093e434a73cc9790a1e25ca5d5c6af0d622eaa73bc6872431394e1c592a69c7b1d643d293f2806305240184e3989361b3270dc3770ad20ef26fac4750c9937862fa8acc9bab4fcc946919c8edf17943b74da580264ee26cfc47924e9365e7ad89b0958b17945624d8b839e075c01740c7818e3e926c4c4a31b75361e4f18931021e260a6c2cf530f561a241c784710a1e10c42bb816d10b1331e66389bc9b07270c4a68315130135be9c584da9a831df45014d0b940a270c0ce892e99c735b49318a928f2b1e541784cc7928e0c544bd4a67a82e283a33dc67b0d0252aa525ca4b06760d245334b9b8a2a2e6a62ec67f24ce170a521ca6118ba290a65fc15b0a813176530833f1759041e083816082ef05dc1f64c5188f211cc68546c38b2e1b0a3a8c53f0ea11fbe18584e088070f3c75d43ad88060eb233cc6790fdd30be3159156983b095ca3a4be18aa243a204cc18101312f3e310825e9743128c9f046e5804e1b925c3c69323b919de3448676969f0b8c60e4b17868a49a2577c28522a12b368928c5c94b700548e14a378d2232fa513c6211a8121d67ca8854897f2d3c25f487396fe2e1a431c30d162d211e1709378901f1794970438186ee0e0426d460f98a2183a3fbc04d21d503de0cb80f687ab017403f81bf01f20134017828f21861b0419880cf0279035e06b947f07aa0f341e38e5481af035c3fb83e107b2397a3fbd00907ce394206bc0d720151fbe33f82668f4f047c08c918a8efb4b544e0477b872a14446d2476f8d0a201c87a87b30cd222ba3b2c1772075199633290a88ebb18a40444751a8ce) (ReplayFast.packedGroup 6 0x2102319c6a51dc6071211bc2370c523ff424e828f0c65437e16090dea26715142a04faf8f923eba895c68f09464eac24e47a38292127c3d1505d8eba4172894c051200d4176347855320b9429e85390b6a24b189c56642378ac208da891c5271b2144762a28fe28f471e8c7d74fc18d1e154c0908d731fc61aec12e86271f82437429384a309b64e2c88ad0bd28092106420849ca2270aec15580c2a223128c84c456f853215ba318c2390c6137be085812f005d107e9c9835e8567136c25484a703b6074c01742a5854a0acc061441d8ad2030a20cc1470c3d007600e841d0832107c6f7510b86764e9a881d09b0b9143de1aa943f20a543ae2ae90bca1d342f40c750e3834e3d8a7e0c5531b22135c26e84a9094e42f47e050dda62a43662b28526a1ab158441050d38ac2414a464c1210c8a48a402888c8a1974e1c1cf4fc19f820e7a857c407000542b60908ceea15750dc2144e7f8cfa1a0473f50a7837605727b1c56920a500460088f628967004425940f5802203d2228c01108a13c060088f008fef00443fb4e8980223a22747c0111d1d362e0088d8a9d17004474547a780221e9a38ec0110e394276008932881cb0044072430580220c1284dc0112315426600891fc87eb00441fa41c58022071214ec0110539423e008913e9d830044760506980224bd2833c0112901313e0088c4ea0cb0044888505f80224a22829c0112369410e008925298b7004462d45638022158a693c0111a4d0d3e008834e97b300445ec47cd80221f325fcc01117f140ee008925095af004456b4be780222f9a59fc011167d40b6008932ca043004490946e580221b92768c0111da10ae600882b888d7004423546fb80221bea14fc011053d407600890ca81870044061402f802200ba803c01120853bf62b285569df718a456647cb8f961f126fdc22d0cb537de2a792011b5208f2408c8110d9936fe83d853f02f11b9e2ae83a283bb00443138ffd03ba36fc6ea82430572437c3734dd58c4e101c0ee828f25c936fe00880c1016e1b9a6b9c6911b5114ce2c786990a650c0e11c830299b708e49364ccd84720caa47ec5df072a23f44704c15a1da303e1b38d9c981b085c7174bd78a8e4dfa5e7c62b236d2ed61ca8d8d15371eac91d49038d220b5c214477b872a1dec47ec6690cd641442d148e1a68a49c211bc011046e120c3138bb491b719fc16d90c320cd22b60088ff1056e189c32d848708fe46d2455c1491ba904d634881349153165c8cd48938aaa4c2243ec67f0c3121164228fd490a741e4a218802909f0b3c7a0484599b61f02319c0110ac218cc5da4841851e4b9429d93aa893b36e424e9066907b18842cb8bcf105a4fec836853b081a17d42e4886d003251b241cc5cb25351ce60088738906b452c5824739a5121ce2418c02917ad20b683792f720da1b0a414c08502e520960d38556904300448da82bb1d15207619c8fa490331a045864335902a0cd49a048158c46101c30d4811821a1fa23f1c683028f00440a347dd8022305232cd0e32339160600881d1182a1674259449d8b3a4c5a216c6210cb102fe2bb87e3208102f61a2887c81670e5c31a4061837e4f42010c011023a303200fcc0f027900762168dea8023004441a8021058602f2008c0110042007428e80bc803b41e401040118022137c1d18020802300842c09129115a160401086a70fba41e434680bf01660184008801f0bfe07841438815003a1274340867f10d9007641480210d1a007400881ab0b0a049c39290650c5640b4427847310591f7601088290d4e172c0ea922f045a456c420855d0d0e21122c0d2cf0b020084414801116e6153c0d5915b1db644ac6fe45818042452483c8011003a04ac34680bf0166007c6df8dfb103a22a481d828703c915661e58fb08a2f164c54d449d9052008417a836d045a41a435c854b200d016e01a849c804320a428b80b300b61a3c2a9802103561aec44981211dfa225a02fcdfd0321008641e8853004220a402f82bd0526213c8a185eb0a2a19343ee878d0d461a5c853405b8ab214a401080bf1052017c15e8e8d00c2016c84d455990a620a441888110b02145c41481ab0a9e00742ac810d203a062a408c8531062144c010882900be0af442785eb0a2e06ac2a782930a4a20d42c5869508ce3bec95945598a260084414805f057a213c89488210d2e4acc3f9875f1f76156441c451790a6017c4148893104a44a4410869700420ac440c881106960af4427806100b608b442090531062229441e85170a9636243f08df70e49229628a9334912742ac4294825a04220a44298811112635cc455878d114a1ac41a88824914b0084414805f0562206434286ec91270084414805f057a213c2ef88409097199c33886cc903b02cc2c481b08b0320741aa92be80430084414884b0b020db2422c819108a210441c88111b8a0d2c452484b8042212c89a80db1999212e41e805f279e172c414802108ce02fc059884b12062384249850f0e1e22140cc91d090974f3c41e85cb1052119c05f80b309261c3c2fa81990a2a15dc3d6878d0f561d7c46686a311fa236c335934a80bf417c40a405d8c4615343924021a0be423c84c90ad10a63fa42a5868f00be017440a884b213a008426d922d257e224a010c02100220e7c89586ba909735cc02f805b1006))) (q (ReplayFast.packedGroup 6 0x1ab49718d9314ca02146424a998d2a1a5c4c64641a76e0d1c1a08a988c7f18fc3204b618356153c5b0823e95ff340c57f833d1751340e1a38d029957126c33b4b558d3e2d541a18bdc994b32ac2e78ca4a52f312c17a4f339e66501a597d29714c60d2c5975297867a0cfc518528da51a298c1a28c7897834a5c63c833b17814aa64b1833d135122c666b88b119914a3e12e9042a51b0ce419f8a70a41b1ab44cb4a87a41a27fa164c2c9150d49562a7915b0562482631687249ea33d444cc51f3a5b20b3613782cc9ea30c4c4a64ef1a136494a57cc13f071a12a49144a3d9de227ba510caf914420cf451e4eeb8d621ab460483511835311e34a8697188d35861688c0a9aa31a047fc8e8496f349549044a87a3f608ca46bca8716f2358c6a888d71ac13a9e2b491f296634a341a1833916613a667758e991d4e3d428f9cf63034e40b2821d2f1251d2d1633586970d264f945a28c2898871584821902c968b4d3462f4a958d26310a475ca9511d6173c97f4a959072264c2e788ea89434aa42508a7091d720e42ec88ea94e746bc3f44a33943e28cc1a18a72943f0d141a58b44943b287c1a483471439287e50f834b1529429e16c90a698af33ac1888c56825b3ba409682f4a3cb0cf463b4eb383b207445fd4c1d872a19da5d7c68105ba1f3a583d2e7175e0cf45834bfb97f2008417a4b1197f60d0c19c8b1097f72fec19e8b1295f751cc60e8eb315f523be4778988a35b0bd48c0c1bb28ed2be61a5833f15f1444616a830299531ac43568ca898871a5434b8c428bb30c444df42918bb217941488a08948f4b3c52350c181ba09da5d0d1fd1b2104067f4810117413f0631580da9e5f266418889c29cbf4e444cc4291852246ca728c68f222132be8d691811ca20f6c72f4c7f92760c4449b4bc7926e0c3449a4b4997f22af68d782f485230a442f28abc89430d2c5a1429196920a4482484a085232d2414892f50d3e3f025a4d04b0b962d2425082bd0e1e06b40fb80c3090219725a4c5cb09421c3c84f9152966b2d2419c834316692d265a4833d18fd2f1634f8ad9978a2f1a562c6b10d5a32ba25dc671097517c61a5834714790a468d98ac5260a179441c869f2096172c56692070d6e189c8e1839b052243042f8931507321f3428f825d23ca47cc2f288391e5e2b628f2c2d9066e06140d1822119693cbe2f292ec95b32c7c6308c17184e315452986ad068636122f8c5cb20962b3431386b7260a17942f8883923ca2b6434b8f2ea62b412c2e582bd0cba0a7c3874f2fa3860a4457083f91ff23cbc82353058bca46928f9d1f318694bfe18889bca5e30ce41a18b2e958b179456285130a2a157c6955207a096172c77d4ac58bd6179450692f50d22179441c869f2096172c2b48acd0abe189c2b2920707364bc429492ff158a427432e8be301ce02d465a835f05b2068c11952ffa096172c80e865d228a1c3c2504ac586222b1297ac5e510724812978cc3518c2315461393f518994bb6186931ea3cb20e42f88ab0957b20e44c9831123c907de05a81f7157947ce18891f2a5cf0cec1a38b2e894320e4250940aa5cb0ee42e34201837a0802971c6b10d5a2cca6cdcd9b27d14b8607e8126956b0cec55a52d9809201340c852d58d621ab463e4b098562456a523cb09067a0d2c5d8825d148d4b3e1a3833b06922cc412e8a32a597144c4f052c9816a03042484c8da59625ca644cc890a163232962c92b033a2802961d30504ed4afe26686baa573121c23f80c2a563432407e51a5a34a27a2954c343068a28c2953c9dd0a0e27aa94bc33906822eba947cb43067a31e2946cb45067a31ea944c50b13d52f6ea3c90c917b5484e18b897c97bf0c5c5ef445788ae484c19f834b164d4a0e01692778032078204dc015013520e641c85e50bb22822651c6b1194549c623191fca4c74b9430d51fd894a15148e0ccbf01f6150241cd1b323fa470441c92632096172c9a881bb26c2426c2e1526985ae4d849135265a00e1a0a931c5e5250625ea929c68f094a1a0a8ffc14923fd494602084da8ceb0a3c33a523d86ba030a596c34316591b9600c86e4a44f0c1c911c2d7027a03e417a521d8a1a25028d7c123235d48562a9867d0f4e135a909c34508ad481e33e84f70b8147f68e08ac50636502a8fbc6272655474601088029b13046c84d4ba19742362289dd13b09ad2b162f88ac4a38346cc2e591c1057a515c8e6836ca38347448e081f90b960b5c91285c6a3e7179466451e58bca26f26c4c39f1b1113ee33e84fb0b89478e4b9850712e947768e6870ea3a307e42e591c38b86171c2cc85aea3831794a0b51bda3762d3a8d9c5e5236545463589150a36b281428589eea36717ac50651af823600ba8d2c50713b5467e08c8010a33713ec3415195868a0d245e04ca38d5a328a5a7cb4f19c9463e3f482d903a207640ea8691060a463c84c83f50b2e046c8b2518f860a1a0a8c5d3dd061a2f1a8c1d15d216d45be2569098a2db363c1a79167835a0aec1b6516585b2076485b87e922bb03ec0935159a00e02ca8abce8909ad454e15e87370cba189c8a25151867a4a3a8a7c121215a48a28a4c62722d52f161888bc48e3b06ac7e7871ca28f188c8b551438a9a3c5a89fc62101b544e61b6909f0ad503260ce808501913e263438f88a26b00ec40648418c42) (q (ReplayFast.packedGroup 6 0x2fa61c69259027d299622881d514ea2cca51aca3506960cf45324b3396660d2c19e891c9667245c19f8954946b2ccc19f8a3494eb0d442cd48b1a7c619ac986459b88a21a7c0aa81d5116229d4280859b08ae1c9c5f48b2b06860cf42888c768e4f0484393459b8a0251f416c8d8f094649342cc859b235e13647aa938b0fb929d645881d508a20a4453a825d0f3e30045958c7d1006410c0868fd520b21efc3358f6e98fb11440ea88b114ea0974588869708a207544588a7504ba0a443cf8c0116564f8c8214c01a64604848568b1127aa1a5c1c5942f208529d60ea815508a2115c6008a7496770d0c19c895496572cac59d833d18e52cae1a18339165530ae5ae8343199130066c78b189163157c0aa4811862226120aac451052207540aa84570f3e22c4408850116aa2d1e09090ad189105560aa81d504ba11449678a75a4ca293e48f834b12ad28b6527834b16250556228829103aa055422b879f1162455c40848b185ae07e44018307022e04f2408d043180241623cfc79f168e0cf463e479f86860ce4599415583aa11440aa850116aa453c35fcac5047b0d0c1a2891682ab114496781d5052208f40aa86bf02f2368c6088cc919ae12644084155847a0b646c781d50d7e42b40908be1216e05543ee46bf83aa11441488a7509424b3c9328c1120b108f622892cf03aa0a449388a2d047a30ac96c8c110d461fcc3af879f05b232f466488b1021a076485b86bf02864fbc30552d983aa11449679271145a0d0c11e8962985733d42288343185528b622892cf052229d42508a29145a3044470921f96760d2c5364a2d86860d14516921f28a628aa967c2d903f2489a938d3bf03aa114451484a108a2075453a829124e230441c8942ea4e311440ea926586860d141888a22945328a4535834b167128a61a18345145129d69328b47069629d2932c343068a28d28abc69f0a02340c8a78bdd06723aa64d085071345340e681899d067e247a681c34506722472600c6950d2e304419c8c0094bb2974638833f14d529761a2833914b911460ea8450988b19fc6228bf8881f47f4938840e813302641b6477d87260e444e345c78d22076ca30445188a21df416b81f90bea171c91291c298d73a245f08eb288a31df42fa845128c6311e15e829f853e1c3a61dc5f5036203ac32e429f86ae0a7c32e4c0b8e1e17d42af856922a52c8e1c98c20909f1a7c75444518efa11444278d8f0f992b1628689b6909f11443be855f118111463be8451109e363c34f85f5109e4f5c12e82911a062b3431392ce957b166c55e445188a21df42fa82911846230412e8d0325cd23062fa8399238511463be84a30bea1a442b2884f1b1e0b6412e8bf708a24d9c140815d0d7235ba427c5f5073250fc1af85c7159a02d45f586272421029e05388968efb213c16b81f9060e488c3be884f11824b2c16b8359158a1a4444e82910d0a43d43f6866b0f262c8c4018eb3021a12f446f4b2385ae07e4183813928f1230642782d703f20c1c3be922305ae07e418382bf0b3204e442887dc909f1df48ab835111824b2c56282910d0a43d461d8697021a31ac5918c0b109e0bd2460d15728c60d443be8ac521aa0a444608c47236a43d2460c8c122af1df47974f6ba1364992775cd8f05b21fa408d8e5098771a1440390f50f1e19ac34b84bd187531161db85c898133dac255909896330b5c0fc83070d2204e444e87dc94af1c748b248f58d22112c84c4865a8c61f723bec8650efa23660fc88bf85ae489a432c55f0efa0d64971877d03f20b5c9828691113a0c1c09c82910d0a43d4403866b0f1e2194a3c88031d66043425e933511b121960fc82d7260a1a4444e830702720d5434293230fba4cd447a88bf1b3e21923bec77d28c643541a8836114ae4c146048eeb05221a1487a866d0d2a300458c8f41188930263be946321aa4c141a882910d2e4b8c87a477d94ae30243be8291163a1574973920d06224e5a3becc2304ba0a4434f852725ce06cc3be4d938d022f840974c5991023acc1cb88969813295c1488b1d18124b9a58ec50d131a0c444db4a73910204848ab4a5794ae518c1a890d5260a4b62460d4630ad20d4487b82bb06da066486a93051b12159464c82910d0a43d434b88c1180a2c744278c5894af29cc52b855f1b25404e16c8db18d2207640334d9385b21a7c9eb852904ba06cc1488cc50efb1ab46d8877d02a1295e539855f05221a7c9eb852914ae4b8c98b90f50cd61a5c6c98eb31b6b0edc5d74a5785221a14971880721ea1ecc34b8db513164c9c52b4a738d22128c8098d8f05b249349bc859914e5404e98a84a30242154c4408eb3005600645f0901327e14c562af930505221a1497193152782295a98bd0f50d2e208a98ac29125c6157c982868521ea1a5ca269314825f0b6c8d7812f17f1295e62c8a571b3e306a98acc5514a6367c60b53058a2a054297acfe51d2a3f1a978c3af20094bb618889c0a5b30a4434292e30d921fcc99a92d8a5cf2a6487a4cc5a1ea19ac34b8d929987331466152e38d621ab44d64ea997ba0c447544c098d621ab496a831118114b6696b8db50d454b3e34288070f661b243f986a30cd21a5c6da898b215226226dac6971325364e17a810d266a1c4c61a4d899d121a4417a868303b23622681c1b30d5a35046da4c858d62) (ReplayFast.packedGroup 6 0xdb404b85850d7618b422183fd10410c0e18192a6819b0e8c116836d0b120d8410482eb08f6033437e874f064911ee3a58324819b0e8c1b081d522ce014404b820905d60334181c6d70e9a0c92066c39b0a5a105c8b391ef245e08241d0802d005651e40938207045a4a9c2808821089a1e2411682f5059e2fa40ea9165025a079c2b6922f05d637941d780cd08f6164c3e5830313410ebe7258e1d1c7e0ebc6ff4de59bc637a490d8de49c8739a472186091ce94aa623c91c2a54f0a84063832300013e0e8c88f8288db1f84232846c829703b40a552718c5a4dd422152658c5a49562688d05872e3412818ca070a1227c27b2c48b1eca190e2a88e890c6a135c1cb811b0fb918fe31f9031200a190c8154477818202dc84f8476a2671a446c782d90fd243de55e90f69fbf1a447ef8ee31579444633f83889fbf172484684651cfe44cc2b54abd8cfe166455e4ae5900603f4a3c495d95aa0fcc572492393e240fc50745d78bae28222c9c9eb124a25744c689a30b2618bc1a591108f97126437083719fbe258c50489a90f960dc2181c923067e48bc0ea89dd12b6164c3178302918f0e4c99d88c696c708e45b1522788be4792906c4711a31479674692af06d906961d581a4a38750ac3264b3d8d0e2cf283fc2f5009a41fa8b6c5bf060d429e3f482d9050245b4853518f8726511c943516d84da0cda8abd09f255d453e35382d726a207841119226a21339741c450f7898e1a0a879c6890fd61ef41c985a30ce63d8286fc9df14163f7450150ada6763f2a1f6c47307d93fa62a6851d05861a4483d856106a246b403886810cfe3a2c829848501be21b4846846d088520de2e6858f1d0d0fb61c783ab07d9156e286883686eb05642a78b0d0ab603d437d83749fbf283428b8a088353120c0d44ce194e205246704c53894a314c1bc85409d7f3afc84d8c4e99b31a4c34a8cd8820b041487a4c1b83f217d48e14ab58d2a142c87a4aa5956a2a925c8c6b11b3922c660d88b117213dbe8848097090a162a5a2cb4521e92ff65ff8c05180e1dec5fe4f5388ea410275dc07b016202e4755c2cb04ed2d065958511165b2d0419c8b2c92cb127c4b24e15a13a196a661c38b1afd0b9e1738cc29b7f1ab42c8911a9b470a0419b4b41a3ca2d02682c12f05e9314e2528c5280ef01dc682899680ef01dc6828da30a26262a6d1cd05130e01dc28082911326368c48d83452899368e5a38b0e9a1f0d041a189509a0b0c44682855f1a1d34166828076945f0d141a18a2e9a6b112c5d74d0f958a01da682c515137531061a28341123102be6c982f480ef01dc0578b7f130d02be03b80ae968714a43e74a978a522eba439d295136902be34f8873015d28b619c8343152d20a62508a71168620a465e49c19c2a349c00547c782423a8444b40af862624ea03bc0af132e02bc4e080770d5a0a44587859b0d0a28b462087c721e528b660b8a2d0e663062620c8cd132901de03b855f161e166c05782911382097458886ad21ea1a4c4ca4c1b86820d0c57b40af815e4bb25cbcd351d02341259cd2b1024d2ca675d89e0963f11e47ef40afa5fe0a4434b86a30fe602bc3dc932694570ce41a18b2894472ce419e8c70815f2e5c587831103aa1ab434b829125fe02bc52790f4815f02bc17c48658aa23c5a13cc2790cb5055623c8d0e80ef01dc511899680ef21941488b0f02aa2a5435187f30f721e3451180770d5a1a140ea898b264e4fac58f4a2386222192462c345068628aa432cc1105221a8c3f987b905222c3c0aa88651832371460b48658f7217646e292fe8fe31a4458547c7868a0d0c51142f996263e02050d325123101de4328a9505221a8c3f987b905f22c3c44b80a1071601dc97f40a185f2219454a82910d461fe43e387f30f721a7c3428b1302424f541c5920d132e231460b8c4101422c7c1a186c88143154c589812118c2028217cc865152a0a4435187f30d0a0be44e087f1183628b497547f18fe231f24e0c1d5161d1fc6342834525d6265a17ccb0f152a0a4435187f10ff21f1c3f98685062217644e089b70b261ab428b83ab1e5e16dc17c86c5093e26e42a28fe3149e4baa63ec69f27a5318631491009883318c62f8c610a2e31025f0c92925be26f2097c681025d2d6631390de96670d4487b477b8a221dea407c5551b7d177640785dc8a730d1c29c45f1867a17c21bdc37b1ea52c4e4408e8880eb1ab44bf407380ea01ca33dc6851f210cc6198867a94eb129c5f047bb8306133c094471b8d621c6a1b2c68706c90a26358828888b71abc22d46618a561eea082c66102090a76348829c94cb08749fe47e58d5a1f92375c68f0dd5098e19c826294af4a9c50a49658d164cda28bc6990a2d22c61a38b1290cb2c3c228c965116214040ea859b08a2518c52b918f10ca2d64a3e834b067a1c742898a5e90cb22c4280859b14ae4c14a318e891fd2046c4324a578b3622c428081d508a2295c599871d1845295e2cd88b10a02075416c90b714ca295ca3e4a658fd204841408c230ab645b24b2c3550b3522c653a81d514ca1144148896518fa22c49544c7d92b60cf44d0496592ca0cf44d64a6594ca07542cd869f024222042a98c6b1d12135c63e8527181618b40444c7d82422204635904924a93006600833f1d55300652f833d1455219630a83b710c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9a194d08d0c3d092e247908f01761062019d1770065085e8008f471ee609f4194416da06a346469e88c31ad900ce10b824b019a00cc310929b02da3a5432f416d80660adc066862102d91ffe310869110f9092e10b8033019a1884348887d0ffe1fa410b8033019a18847888e8b20f2092a3ffc2170066033431086910ffe21f675c865a8fff0adc8c042178066085c066424ba7b2180210bc6210df20db40b6d1810fd20bd4788887c806700cc06682d90fd2013409380fb04960cda043cb23184d00de01b82fd1d2500ce3ff86a7097e00cc2928aeb1ce2021c10b836b2009021e4a78939122a25344a3833f266900ce4968e670ffe1a9c25f8aeb1ce23e6c1b68f4d032a0d8417591051e223b5c0198087037651e48518e6904223f1a043c25703b6021c0b4816d1eea457478a492d8ffe2b92485c6190c3602040a347ff8c0a1a4483987ff019a17fc290858506022c123ffc36d0d2241cc14580cd0a421ffc48591071c8217fa3ffc6910c4a42ca1f4d01b202a0fa472b43a7809e0e82066c0cd074e47748bb43a7925a0e9c3ff80cd1c6e0af432e8e9581d606c42408b329c6f0e9c3ff8ae51c6e46b416d81e1003216bc3f04e37874e1ffc57286ab097e03343488e950c4e46b41cd868105ae233c7428e369d2b24b43488eb895cb1a9c29247ff874e4a6c06643a79d4a03343ff9079097e24b434882eb1cce42d475e8ae5044645940968e950c4e0e9c6a94e95a65e0332572c691019a24b475287ff20f212fc74a8ebd1d8a189c8d68601074e0e6c340867f10da2b9484682ed127e3b1c49e4ec58d2203344968e950cb63af63278eb88fff24b406686910c521c9436a906b01d6427c3ff848c9d7341ac8ed4ea5925a3a662bf85209d2b0dac4964e8b8a4a14842c291b69c6f4f2465a492d9c6e0bd41678803019a1fa4a068ee906da441437c892d1c9b1584816492d8a4218ec83c8ea5126224b448e8fe1122d38de066870f05e61be48d64e2b88563fca6a9c20906c24cbc313839b0f2a354c6f5c77905fa3b947a347958f2a38da6a9ce0f11ef0bf47624887809a471a3cacfb307ba3f0a3bcc2111d2a0c743a686d7018e3ae41ee8ebc8ab30d5c83342ed85da082c1088e4c85db38dc10b8fa885473eb471b420d81a208348f082a284a73e841e58fa2819b033412982ed0ef2156473386a70a4a354c7f2477984a608bc2acc79504a7033447b825305da07548b28a350ab214946a98ddf13da221c50c455984a61a9a23dd46321a911362ac8e2a87fb2a5487a4253819a39cc74c88f7045a075473991651d960764096836d03a2094c06682eb06c2088c10486910a4a37ac917914f0c5a0ff4a31841705ea2fe41b78e8b089a118c007847b0ef20fda765c0cd0a423a6683c8a1891ef033417688f71d321aac6a986ab143227b44ef894b09321a5418986cd282a265a74cc60520f223de29286a711ee242c2e585ff0a4a148428080cd0aba3fa447f490b90064d441fd81e091ef149435385210d2223dc827839a91ef0d44290857f11ed23fe4ef8a0b13f2512c4e748f7825a03342ff88f7220e076c733836d220a23fc49689df1296282c4cb8e99072608448a648ff856a1484093802321a523de57288be91bb3df41d0443791ee23fc46e8fdd12150336066869f0522149425f84371d96399c7f2c20906c20bac110822f03a207548b282531cd13b2e8bb8437819a1a7c25f852505220d841758ecb239a08242288e6724362b7c02881d103aa0e6c1d09165075a00ac12987e1024e05847f28e69086e3c547ba8f4325e23b5a90dc69f097e14948fad01b1ce232d41ee93c92055473676580cd0d3e149425f8291239a47d47388691203632d41ee902b20c211740168019120607848a1828707f203b4883821888db10d423651f580a20e6c1d091431ef94736066869f097e0a442928ecb0d223f24028839b074200b41bb81e10fc210cc83d4fc99ce2406c1ee922720553efe0158019024d3ee61ee906120553eb67d983cb1f713dc605a81b09d9739cc0664ec5863a3a543a38e0323ea3862757c6911b1e0b642594e758b0640ec3164e738d3e17ec22886049cd33d347e382fd25e91d3e8e68f70819b03343a74e6797d20b5c83f474f897e1d3a731ce71018e3b5a721c1e10386170a719c45d1d19248e83085c88e9f286c49189e28c1300ec84a8428819b0334353421d843a390c109874e843b08741088e631f9218247df4e31829616241b64e2b9c6238d26f6c5612509033683c8521019a15fc1b64b058d2249a48d686810cfe0bcc71540cd819a38cc6f64959933e273442289589077210c419882f160a20ea719c28b15ca38cc720c2c7235a02dc33f82db24ee4a12719d0790a4209c42bc872495cb1a4488385bb15c938c671783c51c6110f621e93e69c57441c0a78019250a11944364ded819a17fa6f5c5210b0a1aea6f4c2110ab31564657c3dd07a23eb22acc5591f6d00d601a8033000120866f58df1078a37b23e5ce411ce6182473347899c8a0f14723474f9c5638ca3a5c2070465033606686a681a732bc75740cda0f20e8c0668589045a0db2031c3250e9a1b5c03180c701a63b2c1e58ec4819b48bc066804d07f91bf61ee859387963cf21fec691024e0b7407f90ce819b03341d181d522ce1a4417a880305ba518c11681d90fba) (q (ReplayFast.packedGroup 6 0x3b601c835508fa00cc0a680ed08f6152c2368643241111b623d854b0d224044839846d0e4911ee2a584d1100611f492a920881db00cc0a6854b007233f432780ed1b760d5423e8e8908f511f66c7807088f741e42a5872506aa11ec67e812303c21b8c3168025090a11f4829447b8c0a18b4a31864281db03b4019847b029a152c67e80390c9e1b8a3fec2fd1f891b8e392862d0886423406940ed86aa053401c86910b120db4076828b058e518c73a447b8066053428e84e508f61812327d10522fd13963028223117d1146938917e82c346ac704414d806611440b0870f09ca053429381b10162427c3278d910ad5193e0e881d916920df434882f31d1d1396019845102c21c3c0a6852726ce427c8a282bd18760f0406b445182c200cc9b3803920221144019814d0a4e00e433c892d02462ba2271c65720c232d2228c16100664d9c01c92831fae053401c803302c2149c6d586790246078489c86910ca21c9426481c0843f193c10f414d82c24c4c0a69078843f195475c836c829b1a9c0b090db00724a0c1df81610072087c0a6803288271ff41b6414d8d22053400b81c1098e053a0a6c6eb25062b940a6841321b61a7c1b082eb03c2453c091804917d202ac3f481e7006e44e400e85cb052625644e74037889a37a401b421f806619541b6909f029a45120b0c03302c2087c22888c309c63d9412085fb0dc639c456f918c89c7087c228816100720d841758603125a014430188c30bba06ec90b91bb1ce23f1c108813d1cd1114683c821f8a4e087c0ec81d1083200cc01c836d213e06c40588b4906a215ac9ad83ad0c590ace6c786ce843f149c38581618066058457781d903a23d9410f8b0508a2515ca3182b316911146582803315de07440ec8223117e518c5a4837700720584321809f17d2172c1c5907911863d9410f845104120d841758b2305ea0c0c16789f1141e28646c08e0f1cc213942718dbe964700cc5778223117e518c1798d88960b00cc0b08aef1eca07440ec86910cf2046c1798af98c12035a10fc21f045a22fca318e851b112bbe0b0907900722be40288aee95f30584019803920f219e40918aef8c0a2ba68dd8e4295c311341058de91c8e32e41e28e4482c300cc01c8527245e2b9437581bb15c218b457488030fd2441c0b080331fbe149a574c4cf236d2b9602884d1029d2b862a887738d2233f409184c7238d00e60198ae518c200cc572803903b6074c0ea83610d220bac2ff8ef50bba36f48a1826d04e21f7c10c8ad10ee639a49118af88ee717fc10c80330ee62bba568d21d129d1dce1c585ff1dea177428084d11006253c7a88a9525661fe4107877315c22ba45d18ad095df0db4019854b19fa393c2bf8dbb1b56401c91690a70d9d2b965728099856e18a404c86f895cb00e40ed81d3006607542ff8217125a2b7c3f0848b0c5621f2496c6ab0bba1b8a43ec551072e3db45a446e3918647d210bc6a70a4d00e601c803303a6076c0408b4906f2085a32fd09f06d9085e0e981db0102401c10b8d7f23ae4f3210bc1d303b60204348811b03ff0bcc7b54039806607fc01c86290df244043148099836203ac32d403983fe076c0e9803303aa1a4404c82170c5636949c5839f200e0ddc01c865f24520bcc810465f8a3a13443029296807307fc04c821703aa076c315839f06ee122c01c90790c0a1f8201cc1ff0132085c315848b006607540ed938b03a63694803829d220e09d413685ab04ae0d84175852709a21a7c3f4812d248218fc01c8303075e37c231fc47108f2274201cc039041641da01ccef91d6e3e9c01c8f5e842f00cc3488dbd03b6074c01981d5042e41e430292270c7e1fa417a8c5d189609dc03d844a8c7f076c0e982a7073e0ace1bb87e0854f134c1cb8f6d235d02660ff81db03a600cc0ea869101321ae41b682a719fa046c17982b320f236ec3028609208d0ace01986b919fa0db428e85890c0a1a4408d82f30c12034a153c1db03a61a440d880b1157a0acc80382f30d05026601986911b7a07fc0ed81d3006621f410b8679054e01ec803863501310a9e0ea90790c0a19e4179811b03b6074c348827700fe401c75f828d0432253c611863f1ea1085e019836d1ee2427c2358277226634220ffc1db03a600cc0ea8691056e09c415382171b7a197c371880305ea07fc74246e384e21a44371465f80661a9c2939105069e197c33c48c3984640c232fc48b0a4e197c3f0467999de136232fc69102360bcc304434f8aa2112210bc033056e075430290790a3a0a9c0e9835106aa07fc0968fde819b085c7e140338e9e00ca030c34f2186187a019c033019a197c03087ff0e1d018601980cd03b2018c03040c785fa2bba031c39b24060e82030c0cd006624b40ec81d500c2230c03180d680c342341df86790056187c093806080c7197c74c836c806f0c943a686d70ef2018c0638036918724b432f93c911860db42c48ae5097e17ec65a4ae59186197c1b6858920f124b601980cd03b224b41cd83a106f2000a496c92d006607540e881d9245e149406680d7211a165c348861f25c24ba2496c033019a230c02e916708be123a461c65f10fb455c1b6465f80660af4733820906c20bac882821f045a197c29284bf10fa09047a68fc71cc60bf47bc487d806608b410f92f70199197e0198419845a) (ReplayFast.packedGroup 6 0x3f3c2a7915b0a4a048444b819100a22c2c92a8dfc819b41e406641a99e8e3b9470740cd819a014400781f704260e841bb81a903fd084e44081211a0907fe3f0843522d507de066800f03460e6c6d291c9024244a426b41a98352003c38e809f0c0a17ec46c94630c863acc9018e731436283c4f18fdd140d06a600780cd013e068c3028a7307350336007871d001e396c25f80cd029a027c0078e5b097e033465a817b88ba4792066c00f019a155478b809f0c0a17ec46c847d1d6605ec06b908d076a110c047905282f717ec2cc860523ca117470d40cd801e027c06681ab0e2a117c930848e819b003c72d84bf013e122c0a6809f09161a4400780cd0d7618142fd88d928c63acc11681d506da18b40d380d70b3200b484683b500c103360078e5b097e027c2a7848b019a05361f4814d07b60f74738414d9cda0f8c81540cd813e003c2a7848b1cb612fc06b908d0d7218142fd85b90b7a139411682090b56185c5f4836d1ce605ec0b680cc813f0534007809f035207dca14839a83ef068c44086a724aa17e4a1890108353003c29285270352220492a41a9a0921a449009010813f053400781a903ee048404f84d683ef053482a839a8353053400781a38aa615541cd414d829a003c44b852103563f3c726414d83464a6c0ff814d035249a415e865c83531174481414d83fe053400781a30d56225c25f87250c4e4a6c348871d08fa06a462383e9220e4a0c1fc8795042600e20d4c65308ba06a40fb915306d907fe0d1800f0d56225c25f8cb483ef189c9e49211016a35420d4c45d0851068e0d1814d1fc606a42fa8e4883534a0c2d741a3829a1a4490780d6829b003c2a9854f0a421ae40a68737029a4a6c00785530a9e18ec35c928309c5053600786b9029a1c3c15e8183034e200ca318558829b172c00785530a9e18ec2aa854906c20bac0a688030fd20bd48838be90cfe41e430081a911fe068c06b8795211a1b540a781e7009237ac3e541a38caa248c2e4836d076a161a0a6c00f0a92154c3488117023a060c37c928303c212d40e0409f894e014402ed367073d015651a9059165d00e680d8cb51f7239c2019cf4907ba3ce2007c74f00720154007870f057a1ffa007c09f00aa00e401981d1001e518c6d2880300ba188c153400f80aa003c019809f03a2065c0a6805100722d241bb81a320de1d2a0d1c02b0d220b5c760419780a202041bc8b48829b0d4402a80330072027c1aa946303a201445a4859d1e22187a04fc00f00aa074404f814d06aa1d2a0a6c055001e027c11981d103b200e40ea803328ae07dca318e8916920534846906e829b165c348838903460b649d6861e813f01540e881d9001e00e401982bb013e02048468b490812101424780d2813f01540e881d903aa00e4019835528c63a245a4859d07120ca41a88d3e801f00cc01c8055042e003c04f80d500a20744272946316923a241bc814d1f2a135a0a6c21700a20154019800f09ca518c0e88b49005617ec34881fe813f149c02e8da521a9003e10b805100aa00cc01c8c33073e0dbc9c58da51d12472469382090c0e0d840ea8223045a053404f836d17d2003c83c415b832e114a007d38b0d3e1a44175851d09a2122c7b887e9275a056c00743038c7e281423989ca801f003c18183250e921d1c3bb86f51bca0ebc227841b07ed085e10b805500661a440ec81d109ca518c5a48e89005611ec33c86431b760bcc2458af888f70154a3190d50a4d085e019803918660154917836103aa07640e88223045a053423e809f200e0db45f48b490b3a41e434f869105d61474245909f0d060f0416c90c30df906a63109422829719fc2e44055807200cc34880550c4236a40a584d305ea19fc16e82db20d2185a0a5c055006600e4310910102961a9c29381a90cf24f64091929b242d052e02a803300721884880814b0a4e19e409182170c02485c9ec42178d22087c36a414b8d2200cc01c8055043e1b5483c86210d2236a426184cf0fd20bd433f8a27275a186202ac03900660d54327814b042e11f4353805115ca404457581bb03c2485c02e862300aa051c30e83291186418c37142178066193c0a586a700a200e4348862503a611ec6de821715d621f417a88c31b4a122c22586e3a31a39c20a5c64f00660d5401c86e315d61dcc23e81bb104201742a5910719fa048c90b81470652233c45f91f501a62b440a58218919f152c82384d5117f38c406948218a4e230c49686791ce2165c0919191242e0ca23b9c6910c4a36f410b88c31f911b8e353864f8c0a0d54327803300721b8c2ff46fd82c2113401b82fd11de2082371d1070b2e41e428e928308ee4a12327c355007218942ff8597220e508a23dc03309a21a4431281d31b7a2bac15388c309160e7c7388377231906a6293892c829b200c3489079099e131c0e08301229d03b634888ce807300cc0a680390d220d5423e81a903b207447448b4908f603b491482f3239d03b607681a9029a15fc387447b8066053401c80ed03521c3c1aa847d1d1215fc6dd41a9807203b4019814d08f62b94028854b2022053c7b781a888f705341aa910701da00cc2a5869108f636ec33e84a720f2193c2e185dd077e47d40698ad10ca60862327cf9f0c0111ee0a680390066152c3b9446d85fa058659286fd02c106a6313935b0351))) (q (ReplayFast.packedGroup 6 0xc1c11185bb0fbd00ce16b869125c241fc8b6401d86aa00cc00e800f006f13c483c401d801e00cc00e803700be0fe488381c909160e6c226816115c20bf45598aaf15623f74555405f801e072402f82711dfa46da02fc00f0d4e17fc88381c9029646b201bc033001e1a9c0e4869f003a122c104822d03aa088c1cd836d26320d4401ac3f91ee2003c26f836105d63c3c096844d02c200dc17e831f0e8e1bd48968137230a3862019c01d0916017c019803503b208b429483b480e736146b6403580be00cca3182bb006a003c0e881d916920ecc8294035803a122c08a8073006a00742fd4115806a007424585fb022a0bd40adc0d307ca1f8208ac03300be0aac01a801d0bf60744a3181d9169200ac00784a30562122c348867f05b22ebc9d680d320d2133430f889a806b00cc02f8035001e518c081c2ab05760ee406140a3957a493416e87dc806b00cc02f801d091600d411680738736034a01ac03328c6017c0078abd249a0b743ee8019214608b483240338206003c01980730fd20bd4367803500f213c439a403580e600cc00e82f505ba017c00784a30d2207dc01a87cf04e24afa039c2f3003a017c091811b00661a44051807303a600ec850407387c601ca051c01d0066017c34881f7006a134c6d6403380be428c00e800f0b56045417a860518960bd42458aeb006601446d2844a80671cd427a803306063c4c7e280a31cdd045602f90a3001e0074091811b1dd60bcc7888e51019a0204302884d043a205a02fc01d00be0454245839b0bf60fda08ac11528c6017c00e848b001e056c17a81d907362fe41db908282b7518c0078691009a0bcc0e883050a524f5c1ef8216826314a430a411580be040e00e80998a524f5c1f5405f803a003c02f811503a202640ec946305ea2fe40988223020504c662282f4822b017c00e82f30236048ca31800f1ca203460e880998bf61d2a02fc65f003a122c007836100be0bd416d809904ae04c40ed81150c0a2d2407b80ab043201848018fc51cde3c4c13e80d1223e0c8a07bc3b71895026623e809905ea003c2458605189601e439a8aeb220e13d410c8033126e01843fe405f85e6046c091801d0916003c34880f70262074c30281151ca246bc055821900c2017c81584d1007607da08ac0b1253d03de08d8123001e007423e8e51013300d4039d283077900d680881f6803b003c348801d0392436c989803505ae51e483f84af036900d60078073056e0b0401a4073801e00740e486a707361a4410f931321b60db484f8f71040a0fe403983bd01324a0a039c44d02c20bf45708936803b003c00e82bd056e01cc40182d7235a1a44251888681e711340b082fd0ef223da03cc051089501ce00e82c1001e0adc01ac47d1ec500761aa81a90a5212dc1b681b10162427c8a28f7108d618f400784df06c21a4417583f9003a014426683e51fc636a43f482f5248a415c787812d0896082460593f923f601cc01a8079254e1b4436986d70dea1bc43a680f7063a0bf476e80f3022901e601a92a70da21b643b386c700f23c947918ead1e3d01e60ad83d100f20834795415b9e7a3d2c7968f3e80e701cc175824d11ee38ec71a8e1702b638b2126cdf31c0a382c6f18e010bda380a00ec00f035214a42518691003a441c0e38c0b040d00760078351035214a41b68f710aca0fe4251909f228a11ac0cc83610d220bac1768c0b03820754126912b279a13c4226816105fa1de44cd801d184a1fd461442ed801e06a4294836d036202c484f914509e2197497e8abd0c0106a61aa836d036202c400783f9035201441768d3505e90bb693e84a30236185447a84fe8353003c1b68f7106a20fe42b2812d213e4514235869105d60bb49eb85571fc636a40f3814d01ae06a42fa9247005a081c6a941a9a20e06a2176c4a309aa1ae432d41a985da06a21fcd12124b204ea0d4c93703520bf43ca43e987d20fde294809e87d7181410b43e989463e021f3ca0d072627821f2c4d124f90f8e06080b7058d09961a5808504c90f864ae8af287bf425c30a43db80a223721dac7e123be027e04f814d07d60f7c1f28e54875f32d48c891971f0500ce0198e108713165c1bc421789160e220b4ce9f1bce0f2c74e8001042e05a47704389873605321bcc80522de00ba1b7ceff1e060f2c784432987ba0f447f343259bf237fa10bceed07963bba0fbc6010916034a066c5972499027e0a6809f07c20f64737409f9cb20f9c80b406180c211c423c8ad280c32b9c2398ace80bf253c28a8944801f1d3c00780cd00be15540ff85210356027c3f482f500c2062a04fc00f013e03340fb805f03fe14848ad828b042e09bc06f8419058d085e00780cd03ee017c0ff8521023a456c2aa930905160bcc7e786912076450c353822d00ce221c237844283ff220492a889680bf003c02f81ff22b6153c0d591f3047d07fe007811d022e07dc066805f22b6153c7e7809f0d220bcc16686bb04e218b40a386a722b61474116915b0a9e06ac0c686bb0d0609c4941853d096901862ae8e1280bf003c0fb80cd013e148444085530242225c9df82f5098a4e2c8e4867f032e1c9402f81a7233243a40ff81d524ca159c03041ff82420bd444b80511102112c33f86a70d2221b42ff405f8aa60484392889700a2017c1b641f7819a003c34885270356) (q (ReplayFast.packedGroup 6 0x85e96b8a0e8427283c97f8992841b188430b4205805615142058cbe84073f549258d7883ef286449889f113fa26c450789d30f4625a20cfc62d201d019e51a8a03156a27b200ec067003a359c6538a8d0bce35620bdc40b23f900760a786870039053e35786b1193900763f590ef003a1ef49258d668297331499a86af1096349209bc67f01ee2fe2098c6af0d62325a08ac8bd11c623ec28188e88123295c04840f7880a11a2076c59d0c3d031e3dc924a818b492c50740998d5e1c82048cd5b1f7634da030c4751b39017e2ea85df141100de54a895b0d9a12641d48b64803b35a46568b89067a43ba002c74f0009003e226831f0e8e44b48c283031fa100161aa800f0abe0014007801d006e3fc47534037803a017ca318d8f0d9e51a4012800f004e0014348803728ce004c62d90e70d4e172c41d843680bf00140078037003a1a44353807903aa00ac00c84ad0bfe426c1db886c806f0074002800f0d2200dc0098027016202eca318881050e18141d083e8806f007412b800502ca003c03c802b0032017c16c93bf03aa00dc9eb852901322bac8838e711f8e025410891e91dad017e002801d00f2075402f806106d901e60e981db17f5018600283f9034e00740078691005a00ac00c806110ae2704143920301820952030c4ad005a2bac30284df0d22122c04c83e90aa604840cb838105ea03dc101821900c240bc7a48fc52052031c811405f803a0754002869128ce02641388088806f1a4430285fb22de3aca00ec01d08fa001400790e306d9007600e800508fa3a9c007401d88fa017c8518005001e1a4400e82f5022e047401b81e111ba04dc0e1807920f21a9c0cf91030bfd01e630283e8806f001417a811d022e003c1b0869105d6082475982ab045a45bc35390a327ae14a410b80372406093a01bc241224239a200ec09108fa017c00e813705e63a8416d81e10092110c851867f00f2003c01b80988123428c33f82d905e611f402f801d026e3a8403c8f11001e1594767407981a617242ff401d85ba00140078eb3045a1a9c00e405f800a003c2a98121112e4efc3e382f500a2084c15582bb05ba0b342b190e8806b0e441c98b4c803b1a049eb8529168638cc03c83b70bf60532002c0050abe003a002c00f0d2200140e486a7003a200c9a882d700bd0076002801d006a003c98990db056606a201ac00f0aca001400781c901221a9c2e590790a0217fc0ea8035071601446d89013045a0b3c031836d1932066406289a701da1a2408a8131165e43ba098cfdd111e326a062c0c5067a04c419587550eb21ecc3c787b10b5215cc5e98d651ac618bc46b40c599322584062814b029e2dd47ee8b70829f223c86b876c8297437c5c541318472045686f8a1681db30042228c8e818b30042228b5c806b003c00286a7012217fc104869f003a0d441ab80c506da197c8ab846b0446110c6d38034818b518c15d841c8123003c00281c920f2007434881150c5630bc07682f507ae0fec0ed805906f2040c2cc908b018a0db48ab8091232503b600e8005001e04540ed80ec825b1a1c14440ed801e48bc34080ed022a18ac0e48c45004e0e8402c4115a45e072483c8691235a1a0433f84f110d9016603d80591ed9040e380838881a3154483d400586aa001202cc081016202ec02c84428123037422140679de611545344005801e007400280670352363c7cb807080cf0014098801d057a0adc23e80671b4e024417a910500f20344221409180ce001415b82bd003a04c408a9377009a0244068d283007d02466d388dd0885019e00282b708fa04c400783b9203900160988115003a003c002810300ce369c0bd812d05ea01e4221804917f20ecc068814f0122414a096c0d10c0601348f883f680cf007400281030262045400783b700ce0bd416e80790fba181491383f6820701fc03d8d8f00e24f9c0964067801e04c41dc8005022a01348f891e503ee1a4402682f303a20de42dc85bf046500160988115003a38cc081800505ea441416e807908860dfc3ee81f6800b007408a81311c66040c0028da7220a01340334103802601ec0408067a3e2110a002c131022a0074007869107723a340819105009a0bcc0a581d30712019c00241f78c0a0fda081c1310206003a0d4cb591ec5052e17991ac826f0f8c74640c5a20a03142214131822a04dc098405580aa43d209bc6910026009c05880bb28c6363c038940d050e18141d080d28263003c08a813705ea01341fd8130826f2a5c0074131860a04c208ac01d001e154482a8115026e04b40a582f500f238820a5c00f0296369c2a890550d22048c08d81a9077a42840e98476835315441cb9283076606a40d78091050d06a622084430c56188c228414b876e052a096cd8f025a01c20a5cabd025e493209bc115003a003c251869128c6190c92a8e2502361fdc179803a81470edc0514115803a045409b82b3015e045400e8137056600742a89055022a04dc179811b0c06003c2518691029606a492a87ce8353128c44386830fee18ac1c3907501220d3a0a5c7e124aa034a09bc55120aa003c25186910382181462582f5249a048c55e81e1025b18ac7b64115803a154482a94630c86495408a81d10bf61d2c15d907501a5045600e94630c864954712811b0246003c251869105e6426202fd2e120fe) (ReplayFast.packedGroup 6 0x30c45ff8a51029214d21b2d0f50d2e0d946138a5318aa361461a4365a1ea1a5c3348685100e1ecc3b780870b450d3e109800500ee165c34f80370732170c2e5812f0cde1ac43338d230d461fcc3dc850304362ff41888c79278a31c2109c00500ee1a7c01b812f04260d3c0028bc4869f115c0a986850d9243d43d586930d2e295462b919d1831054e0a9834f0622318c2ea8c5e869f054c2ef85cf0622319a109c4570d62199c28182130aca0d3c7ae85ea869f32242838511192905ce358866704262ff41888c7318e2238463c4153a842177c2ea8cf2825f001403b869f006e0d94097855302420be444082f500a211d2097c00500ee1a7c01b817302a6517432180cd240604ba0a9c173000a01dc34f803706ca140c2a884570d3e1a1479786c90fe60d3c33c92b502a6394c10b434f862226544c885152569084e6508ca482e7001403b869f006e0d940b9834f105a172c98284571e5e31f410989bd133a1ac487a876f0d2e2622109c69f10220e041098e770fb50d3e1a785010946115c03b86851e5e31f447586570d6248643f587db0f7a0e044de86791f960e2c39a84d50c2a41b426c46798bb2306226cc6b90c2e16341194381862226444a98f5313110d3e22b8f2f11d60d3c35890f50d261a5c4ca434f902231d41a78c7a82e7001403b869f006e115c1b28173105a172c2458c230a4e3cbc97386af070105ce00280770d3e00dc22b83650d0a1b1c28091b5150e197c63e86570cf21ad41c587090d9a26e44d98173021a13644158e8882e705240b9808512ad1b361888c3e8d8f115c47592e70a071abc358881118e90d96002869f00ee00dc7d5854506ca188c2b2840704be2a542118c6b0a06364422b838b0a0209041ef86a30b1a1fcc3fd87b90f62168c95686ab993e298c8ce8c78884712942a2812123810d9634f90dd0aca001403b869f006e115c21183650a0246d45438dab071619e632b86b11f4a4a2462b465790222672211c4a50b2e494c16e83b286cb001403b869f006e115c25285451f561a1454a8f2f18fa23ac35187f30ff61e343dc87810f62195c90c8365071613948e083f10cf231dc6388423164d19e6188919d1809197e35786b11349195e34287f30d921ac42f54653800a01dc34f8691043a00da321c6230006423445445ed8aca21021e6c077166a410c595821d079a23f42af8b548ac7158c596904316561dec1e645eb98f20c44603438198a237621a7c6af170d0a8e2cb855f25310876311904c806f0b646c780050d2200dc3108de103a20764037905d1692033c54a88c3043a084c4758f5c80df363c1ad8621076a1fa43488da9257237848fd82d9000a01bc0c18eb3069e09349eb80cf2792017a037c621076a155c87885650a3e0e349e48d1b00bf0e6c40582a3075e084c32a877d0bda3fb472b806f1e6d00de16c8d8f000a1a441c093bf0fd23acc086840b019e346c321864f1e5e17ac02f8343006d193e2ce803b0b92088c2e045eb8bd6304417385df0d9a26d2321d3bf1e5e1a4416c80cf1a364cd4109463f92be3eec4ad40db8c46036a1c0c381000a08721c0c0050c7e084c797831118fa0e044c88953033a3d5c3b0924e8c7f001431f45eb982233dc66b8cc9093217ac366463f9e5e26ec45289bc8c774d7c5d0461d938a174496243c7894602cc8d78f54870f0e1c1e38b4a839b368c0e68281850248fa30cc14724a517b67138f8d07963e121e3c387078d179e70f8f7f07ba40922d9c54b1b7644ec8fc458999fe09645a54587872a1ca4854457396be01b466540c78faa12840638a32863b0c7453b4563966a177c82144ff89a213fa21ac4350c590c766e4831d251915660ce8a068a7b11c402590e888df15448e9416d82da0f5c80a446988de11a2298c5d122e108366d3820d043d140e8bd84e489ff3efc1d344558fd6227c22a41538a02054c46142ed85da282a272ce8909b5138e333872a8973329c11c8b84863f17849eb831e88bb117464344ad80764254a28448f8a6211f64de89b5138626cc41b89be88f73e1c7c783cb1c5111de2c48d9a88eb0bcc0ea847185ba04dc85e93f088df0cf41a18c80881705642a484b108161502236cc2b1f76182a234cb3706722d2a22eccc1185a2d5c8d48d1688ab2cc49c48d7888a7163c2d98dc10b49114669d8b631925113e3409110889742f49d04445967620aa21bc7eb08623d843de84b888373acc1ecc59d03de03da106c59d04190f3e9478b2b0f3e2e741e6ca2b14450f1e1a28a3885070a0c9b283c7202e0f3480643c9984230d47408c3685070a0c1e49015079e402a1e3c3d9078e408a204c46d08990fe66978d3d08ea341a1fbc5e11a9d0f5e1dc83d71a650fa640392db07d10fae3438807289a424c3d98393172d0fa669d8d1724be35321f2c3b907c71dfc7858d7887bf188c30b43d7871e0e4c68943b987220e4c68343b59bf6195a1d9cfab040a1f721d4c7d5094228a447e88c5243d0e061c0821287131a1ca13438786960d0c53c43818bbe3cba1b8ca07033a27121a7ca5b02750c8e8d9910c863f43cc4f1431d91fa2972176c9e906e22832166c3970fb90ace03b81f6850f43cca2689de84fb18b49ad424f8b1e08ca126d3130a5104de16c8bf903de04da11ec5e10ba2284a119c68722c5087e1de8da70182498a10ec23d149d)))) (q (q (ReplayFast.packedGroup 6 0xc60188359003e01549b3801f00aa189c8b580a5006e00c415fc69117b5029600f805526ce02920a9c12322b246ba052c01f00aa1a7c05281351a35029600f8055026a0014018803700aa007c8a48457107202940a987f2814b1a8c466866b0d2a352c6a18d1f2576351a02ac005006201549918457006e20e416b869f057e49342af85650b1a3264052803100aa0afc01b93230aca3264002845710720ea215fc031006e0b5c02a88390d2201dc0f9837d00621a4416b803700ee001402a932308ae20e498c8223190a0f32074cc99057e2d0407443a9875243d21e3c169102503a6074824f25ad0ea633486930466282202ac055006e00c441c869f000a0ea44018565021a157c9eb8c99057f0f3c15f90f4875300c402a8691006e2f6a15fc3eb0751015601881d903a200dc16b869f0d220afc02a8803022e01dc93f84ad044214941d74055857e00c401b8839000a4c6422b8c85081620e498c8c8508ae015433486950d2608cc6a342bf806e00c410bc2d70d220836111807799ca43245a7405f8b424a62021c11b100500de00f862100621a441ac835d1ffa0ed478792b91b72210429b8da88063007c34f80050d2201dc31081d1076a00c432987e9006e4484103906b0b06157c8808481097e0f0402f4031800a01dc00f8691017a00c49b388408063007c0028077017a18841da81d91ffa05ec8a49203090600c4243804303661f741d0820d224e0934257861502be05a463e417b817a1a4442040bd83a21a446d490c30a6e36e2018c48308fe15aa00fc005017a0b5c00f82bf006102961198216806302f400f9323014a140441c82d70d0a0014018855f249a16340e881d90a0e0f1c0bd856506b2115c64c8803021a1ad4119870917c21112283c55f2065111628384451419141e63c8ce11051111634286c90ec2493c4b1438399324242018c0bd05ae007c05288390d2200c40e8837d83b20df4341855b200d0df686485a106fa0e0c2818ce488374104323888d0c5e222a018c0a5000a02f400f93230d7e20e416b869103a207640bd802319ca12b4281838b1086357428080310cbe424a0bdc2d70d220c440158b4880633eac6c8817b235d007e05e82d7000a1a4400f80bd06b200c4052800508361a7ca4180a488371a7c7548b51234a2f74987841b1479102e1f591a4806302f41ac803086d3363c2058eb28063029405e883905ae1a7c002869106d2141c06780311d66212445988430b1e11141194031800a115c34f80a506d2157c01845078d3e02f405283691072001432f8b55234a093c52b43698aba4f5a018c69f0d0a4b2c5df931125ae0a64a3d85070ec20da40ce89d913e600c44d34507a43201b435789a48a07140411082231f0511d63e18800857f07e42cd8597057d106e11c8bc887fb1514252925307fa4bec8e043fd9f56494c6bf90c91d810f7e99184a50aca157420387d322450f560a48f68870316943de87f907021a8a1e6c38121e90c460a38683057e07cc803414b9f561862052c0bd05ae00143488803029607e4183859b2446165c1ea8b19113a351405d80a4829702f41ac814b017a20e40028311208604c487a83a98d262822188c3110cd2199c3498b3104650c463518f5d0fe61ee4188434f8d2208741a7414b817a0b5c0a58803023a045c00282a306fd0e06349869513d50dfe41c837f0fe623343518a09166232a4334823286ff1ee40a98311966a410c9258b308547152400286910aba35542c04213a0fe0c1a097c691080e0f7c33e812e829702f416b80050d22052c00fc1f9060e166c2cb85c92336007a0a5c0bd06b202f4002814b08ae20e434282130fe623343518a090cd2199c119414b8aca001405e855d02950a3e25087d5249628ca109c7b90d9219bc2d2813082a720e434287b90d9219bc2d28ca28297115c41c86850296233435186690cce1a544038d470f6616920a5c45710721a143f987fb0d921ec435886671eba1aaa097d3ab102902f6002869100ee02f46c782d904264efc75980cf109e001403b8691017a0b646c782131d66033c3278a95277e04bc2ae87e9021a194c0a98f2f0d461fcc0a586b3051e1ee46e285a90bb230a41ca8572851f30ac71c860a842704bc00282130abe2c72109c0bd05b207440028077025e363c0ec855d0fd2368c329869f0d22084c2af854b023646bc80386bb1ed6051c12085fb0c26081c14785b31bbe31f47868a1f07f90a3e2689108842702f40028077025e15743f4810d0ca60b6434883a91f7e0a8c0a9814b1e5d02f6097800500ee1a440b980bd0a9e087435d855d051e0dfc109428f82420be444082f5273214f2109c691079a054c2818b44817b001403b812f02e61a1422b828f0d421574281855f18fa02f44dc86791002261c97f8213136e163c54e421385aa267205ec68506222044109898d0292127c05e437f8abe213a147c00500ee04bc0b9815308ae157c2ae850307f9084e188898e82e7165c1cc855f0b920d7c846828f1ffd04be00280770d3e00dc0978213069e158c1b28bc502a605cc5a24365800a165ca2e83991d661724016837f218603b21a7c0050aaa355420d4213825e001403b869f006e115c10985970732170c2e5834f15b21a14400879d00ee165c87a866b0d2e0d94001821b07e20e048798c1714a631546cf8c628703) (q (ReplayFast.packedGroup 6 0x322039c8030082000400f86910bda4c4c002855f045201cc5a58a7919f6330467885d110d101ce34383eb02f60e445ab8c87185a345c11c814a800301cc02081c900020c843488565033d01ce0768321000a115c00f807281db007c00080410aca0fac190800508ae03b416b924d0b1a08a4120868707061b249e287db1a32344468a8b1f1a2d03b60208565003e00041f5800508ae14d41144001808215940008041000a115c190816903921a9c83c85010ad203b4401416980821a4416b80cf003e01cc926859f100621548d740738736122c12085fb07ae373c80b903507f22a4c0398d18800301041d98321003e00141ce86a720f214042b480010aca03b67df83bd021a172c002813101da11f2098c66f026103b62e5839b0642122c0028457045e06cc2f38be1258a1c1487989c6800301042b2865f0082001400f8321073a1a9c1178041000a007c19083b3073a057c83c85010d4e172c0d9839b08ae03b4106931902d21df4000416994de29b4a258a6a81db0104002801f06420ecc1ce815f20f2140435385cb03660e6c245869105ea1a0433f9319045a4eac07780ed1b4e187a076c5e702d203b21cec56507390ece1908041003e00142b281c9073b115c12085fb088a283c0a7880122d20c4438289d28643157c0204311995a2a3c6ad85ad18d10b6e33d83eb10021fac3e487bd05b60f8c910924b1afa34647588d3c85b735d46bb8d7103ee4f1a114c4571a2635d46538a8d1ab207dc0a483f30cc503b62c080ed007908365388cc919d2361465e420599f235d46538c6511a62e120fbc4b91ae905ee0bd83e30ba21edc6568d791ab634547d78b8882f7326422b840a820f007c04840ed88f211cc53d40bd8d5e1ac463a40918736346c28f848b02d901063488091008203b416b855d020e04fc1d180bd020d04fe2078f9d23f9041e40180ed8082024434880ed020e41e42ae8521081e47f41798f9c820f03b405ec01f000a02f40ea810d08ae32dc06440ed8082024407690790aba14842a28d7f273e314a076c0410122007c1f580bd2246041a05ec55d008302440028691008206cc05e81d505ae115c0bd8cb701da1a9c98990791c9201dc2458229044e148426885e701de2f841818687007a04fa02fc3fb00bd065e487886b117222444688e9b11e505ee40180bd8082024405e83a31932007c083cd1b0a22283a05ec107000a01040d980911932048c05e86a7262641e472485cb091613449d490810bce340c1818be11a161a1c607813f937626dc22d89b8807b0d9c01e8cb8820f01040488107074602f2083c1d5000a01040d980910d2202f4353931320f23924230862d0916057c9d4809d044608bc95f8194817b075400f81f68083024434880ed0d4e010416b820c808303b483c8501017a0e6c04886a70b96392464c80050d2211842be810707f62ce410380410812340c4c590f31325041e07690790afe15f4230815f017a0e6c72486a703aa4c64111822f0329017e7df805e81db007c04881d503ed02f6048801f0a9648cc05e8fe303ed02f60ea80910d2218b46de409181220bcc05e8091003e075446d80ed0aba0e8c0b040ed83aa02f407683a302f503b6048810703aa02f416e82d7027e0b6c103931902f61a9c83c8e49045e0e6c2bf857d032902f604882dd0d020ecc04882f3000a02f483c851d0366024416d82d7040e4c4c353848b1c92041c16e813f03aa430c0ec9319045e06540cb80ed073d06560b484091235052e1e69455100102f600f814f012200140ea845711b60df406240918122052c373814b0122075405e801f02c317ec240414b8122058408d8123029503260d980c882c3024425282051afe07641cf40f193e227141d592c48123075434882f5021a0c4442080f101221a9c7278223060d02460ea800508ae007c0a7867b141e286c3f688070f261ecc04883b91f9503c617a83111f7e0e7434883fb03aa2104086801f000a0824175838d090e1a9c83c8e490a4215fc10381d9045e049c078857d02c2179c2048195222e44dc19041318d5e1ac433881311906161c6454487829e286c507857300a90c4617a801f0d22046c0918487062221542c1cee320f1121e17a812302360754348848720f2131c341943f028d121e002801f029e121a2c0ca8514fe29f4a258a8a82f7001422b801f02f613960a7867b018b201c3d980c48463007c507823104660e2c2c7890909c915ce4e98a1513c626c41ca881c839b0734465856387f60a022adc4a31add0a0e294848b077a0a0a29bc4af219d031650d80c5142914d6120840a8217118408540019d3a40dc00043a98d5e0ea46ad85cd1ab114464cd89b105aa1442118ca0f0462424a288c99b13a628544f889e30d36163c24c8c1c8a0f286c4e98a1513c620dc507448793a628545078d030e0912062928241073612fc1eb901a819303244e2405580aa340223fca3915222a3c12c8a8c819325a44e989310192281a238ca0f0b9a2852222c1b30d0e2f846d9440b8d0e1ad43f5875b0f7a11749e28e810b2235e21f5c6b10d5a32c21e7cd0119f2162467d43cd868a0ce453443a98d5e19bc3388d0d1ab2161c694437d8d0e283a052d3a508e1015667c8bdd19f6330441b8cd0806f03f4017401f83aa007a018d1cf2361007e002801f0062166c310945d1bc1) (ReplayFast.packedGroup 6 0x115c4e2859517e6500209dc01d02634d9c000412f829e1a1c3f586b50f7a1d6c2988310825b007409a8000803b075400e40f3829e2ee40a5814914b101565408a831b862a2201aca93196631bc2d68d5e803b015401a82d7000a115c000801f0d2207440ec801d09ca04bc1d685a110aa12ca00ec1d1006a0b5c0008691003a0f7c1fe401d803e00d400280f31006043400e8a93196635dc671812d1abd007601a82d70002001400f80f30262200c08d8ce50d2207640e884ad021a11bc1e7847f0482140c2ac801c82632b7c120803c81e7007c01a82d706ba0004002869102be09042fd8267026203cc0a9813b0716200c08d821d19ca080c11085030f72100c06991f50fb6106c73a4153952632cc6af8d7b07a903ce53c8cfb19ba32040798ce68277053c22b90928263329c5468d711ab23524079c14901e30eac7b440efa8be201a039ca0f063e286a01ac03500ab007c00284570abe159412085fb029e11140624035803e001422b80551436283c23880730a46346c01a407380aa001422b800103a201cc1d68fab235e448a039c0010aa2001400f8a0f0d0e286c238814f046608c42c7810d19f64b140bd403d836617ec29388c3007a03c48134055803e001422b8055048217ec25f85251bbe283c4e290f30b2901562ae81d10002007c00282410bf627140398055023646bc0a98a1b12d20b340f78e5d053215f4069917304563fd47f783c504b501567448d9300a901ce05880b9224e0b2202aca750282057c6f7403d8bf6149c4618f9a806b17ec6ef831e801f167412e4001807a000400787e9022e04340e882d903aa363c75993bf003e0014348835906b61a9c989813b045e00d416180cf04b900d67ce803b20f2140435385cb040e092458583750c5a16743418497091e01541a1803500e62e0a01ac3430a0200d42d487bf0f2618fa039c46d16ba2d9c5c08b530f220e3c5db4055a0f21a9c2e5850100aa1abc33789f50b4a1efc3c984bd13ad0156280871307120e6c3f587bd07923c64204403d8002003c16c81d51b1e3acc348803d019e21fa01ec01f001e075400093bf0d2200f412e8b0b141e18b425f8df6807b000400781d506b21fa400f810d277e00141b4803d00aa141c33d87e9021a4c3c50d83430752031201ec1d5277e1a443108b0b00dd003e0ea800f0002007c34880730d4e4c4c83c862d16161aec2a9803d05ae0924076c223234100f603980010d22003c989862d0d76068c35390791616122c0f3800504120bac0768223045a08bc0988187030605fc89080ef09e2179c0798303007904c603980010d22003c989862d0d76068c3c593cd161641e400282f505ba42f409881891d6504c672e844e81db01cc0008691001e4c4c31686bb0aa62c2c1d14073800201cc098801f2646200c00782d703ce1a4493f83eb000a11a41eb93d70a523f4c07681f680e7001400f800f02aa19ec10283eb08d201ca0aac1550262000409088970e4e154c2ad940521b242f20aac131003e003c1f5800508d2283c3438001003e230c2938b4707ae0fa2098c001001e007c0ec81310242157c08681e7073612fc1eb85251fa611440fb933b07c504c62a782f527e20b7487540a58c5a2c2a007c1550d22003c0ea85ec801f07540aa81610002007c00282090d220bac13e80a5021a047408b816d0d4e172c245839b0ad20a2417b82d706ba033c1518f0f03a2088c11791d12142103409880b11aaa06dc00785e706c600f426c810712010a26000816d04fa0e6c0b086a70916029408b811d02aa1a4489081d105e6088c11780cf1d664284204882282db007c0b0827d02d9029600081550d220bd434082dd03b2159405286b92756242a0b6c39b09164f5c294816c84fb05840aa800102421c9c2a990e721b202920b0c55f02ab000434881550c421e2c0ea884082ab05840aa801f04930e8c04841b98d4e088c67241618002153c3488da902aa007c2ae8b0b0c4a029408b81b905ae339411186a702c106e6000854f0aba1a445858625014a045c08e810d1b5205541c680010d222c2c00f80050a9e0e6c0b086a720f239242e58223045e140485e857f031a11dc04185e7081211f44a9899506ce2c444c9858f0371029617a81d90149055600086910242225c4408b130aa607540ec82f527160e7c29e93ab1d91041e2398154800309242b2827d04921b9c13e800105b207540ec87e9230609f4124800103aa1574083835900dd041e124855d020e09f6124800103b207440ea87e906420a24989827c864300043f481d5021a4c6400f8005070e03242ae8249800207446c787e903b2092418282d903aa0a046d18691019e1a0c5a486110abe403a124c0010fd207440ec82d903aa0a0412482891b461a4483c852120f24b8430890b285130b646c786910236401c3f1424985120c842ab86b90002074416c81d50fd20a046d18249003e058456b83b486430a2400f800103aa00141c387e9021a4c642a580c88513007c000828905b207540e887e905021a446d4816085131a4400082d903b2363c0e8900703aa1fa4140811b0fc508a68e092fb0d0508361d58452833f35d46b881f7254105ee6568a8f0512356a0b4c68708a90106343920a800307540208565000103b633d8073a1220f92000c005003e01cc65b8001262601042af8457021a))) (q (ReplayFast.packedGroup 6 0x1d6c3d980350bc228642c89389278a0e2c710845c8123001c000800507320334a2e81d91889010e0038001003e1a44251811b02464de442a8f6a803b1784879400f8bea15a41af80b5026644c45f54007800248bc00e81d5003e00140008091001e010c2a48d551d661664003836507d611a4052864b018a283a048c1d500020014460801f014a02441f58005001e016433d82050296031633d88070f1e346c1c990bb07ee43ca05eca8d1aee2e140fb8d6719f2329c632819d0532098a052c00f017a010c007912300863eac007811b0246108c0528bf9075a3c72048c00f0002007c32180908087000402180c505ae07e41838ce5004605ac83f40438002031416b81f900863392062c00f000a107a05ec527168d003e007801d91b20002007c55d0002003c00e8c590cf6007c8a1864307d6001423480bd19f2307c66e8c8119fe0b9c16a8b00817b0004007801d18b219ec00f91430c860fac0028469040a165450c8bf30b2202f44cd86b50eb646a416a945b16d902f600f89b0803b003c00091430c86007c002801d0cf615744e28969017a26c416a899a803b000400791430c8600142ae801f07d611a4460854d141e1a1c35a875b006a178400e838b19fa046c091885512d2029416789c5017b11a41f586b50eb628644d8823901e60cba052c0010d2202660e88f6a801f07540074059879a29e419f8c80803b4e2450c400f800a0004460869102e615740528005000205cc15940078bea0e642e14001800a1a44000801d000e0b0c02c85551aaa3acc04c82d9283e07540074099803a001c04c82d70d4e03b483c4099803a016400280010aaa001c1618d551d660064015802d26261a9c83c856522d6081c2798e5d06be02d40db90752102112c21f822d00c7018c08540598d22016400e800705b2363c0e887e903b20c14341858d017a04340ea93130586001435390790b9608b411790130a0213c42b28099137603142b88135018e1eaa09ac5710a5e1eac7ab8cc8821710244c340c588f2270a04cc1b300c6119c04c85710f561ed43dc8763051e16942978be102a6493c5ae40998366018c2338a2f013208cc7ab86af0fb6355c8208b6e813327d404c8d2a817b00740e4800680b3007400381c920f201647df83fb09fe043428086a70b964c4c1618001000a1a440ea81d9045a08bc22b8b3925c215948e98623043e163406280bd138608cc0aa40c58c4606cc861861b0856018e09883670bcd0166401801d03aa001400382c320f206cc28086a70b96072498981d9044608bc02c856509e639740af835f016a41d404b819507160e2464c845700c6283421b89e080c7424c5f092a513fd01660ec801d03aa001c83c81c926260b0c000862307b21594031815f00b21f7409b84af0215001e00e813b0fd207640e882d903aa363c00080050d220d6c353931320f239242e5822f0a02031485b86c101f61f747608f9d000e1d446d18eaf0b1a04d20aac4a119d2332423c852e82a734c42978d64826b054c4e181550b4a1efc3d890ff19da04d43178cea82ab06cc5f08cf519e618bc23d415385b21fa485b8143021a054c2d287bf0f821ee43d887630fb60554502919d125d05560d9815502d24b4c0b041699a8218bc96241618bce493c2338b7d01522dea0aac47b06ce19220a9c1b317c2179c2338a0d13fe2c5c95482991461001e81d855d000e110a09dc01d0276054c16b8803022e06e20a9c0010276155400e80050d221a9c98990791c9207fca33916b02a6047408b84610a4215fc2be90eb0a5a431c0c68eb3210210fc0168207081208b44a9898713320a640984153803a000409d855520f207fc17a82dd0a4215fc875818a8277031409d801d042e1a9a09dc01d20f204ec29080c5000a0074989855d193241e4000914308ae04ec28086a70b960a1c176413b803a41e40628001000a1a442a892331dc604ec26381d105e608a420f413b815e000209accd519d61a641064131997204b61948788818b007483c80010d220874237852080df139c4d1403da076421200ec01d06b20754000801d0d2200f431386bb0a8e4d9c38182d900de158c3f4406f803a00f40009367026a01ba01ec1d50002031401e801d228e21fa062c1d5003e00f42b280c50d5e27f2062c12d003e001433d8387018904b601e801d05b2000434884a301b614dc5fb856502b900f60ea801d025a007c01e800102f2283a096c1d5000a007c1c3803d06fa031402fc6ad143100f601e86910a7e000201ec01f000a1a44000801d043a017c3f48fbf04820efc01e405f8d2211bc000401d83aa017c33d8005000200748a4812d003e11a41f580c4825f0b5474b412d803a00040ea834e80bf000462c801d83aa000400e812d06ba017c2b4812f02620afa097c6271ffa4ae470a405f80020074313869121c20074096813b000204bc09882d70d22017a097c35d025d04ee401812c825f189c7fe92b9076904b600e812d0d220014000862721c2054c09d801f025d054e0028e230002157c313869106be36e405a82ad0cb638ac6d4412f8cf608140a58457072604ba0a5c67b07d6324c61e8cd108a2052a096c00102a60eb400e8dd5025a04ec68d8523000a007c507864b0726007c002815507d606cc22b81690c3a3e120aac1d90741054e096813b003e00140a78d1b141e) (q (ReplayFast.packedGroup 6 0x3ce04c82d700021a4478080f300d5033616b80010d222c2c10e86250376033408e8103a376157c67240cd8a9e43ac06640f5800206ec2a781210dd6031687490bd018902f623480bc801319ec3f587bd0011019e8e780ec808f165c7668152807f03d414e40399062071a019c03306b20262019c03901320b5c0008691007e04e41aa8033013e056c7f1862903b6011c97081270b76008c5664047a49a134c26785bf0b7604da019c1390d22026416b8039007e07ec0ad81db0206499c04f800100ce19ec9708127006616348af855f0aca14040238c991a0605441198be121dd019e0fd81fd0d220b5c44e8001249a157c8d785bf0b76019c315813e82b704e404f814d80024f7a081c625020504e6348803901320b5c01f889d0002056c0e981db029a157c7f19177013e0c1c912813920fe13cc017936709a602c45f180d6829b026416b8213000200e401f815b03b6074c348809905ae22742af809f023646bc84a830700fe01ec05880b906aa0b2c03282770c56124442a80390abe026416b80010c0a171c819814d09ea04fa0adc03901320b5c01f800100b219f40ab81bb009a0144a3c91a10e6901669488a36807f00043ef803901320b5c04f805906ba15a4183907f249a128c9b381c3007e095409e862902c20ae413c8276827b0004348888680b3027c01c809905ae0004348813d009a074c18385fd06aa0d7409c907f249a157c02c85a100763f0409fd1750916056a02cc059028d04f604f803901320b5c026830720fe128c0ab4137a2ee0eba02cc0b100b1048e05880b900b30b2ca35403981320d6404f809905ae00043488039009a016409392e120fe008c07f830702ae06d42dd8efa80b301341ae82d700021a4408d936719ca00fc10081bd027e1b9484a856b0a9641c201fc12302361a447fe8621028e1c9426486828073027c04c82d700021a4401f8fbf027a013409392e120fe03fc2c6859706aa0c1c0ab822100b218ac82685231a360e9c01c40599f7e1bcc25f8059020b148c01c40598aba016464c867b020a283c50d8a19026e42447e64105821a0a44119810513b5054e2cb81530d05016618e8058827b027c01f83fb0002334c04f800101320b5c348813d01fe03e40da413d81320b5c672406780f602c4755403f8d22026416b809f007e1b94033812303a62d24825946906aa340c421944d109900fe04f809905ae0004348813d007e055672781b480cf027c091809905ae0004348815502d605b403381690cfa46f20b4c1230236026416b80010d221a0c31a93790b2e429415386050c1210d43f040678d22026416b809f02da1b940b58355000205a433e84a502de019c0fd8b4e80cf115c0008067235d05be302882c82d305b40b5809906aa115c04f812302360b5c00086910d0642642cb8fab00cf065c033816882db055404f812302ae00fe00084a7099645d401f416b82aa000404c809f02460b5c348855d0ac245d42148605075e0dec0ab4169916a3eac825845710b6065c87a831b0d2a21ba0b0c025004e16820abc0010d22471a0aac69101320b5c04f84c70002048c09e937903c104f604f80010236026409e84c705ae1a440da406799320a44543944d00cd054e29d8ffe81e742e4018403995d6181401c406b80d618042ee80f282974b2494e413b93fa0fcc4e9409f9006026201fc603075e00fc04f413795e62b545768add08422b8a09ac597284504ce5c6811396fe3cc2085cd131ab20fcc6ba40fd80025092079cd1b0a3e47d2003c2c50432001a076c1c1022503361b993f080d315240ab806881931a445cf4099800a0262063c9930626251a062c04927e102f65788abb15da2a841f08af30d0e5192052c0010f8d028e000875d0f8d02660008b8d01320c6ca164099800231fa048c6210cb501ce300842c80bf1a6c0f485d325463bda02acf3b1a11011e2e5906f052217ba021c49b05c9007e1ca9230801f076c0e98b4880130f8c77b9220800f2bd45798af115422aec56580088003000491786910002001c16c801f113a363c0218eb3001d010e2b2801e801f007c00781d5000e0b643488001113a363c0e6859701fa1f7200fc001000e0b646c78691001e007c1fa811d0086074425940438d22001c00082d9001e363c00f83f50d06045c0908031096a0754023800700860972023c00705b20004348864e80871a4400382d900023e740168d8f0f9a2c2c1ad864f247e18b40be903b0885007e0ea8005003e0e1c007804300e615747c883fb021a001c16c804700be48fc0a186b50fda1c243c9805506e205ba023c005003e0e1c000800f008601cc2ae83fb021a001c2cb8eaf0436011c0644073800e0b646c7800126b2046c7784043801e000400382d90d22010c7df83fb210e1a0c2cb81d50501010e3488001000e363c16c800f0246046c04c400f8fd2001e000922f001e001c00f88551632000201ac1231ca1003e003856503aa0244007801f00e5003e0028001000e0244007801f08d200d40a78123008621544b48a1b0cfe2fe40518db5141e13443438b99136220043f683f10f921e1c79389d307b218c450c4035806a007c04881d500e700140008007001e053c23480728123157c003403583aa001c000801f000a157c0078091006a316417c85530ab6445201ac469029e02f434386b5100e) (ReplayFast.packedGroup 6 0xcfc03c8351251501e604f833f00f208240cd83511486292c5c7889511321a5c28a819283370d4452180eb171e096c34b8bb10b1e4db20c9c34b0d461fe43fd86cb0f62064c6fa88bb268609fc0cd409f80f20d441c8821321261ac45d6407983a2068c04f80792665099e026913d0249098e1698d6084b717d494d425592320c3448d4249a32a0d045224231907207da115c561247908a60fc813484430a3409a421f8002496a10cc58f12c9085e520833f1751084e28a81f6841b2e3c19f8a3a828f051c0a942058a165022080c101135e080e3de923883ff0d4415e83550bea503414f419b8336443a0f7c62103dd07de3b7839109c507be2fa873683b31a149d388bb0cce12520eac49f02e504066e28a12808b01146bf409f8002157c2ae93c3013e43d42808101179507461a88152839b0c344c441bd9daa262a0dcc2bb0556513c06141a3a4de49cc5e3419f89ae44ec38884d480bf163c02f419d800245da0cbc5971d990656000910681ef167407b40b3894e02ca0c4c6871e9d060e343911a82ff055c31b417d8d0e14ca0bdc6af1cf505ce19f871a82df105c330416d9b1e0ae20b5c6b1103905a62f0871e82c71a34696415ba5a209cc585415584be3ffc35b93aa82a7246419f896c82970d2419d8a62828f0d2419d891c827f1a3c2a985b4827350dc7ce4137862e25e2091d2c72881045690989be82231434562831712e9042e5d9831725a9042681c8317276900ee342803b0fe61a8c33393ec80771d7c01d41058d621ab464841038d2a1a4c5ef8cd881eb1a7c5e840f38aa6005408f90e88137026c96840ed8356153c43b40eb944217c41a48a2481d34d246d540cd8a2a25e2064c6af0d62300a062cafd067a2e9a05eca4124322ea204fc351175502661a4833b149901e62af91e280ef4cc44bf406588760c5c8f14059a3aa4b04554403b89761b22019c69f000d002628991d4800f02641ac8009013200cc01d8555000e0d546aa4007806600ec003809900b2027c08b82d70d22074c0108ec1070a2daa02cc0330076452404c800705ae00043488059113a02f404f811d004242640fd83070c0a13ea02cc007013200cc16b8059013e045c08e803f03f6339202cc0330132001c16b80010d22016408b812100ed016604c8355006600ec2aa8009000206ec084403b80120264019800100b200ec2a48fe3018a0264003803300b200ec04f8117023a0b5c3489099096201e201dc0590012001c04c8033007601941ae92070eba20f40e98d090192215441f8833105e1dec42140c98c5215a420e82b910f5019602c8009013200cc0008065018b0d54034c07f1aaa1ae475d4065813200cc003805900761a4416b889d00f100ee02c8009013200cc16b80010d2200ec3ae93a90ad6148c0ed806508ca117c08880d68077002401980010076004c01380b1110204543798065020900ee02c8009013200cc16b80010d22074c0348523013e49fc0108605007501ce4a3831b137900ee348803b000204da034c099264600ca02cc03300b201a403980330a92001c04c82d70d22302408e880280e700cc04c805900d20b5c000809f023a01aa02cc059004a000400981e080b3001c019809905ae1a44039889d013e0fd401081fb00b102f600a84af02ad01ce04c82d7006601cc00380010d22027c08b8077823a426441881e080e70004090855303760312004c09906b2157400480330d22153c82d9143000e158404c835d05ae000459f8ed90046009c44093a522821bcc2af84b519ca1a0c2dd85bf0afe0eba004c56101320d740198001001206ec875854f06e6431c0f08025018500262a78001250606ec07a855f0aba12d485e837302ad001e04c835900661a44004946700ee027c019811d022e00242aa809905ae00041aa91bb02ae339425590bd000e44bc9b1818c800f0264019809f023a00048dd8077001245241aa8073024217f4003947d06fd01de04f8033023a045c004809905ae00048a1810280d746ec672400980e6026401982d700021a44035835d0402027c08b830719ca15a400481d31fc634240c393e70572009c27c80ec8013027c019812101320b5c000835d04020d5408b8ce5023a0434039807702ae12ac2ee80e908d202f433d8c990012042c0cf407780020d7410082d70d22157c03b406b80e6026401982d700021a442fe80c9013e048493f806b03a6001406686b9030e34249f392dd1d76052c010803b01a5033604c80330002032404f869105ae001403581d31aaa033401084b10aca0552066c033013e0484064806b03a61a4404c82d724fe047400085fd1aaa0084079803b0cfa06d40b180cd225e14a41d740cd822e0004225818d01d64504069406b8d2200cc04f812101320b5c93f811d021a032400085db00e60d5403580e90199042685e939a819b11a416d40c980e6026401982d700021a442a78b0b0c5a074c82d80c9022e157c6698ce48193153c0c7855d217a00ac08480ec80e702641ac8033000203248a48d730a9201cc788849c819300cc348853f0066027c08e81210132033416b869124fe048c064806b82ae12ac03541238132000409c813f06aa048a09fc13903a600cc04f811d0242045c04c80cd028e03ca09cc691013200cc04f812105ae49fc08e80010bfa0334941806b0ad20a0a035c00100d5))))) (q (q (q (ReplayFast.packedGroup 6 0x26e34f88751df50196072883901360192059c3930b45026e34f8137022a042446687f30f72163c45794710a4e21d45ca80b3077e409c1d581f503ae073c04d41f583664d3c7cd41d98c4a0e1412f410385ae41fc3ef830681cb1a7c00380e50d3e03fe1aa8b9481ef41fca3c830701fe4e3a07ac0250026078a072c1030abe0d54000883901ca03d409b8c8d072603dc2fa92f9022903de0008fdd1e4103960ec868f0aa207ac34f85fb06b2040c0ec80011e4204dc43a84a30d1e075c11681f710ae03941cb8675189d03962a8862b01ca03dc0fa41f796f222920ecc0010d3e04dca38883900020814109410383b2040c584820f020504d63159100820707640fb80010d3e149c08182b110ae073c0eb807f013601dc1a68d088207308c0ec81f70c56000441c81370e2e32341c981350bea040c08a86a30b1e235209ac0010d3e20e42fd8f2103f2228c3f981350d464adc33586e083ef07640fb8b0903ee083e0ec820d80021a7c43a83590ac20d742ae8b3e83ef0d5434f8c23000220e4a3881f7040b0d6491541f5839e08b4684885683b30d540ec41f39c9e0c1a0ecc00110721a7c343887503b217d40c08f2103ba18ac085862b06b215841ae82291a120a9475a80c28217000409b8001022220e41ac822916f2042c9528ab5269d0776088869f211251c41c881f7041e0d241a286951775076600081cd822a163c0888839070103de2a880f7072e10141358448837b4ae40484065822a01942c78380826f04dc4dd418180520b840f98ce482cb02442b48ffd213903b604a85551bae09cc0c640e5839e075c8cf8d8a81af0f6434786230c86065c2518f3b0dfe2f6427888a8818b001401ec5e5007901de04a855504aa3b6a02dc623011208340b2403d80f200f402d915b0562068a02dc07900b6035c2a9868f007a068c15894191cca0d4435d836d0e7a397c3128357033201dc072850b018a0c349da881f08390396356868701ca25c445d87ab0f722c52072c30d039a442c4c2405b807a068c02d8078813702cc5ec405b8562215c0df807f0c560d44044836d04aa342201ec03d00f2068c7e7915b0ac2444a01ec03d00f21a1c06b868f0aa6016c82e8da900ee026c0728b9b12a23fec4b640e5807a01e406b85530d1e016c6d48077013625c482e807103461cf47b193c30722039204dc30d28b2254a02dce5f007a035ca0c81a300f2022439e862d00b6066404d850b018a0c349da881f1ec503164118f631319026ea0c803d018a25c445d87ab0f5a1e34351869706a2026a062c30d039a254c1a381d880b701e40d1873d007a035c044941903420d441b6887906ae414c1498143083a016c54a80c50d4608149da40c58fe61fe43a986cb1bea07345d380c5028a2e4a06bd41901ae07343bd81bc81af50640de877b12e1016e1b6859701ad00f603c803d26ce03b402d40e58d461fcc049c7b90b51016e03c803d0d1e203c0d1873d00e20d5c20e821900f200f4347880f03461cf4038905306ae016c06d80770302024c1c58a99285d024e232845f01ca086c13f80930cfa401c0fa85c8830301dc54a942f071601e42aa869f0436060429384dc80b701e401e868f101e068c39e80db00e202241b6828b20a60a4c13e843f04f2077420e805b04330334102938c83bb1cf4829836d0f4e035e232941d0b81016e03b8e5f152a1a8c3f987f90d964aac3178a471ead00f601e80790aaa016c56481a703ba035a106c1a703bb188c862821920a5035e03c805b00ee07742aa8ac9034e414c06b838b285e1a5c2b4820c81af01e402d81a70aaa2b241ab841d00b601e40d3855515920d5c829869f0a46117c10d846522fa035a10dc45f01ca110a02dc07902ca01e412e807100b60e2c1ab81a300ee077439e942f0d2e1074106405b80f2016c0b2c623218a086a02dc0790aaa0974038805b06da0a2c160862720a64ae4a37405b80f20974038855506c2059434f836d06ae077411f91d90316023c82982c7041215a4735851f22fa06f41c98e571e6e3e1402d8f04847f01e41b68555034606e412d943d005208fa13cc55504f2062a13fc4430302475a13ec55523b2063408c8567217909e67f591d684e703ec79a425b86a215548ec818d01f63cd485e83ff08be110a10dc3510436023c10c8b328437155410d91d884ab069c15888570486030c2008b6b24064a4a11fd2491db5086e0c680fb1e6a21c485e403d80f2086c7e786230ac22ccc05a808f090a13a411f803d009e10141d0421b82f215742b092d1011e2cca076c55d0ac22ccc1a8808f25a102f601692cc81372bdc8a88b8e813303b404d90bc80f3179403c869f000e2c3a03cc00501320c3403c80cd061a157c5e5407986a2026434b8079017a1a3c2a8907b0d4603ac3f940bd81320c3434b86870d4602f43f9409986a2026210cc623281d032671e832c813303244c8851501324cca064c3510192157c5e640c98aba032404c855f21ea083634a898c83bb1a7c8c540bd910a02f2075c0eb1ead07463578218832707740c9821a8337120c048856116b20abc0614057880e015c0c9c67d0669026604c820c80f31a7c003807880130e4c00440ad8fd203f416c8da2813f02b47ea4079813e01e40e6409f92e201e62f28b0f04aa068c03c809f0692084c9c6409f861a208c86a4079813e) (q (ReplayFast.packedGroup 6 0x14041ac931300024b8c070806f0aba0192037c9dd142240fc4f540658b1e1a1c037897313aa277c4d0806513ad0386343898113de278450b8a13135e0f9c34c8499040900ee00a86a70bee00ac1ac9313000200ea032c49f05a618bc34c81a4807741e435385cb0a021a1c01d92e301c21c8c4f38065140503860808980807728045098ca90e4500ce346867d0d022d3a015c0150056072416186a70bee41e428093130aca1a1c01d80e101ce0e4c4ec803313ad039e7e58fa50f7e1abc338879313ae4d2c4f940e193c20f9c9a389fa807727745f889f680671abc391402b802a1a9c2fb90790a024c4c01584b70a4200cc01d855d00df0e4c7e587bf0f26475408a89e480770e4c9a3855d13ed00ce1c98a13022a27ba015c0150d4e17dc2e5802b006648cc4ee855d01c2275a019c0150d4e41e42fb85cb0a024c4c343803300de00ec4f980e18d5e093a01dc9e7075641e429086a70b961404070838b072200ec4e540e18216036c181406f8d0e1c8c358867108f215c43d6879906b201ba01dd0bf10e2038483a4033a0f2140450087230d620d644d5402b802a4c4c4f0802b0722036c4e8402b802a4c4c35385f71426172c34392310d620d644d7401581ce157c00a401f8d0e007a00ac0090066278c07389f1002a00ac50a835d0ac242740618489012228642e881f48057306c00ac00913e2005450a82150066039c11580b7097e14942fd83c1286900560048a1b0066005450c800913c627c424c84bf0dc100560048001143600cc00a81810d6200ea00ac59703f200244f182df169e339400a802b097e14941d08dcc8077002401989e3097e0072019c0e70abe0d64073854b0d1e00040048181006600ec0f59471142a1ac4382403b801200cc00089f1142a06043588687143600ec50c806588ea145a01dc009000227c407380330aba27f410a8a1503021ac411580b5016e03c459f803b0c4640ec87d806481e302dc000908902be05242fd83c101e100ee05b80b5167e00ea019c00913e21a3c073856101f21574004800113fa127c073835d0ac206042a5813500664224343817280670d742b08033018504d600089fd093e28640c0868728e204d48ff9088826b27f41f98181167e336c4b440338df6023c0c8818d006642f207cc1f904523f64312908d1cfe0552073c359001203e450c813513c6039c50a85d1167903e61078009000204d44f180e7142a163c9eb80f90ba20e4c1ae81650aca27f495c91d50cca51c2107c009026a039c50a8d1b13e2278c106c393022904d61ac81350012039c50a800103021ac4382936728e106066cb8c80829f0e443b28e80826b0d64004800101ce085450d8a07138a11e434381811b2d03e650d93d7029d039e07c820d03f217d4972835d213a107432e80e7026908361ac80091436281c00484790bc21a1c4d889c503031ac46ce83670ae903e660d83590002002450d88c301f2053e0c08cd1029e32020c0cd9713c6053e358801c81f300040048a1b0bc2149c461818103f21a1c0a7820d200e135426b8033041e0492019c2e301f200ca107d21517b20ddc2e4414f8a8a15442a9814f091601b40d98d9d1f320d9c4e2420d802a44ec3408ce482f70e449c441118d0e229c47c890711ce22dc2c786b105a605ec4788fab11be0e4c28281108307163c0c1420585a636fa0fbc58f0ba208ca0fac4990a0a4c320eec47317dd073e92e8216839b174487941638d621c8a09bc50f021104d62fa9456822b0eac34c90d081af035c2d140b381662c7a088c4990d3219da085c1771f95042621b866f0ce241442d340e58cde19c49a585e10ddd033628780cd22e2035e33881cf0f7d0336343843681674ffc28b406da06a48346b6403b80ca093c01d40658d0e01949188b8880cb1a1c9c2923117e900ee1c88d1480130194004803b002600940f0403b8012000434f835510e900ce0fc830680130d54004402f8802498a004c033001100463dc853926ba16a2004c0110abe0022008c02f02220042017c0090abe019418b8d0f022225d434a883921ea1ac40594009801204dc28a801180ca255c41c806d12dd002609b800900ca039418b80a1147e145418b86870aca25dc35790ee801301940048011191a2efc06688390075004609b8515001204244dc86af0aa60394251868f00ca255c34f88390d0e01b406688070e6643d411887b3022a19a4a3885a306b2035c42386ff07162e9495b8011047204649369099005e0fc41db844e819b0d6457d406d868e4cca004c0650d0e0c5c687810912ee1abc3f6879300da0024646406d80ca0c5c4a88137021225dc357806d0fe6343c34f88390d0e033410990f921ea51c408a866d06b2035c6cb8f41256d04262b280e480770e4c01d40e580ca0d6457d810910724cca059c35912d90196019806481374c041b6406586aa026c2af80648137019434f8875172a039404d81d703f24ce45f390fd1b15026e09b8515107204542c790f90fe61ee404d80b31919026e34f8115026e145487c87f30f723a04a38809b26ce3c8204dc6930d51019634f8b9501ca20e40e681f90222019464685250726406c0eb929323e216642e240658d3e2e54032820d1072077409a80658d3e2e5407288390d0e04dc084806501363c84293816308f240ac245862b28ce042a0e7c7932695) (ReplayFast.packedGroup 6 0x2c61aa80590012299c83c8fc10a41016607a808100b204041aa80f70166002491789e913b60d640048f3320f214040048a0913521ac40584101858602ca07fd313016503de02c80092466283a02cc05901eb00241aa941681cf151c2038cbe80b30164059c009141d02c634487ed0f364582040c3550012331a03ec1b317c204a47488d9480b30d54004805906b228344ff84790d4e172c79989bd12f6258c4d482990d162e42034c5d713d228240598a0a80b300249898cc680874a9450640358d121a2c5ea400f9a4e111a004c009001e001a011c11b0069006e3438800802b2a440878d3a8013003c00480fe801f003c03d8023002601f400480430b06200c09380150a9e244200ac5830046004c01281e11006049c353800505ae02c4040807b00fe01f434681b71aaa01a49f4801b27ce41e42f988891e86186c18381610029010e007800901e9003e007855d001e010c16190790d4e04942e585010221010e004800f058641e428e86a700b217cc05c8101008502e616b811f1006074c0734043801e1a9c2e590790a020b0c00480b90086044205cd0790a3a002449f4059801e1a9c16180090bfe02e402c82d7100603dc08b8ce503fa042e1ac815480b3003c02c80b9021641e42808355026a0d641ae81558ac22cfa09ac009019a0d641c98b79268d049624d849913c9042e00790790a3a04061aa810a817341e4004851d0586040416b80b882230e4c82885a8821725cc18a89b480b3003c83c86a7001217fc2e5851d05860164002810b100603dc9be81110086214c3c887bd072616a2088c009157e2b6ca26833906b22ada07bd07905ae1474353868d01ed042e83c82d70a3a0b0c05cc06b2359016600790790a3a1404004810b00b24df405c8d83019a24fc24d86e1129502e6346834d02b6456a02cc00f20f2002428e85010d0e0d5405c80cd127e1abc1c980590f1e1c3449d410b8d4e172c83c851d0a0200240888125019a24fc320810a824b0d348ad92d106a64eca088c0090d4e172c83c851d0a0228741aa80cd127e042e35790f281e31a34a3340cd928625dc18a89b8817303c448a401f8d62007a007c0090172003c066810983a6076c40182d70d1a41e429083051e0203e408181b5022e461a07cc6a70d1a42642dd90fc819b0d5408486a70be602e400790790a42002407c80cd0c52042c4be89730b960d641ae8569245625b415c8b3d0d6225fc38281bd12e1042e35385f320f2140418a89b5137e0e4c73e87bf0f2613048ea9295263a26e2066c6a70be6172c004893f06b204941c980cd12910426007800906aa03e46c181090bd2044473c83150215044609a811112e504d618a8111136904266c180f91276042409a8fdd154d04d61a08065127d04ae7b086731f1104461c988a308f200ce3b88a6507dd003e05c80090066200c007802d02220b5c35381c90be6039a088c033264602e434682d7001e200c01680090dca17fc5e180e680671a3400490790d4e072428085cb06aa03e41ac812b0be600cc088897501f225f40a7880912e1044635385f30b9607243468315022100ce0e486a70be6172c3468809006504ae3438d83025604d409bc96d2456058a09ac3152456058c4ce412b824a1c8c3588938824b2a9419c8341154504763ed92370aed01ae16b8803023a045c03540b98202002405c90790a420b5c8d682d70d1a200c941811d004246ec0e18bed060d02e608080b90012072435385f3023f0b5c1ae81bb0402339205cc10106aa002408f80b9024a1a9c0a885fe824b1a1c092812b12ce27841f38343026d04ae2f1829b08f22fbc32683930fb6256c1a18f56824b049466785e902160e4c2d487bf260e200a092c4790bc6255c4da829707262fba05cc11f06aa002483c83590a0224ec51680b8823f04041aa80092646047c83c86a70a02172c2ff815106b2115c0928f570f561f6c8ce892f273a245a092c3590d0e115c4e18957133a11e414b8b90823f4c8c3438f7b20f20d64280811f15ce2a7c561856f1571047e49d8115929a245449c86b11b3d04464db89bf029e20244d9410b8a1e26d2084c50f127d02e634380b9127d040600481de81f325144dd831512f103c648f83151231039e66981f281730e4c0844033928a25044a4814f1279005627786de8013002400a8855002a412c0138023002600940009313006635740789079245e4284280851d0172039c7e78a491f6a231c0e740f1802a00cc0008d5d06aa4ec45bc4033802a02c4040807b004e008c009802500fa000407882c320f21a9c91790a12102147409583a11aba088c01985430afe3b641e340b98026009c1d080230256009405c8fb526fa0792078d22f002a0d540008d5d2762000400a80230026049498980bb0162009c01290a12102124c07883a11f6a0112078d0790a024c4c00a80010d0e3eac0e488b302221c8c41f40b98162004c84080b9004601fc430824b008900561ac8355002a039e000922a81c3183439d874322d21c1c6908175046a020c8f3406f85c643f2022c36f064900ee981924a802b0d5400a402b823e011200ac015262600ac01d82c3245e41e435381c90a02172c343806f01c20e4c8798b3d01ca280a070c9d913be1ab4391406f93c2285c11e8b3c80cb00741c980e4807700ac00a803b24661a9c2fb85cb20f2))) (q (ReplayFast.packedGroup 6 0x7040f24205840a05ac0a9403d930200f4989815312e1006e62086ad00361e742ae89770d1a157c4ba8fbd040b413c4b841e5a46625ca0a9c351034625ec0a981e512e5054e4bd83910b521edc3e181a312da24d4102800912d60b54107897d039225d434e8153130218a4319415392ea0e442d487b90d0e054c044862512fe36fc24f89770aba25e49dd8a9a82a725b435881532125083e3a081c912e9079625b81e5037e25f2102c97b072225b44a8833d1bb907962c790a90f6e07941a8896c83cb0024358858f0d0e25ac34d82d50d8a126424d941b12e905ae0b58983037b079408d416b92fa1a34239881f037a18944bd83911d021efc3dc87870fb63c9c326842707e20a4c041861b048e090c4b686b102d61c144b7815320f20224585873d083a14820dec97f037a18bc40d897a84030024579820112fd04ee09d8a1884030c2c63641fd823600140d141fb93a64e8c49841f990320cda0f9c009133506b60d690d283d7076c03c8001128a0c3c00289ba83cb0024062920483b71a9c08d8009133603144c941d98fd242dc07d947680f31a9c03c81d38236215400290d5034505d6353894e8267253c93d8ef512824fdc49f40798d3e046c0028133001201e40ba415b8012056a0e6c309132904ce09985610a9e456c0d58fcf0516030c06f818d16c20d4487541a38012068c58d898282671a9c08dc133023505568be815482e705cc4cc41cb8a1e19649a5405f890a13a201ec981007a046c004896b0fde4c4c49a403d807a4c4c02f803d16b2077ca1481b10df100f6004803c80bf002402f803d930600f44bd405f8906002486d82c312ea25ec4b5897d03960af449a83ab00bd072e313865a837725bc4b6922b037506fe4b9897b039606fc4ba41cba45e24d42f4918e837f157c4bc897b12e63f744c085f3253606fc4a841c392f625cc1c981c312ea157c2b289791cf225dc7ee934721ca2604620942912e1070e4bd93db12e6137c94385050f221e3c3de81c30aba25dc35781cb130217cc47291f712fe20d44b841cba4d61c344bf801d12324df468741c392e625e42908fdd0d4a26020dfc12f06a206fa097c97312fa04bc4ba81c196060832097c97304ae157c2b289770d5e04bc4b6835112de343c73c81cc825f25cc2b2897709361abc2af833d037625bc1aa812f12d506fe4b9922f126a06fc2af85651cf225dc1c985e9289106fe4ba896d0d0e0cf435888070f1e4a1a0dec59112f506ee4bc93db0d621b243d58e7903764dbc4b841bb836e06f49ed89790d62201c3c7897317ae25dc24d81ba837b39e44c086b112e600744bd41bba69625ea0dbc3610235031e00080c682b74c840ad405d80ba4a4a0d2c43304d21232027c04f22f23cd20c3c4ed226900de31287a10dee4fec01b80f91da10606346875082c30b4c7ea82390f6e45a419540e7894a039a07ec7ed21de1e940cc8d1c818f002406340738d1a065435385ff0b2e05847ec8073237210a407e81cb2185059e004898d1282059c1878005136d04ce000813282eb0024902417393020c244e1416792820c2c4ba416589a23cd20b1c6231d0502be09080ae82c318941108ec2806f165c3488803048a0764026803682b725ac27089348267002409941558322063407d9370829b154c6c88c490c8a12a488a413584ba0942092c00900f1047e27b880c8237002492d4111837e079400092168217087c5c64109a11a4f2456f8440820f42ac1dd410385a6164419e81431fd613f48668754820325a411c89b081ff012482d81e081f302d41af40978886472c0c5809681ef20c40e040f581ea255c14d829512cd03d614b8295138502e613882c480e73ffc8468fd880df000488e86ea807f379c03483d11d3d00d684091ef24a1002601a8009108500d601f803505ae1a44037800100120d5403980b9009a03d40e98379060a03e207ac009006a00041aa806f007e0b5c05c804d00e61a440dd91bb21360c1c5f6907880df00fc01a8001001202e400280730586072483c80f5021200fc01a82d7060e13bc03780010d224a0c3fb40f5806a00fc07a8009000202e4002807303923d1407b86291fc6040c0c38f4304ed03de0a6803481eb0d5401a800100121c2c039406b800217fa01fc35501ea00d416b8001001201cc07b93231006045c035804d03e6074c01f81fd0216042207bc009006a00041aa807301ea0b5c34890790d4e02e40f980f70dca16ec29086830aba421a07bc0f5006a0b5c0f981fb0d221b948d740f5816600d205cc803006901ce0398a0e8167000405c408184763f42034c16700d23d6203ec4790f2d01a60b38ea31dcd016686092c2806b00d404040438a8e2f3a01ac355001200d49898a66806b01a401a82c306aa016201ac355008600d402cc00914cd00d6034848b001228344ff89cd020e072401a839b13b6143c1c78dcb0e460d645e0404386aa0024533805900d2072400480f113fe276c287803517c201f40219195049229c2034c0f501fe01a2058c62f1b4101a6034800906aa28344f48a6724661a9c91789db0b96282405883ed139902c61aa800900b201a4533868d209d01a6004806906aa299a034c0590162002434689ff141a41e435385210bee154c2da8068816302c41aa81b3001228344f48be114ce1a9c2fb848b1412392408383ab1f15) (q (ReplayFast.packedGroup 6 0x4944d589a90e0a053c09b865e82f3051c0028d0282eb26b4067899f022605ec4d440cf80e605e468180cf135a044c0ba4179819e26b40398113000a051c0bad44d1351033e06486270ada064c47285f90086033c0bc88ad06ae00bc2b540cf933a0024187898480e7032406789ad112603244d480731356267c0a789a30aca07244d290e5134101ce06789ad019226a409289af00e63f744d041258be62392039c0c9019e26b4039801b0012032491789850616010a039c553000235cc99190e700e5033e0678125135504ce34389a8819f032408988271352033c07889551faa1ee43ed8115135e17cc89240cf9352032406789a3133e07244d088350aca2692067c9a90192044c06789af0266267c07889551faa1ee43ed811588f2044c064864d052e0452099c591022614249e287bf0f624dba092c1250266268a092c175134a03244d48125133e20d40bec1c9134105d609981378aca268a099c9a9029e267c092c0c901e22554089825928b226bc8a4801a822b48bc02141139352044c2f089ae8227033c2e889aa819f436c064c9b1001202944c24023937e26d401189b6814b0c34189801b0002010a04fc5e107220772049c9b7231e26d2021c1a90d3e010c49e8037003606240ba83510126080c49c4093928e172c99e4043806e062401b801b014a2454067894f013e24cc1aa80431f8224dc4a1893f05a2024c1a889390292032204fc1ad006e006c4a380cf129e0294049881705a6027c4a28113129a189c0e289490b1e4c6c83c8755199a252c89f81790a41044e358894701261a1c053d0790a021c8a04fc03700360b4c3588327128e095c48a855d0abe250c4a0849f014e25342f0817d013e2524321894a814f24542ae894302920c9c0af8257006e205c0cd92331296079ca1c81291dbd029601b80a51126068a052c0370036251c4a580a5126651642e5829102e902964a3894b0126513414880f1129d00de0528037128e044c049944d228e252a052c115129a17844a34037822a253408981a9000a00dc4a580a5128a029c28e88c8814f024c4a386870d5a201c3d9926b127d02960498947022a25340d48113014a25048738132814b024c4a38687127a001401b894b0d5a201c3d987ed0f2606a434f811325de24fc0ba85cb014d00de01b80a50aba250c3578124814b24f40528944806f04544a681130d22024c4a380370c4a25243c5808912860f4c09b40a583521a7c08a894d02261a444a3817520f2172c2808bb5127e154c2da80a48267019449f4125928e1a1c049893d0fda1e4c0d4869f022604cc05285cb037904560d481250226452408a90db1291049608986af0d5a250c4a585491ae504564a3893d01261c12089c1150226436c0dd4113928e04944a480051276044c49f8915128e06fc4a282c312820706282820c837f251c287820d128215944a1849b03950456089893f0126251c4a68115128a01962878064837b0f4c8494125824a253a08ac113127e251c34380930aba250c35787ed0f264a1c2af8940822700140898009129e001449d8915128e1a1c0de817520f248cc2ff81bf0a02251435786ad022a250c4a586f70dd506fe4a3894d0d0e07244a081bf246625120dfc5091b3d06f649b80050392436c4a08949075648cc05581411c9206cc7bd8f1b05fa3dda0ddc94f024a251a0d4c94f019f251c01ec0090079024e0d48691128e001449d834506860ce448a8933127207f49df893f072606ec04987ab01e224f4979894524024df44a6855f1296033c4a041bb8352001449d833912720d1448a81fd277e24fc1a189330d22251c2e885e112922534a1492010c524c7437b893d128a250c9fa894a835b0d4449c41a980360cec49c834106a224ea0c4c00916ed00dea34803682f33ff40d4414f8ba2053a0b5c009272900f634f803c82270024089410b8012042a0adc0092641054e004860e826f17340c44123845a091a075c7850f7a4f141c8858d0245033e2f081f4817f50dc0674085810a1784239839110ba109c33787830f664f12050c6070d1627f409d938280eb0bc400482d1133500f6062811a803704bc4c186a712f604bc4c1803d0b96006c4c085f902b5015e34f81a2803704bc4c1868d007a015c00d821d01d5015e097898320f225e4280805702a625c491d839101261eaa02bc0570a0225e409789830d1a25cc0dd8bb5101e25c202bc68712f224640d9896f0142140431e84791b3e04dc3578075017e36bc4bb895100ae122a0a9c0db01d704bc4c1896f0d0e25fc03a800912d603ac4bc90790a02367c48c80f102f225444b6939d235245a43ec40eb92fe04bc4c1854d01d625f48db862b04b22542075c96f025e03ac4c1412f8d3e06f200dc01b12fa25bc075d2330385006e2d5897112de174474087b90fb6046c075868d025e26044a892010aba006c11b897e825f16ac83c851d025d03ae23990410c9a254414d816b126900f6346881f038225f491781bf126a17a401e815312e2154483d8951052e06b44bc84790c9a1f6c3dc8fd512fe0d4444980ea835b15441ab851d035a40ec2c541c18ba200f40e0897107223a0483c87bf0f7214043ba8a9b174625e416189748383174401e85ab0d1a07044a882051f8225e47ee89728383174401e81c112f23f744b98c3304b225fa0e0c55f12ea) (ReplayFast.packedGroup 6 0x1a9c2e5800d022e00843048ec12506450c02180f9010e00cc027829b07cd01be01b80070d22008c16192330aba03dc83c80010afe01ac2a7811721d603fc0c6406b80ba00dc0268023000e00048ba8005032a0b0c0a0923320f23efc09391bf0b5e15f4031405d800e008c0029079001a000434880b9216500de0038023000a48cc353800d000242c401b805d058a03d41ed80ca80bb001c01182c3000a1fa4353855d0cbe00a491985cb2286013c19c8001006e0c3c4c980872125013e04989bc8067013c03781148047000402180ab000e1a9c000800d0012001405984790146172c28080230526470a011c05d0012001c002819501461a9c85880ab0002003405984790b96140401486b1004601ac4de8073136a0e4c442803280e702ac00386a708f200240028195216200340398ff701ea21942454073800e028c28c80ab0d4e11e400481952162172c00080ad17de330c112406b88f2172c280800105360c3c05688231326122c343807324ea262c057891a8047001c02e80290d6202ac3538001001a002400280b308f2172c051850100460a6c18789930d0e01cc93a898b0242246a011c0a30012001c353806b216200140ca82f30d2220ac01190f70a41008e0038005137a20ac17985ab0d22137c28c80231e0e0e4c07c405d8012001c0358005032a028c35390b10156000400680b308f2172c280869105b244cc3f485211e0e013402e8ae109161d44970858d0ae21eac3d787b90d9619342d2829b137902ce4a68999061e270a056c0eb1c9502ae0a8806b800e1a9c006806a814741e4003405d8d2222742b4811e801b067400390db00021f7c004800720f200140558569001a3b4c3f4816d09d604f2006c05d2292001c006846701460e6c86d800720f2000472e80e68157017405180ab0746001a055c05d2292001c35380a30736003423390db20f2001400082c30fe202cc7248651015605042bf806280bb001c05690790d22017426684c51fc601440bf405d80ba02b600390db0d4e41e409682d9015a39242b48108815b04b400386a706b6436c3b483590fd20494006846720f20014056838d0812044c0039233131504b60068467000e436c83c8005000204b400480ab1da61184031857f001241e423081b300c502b600390790a361464056412d800e436c72e9078824b001c83c90db1cba12dc092805d801a119c002805d025a3b4c048839b00021a441ed8f071fc60cc421e412d8d220b5c78341258002001c86d800d08ce002405584b720f2140405682c3028210240b38995041a264a056c001000e436c0068467001202ac83c8005036614842f385691ef62b842b28ed305b202b40b681d8810f021c1c8838f1869045617e8f2881f303e472282111f4103e61058c0c80df013c17e8e0507963caa027c2531c590036006800708be41e486d800500020454037805d01f206947f1804f07b50456000869105ae02cc27584f3036901be003800d0002436c055806f000e00049c080050d4e436c32a8037009e04540928393061e26d2092c30f1379045618789bf03d24462037c00720f200342be8501132626440278521131615942b883932616263a027c00720f207240378224801b001c83c90db1cba013c0048461000202ac0ce8409022a1464002800c822b06740039079009e436c72e800908c2000405580050812044c919800d9316264c4c383930019044e29080a303663e4c2f341098d22061c72440e795c2010a02ec69105b201448e7805c809f039c1c5800720f21404002811302120e6c8df85210c4e45242b2804f0fd200a44da891f137205243b641138012039c00390790a020004084839b237e148431391490aca013c3f4804300520c3c4c58991123622ac4c74109800e41e426684c51fc601440ab40e7800e41e400092330af23f8c1ed400d800e41e486d8001001202ac72e800d2012137c1d5814110be2652006c00720f2436c72e863d0002402400480ab1f62406422c82850b6218e43e8876b0e320ec400681f1061e07b206cc629016a0aa432d857b17c5033e0ac81f8819741e42b681eb0196033c00080d90262002407380eb9f4e084402140e78b7a02aa06cc2c30012000401b8211250641840ca8252819f032c2be8e4a81970b0c000812d1c9216f42dc92831bd902a615080d9019637c2053c0b701763d8a039c4791146220a014c0c90052269c03980a70d1202a2039c029134e032403982c3134501ce03989a10052269c06481130a0a033c00d8147068e25544d4937d03ea26b2067c029134e15744d280731342126c08980c9000a26746818b3b26fa450c4d6899f288a26a2054d2331341029e01489a70aba197c03989a1100e1e3c01489a70abe268c94389a880e700a44d39233019100a601492e3019e26bc4d68073014e1fac36588070f66044c23c87230152143c4d589a1022a25544d48591278a3f044cf40a7814e268c064868902f9029e0998073019e26bc01492e3010b1424391407380e605e2014c07302f226a406789af0d0e0324042899f014e188c06789af00e6197c2b290af0a8e268c08489ab0a1205a41d589a11ba6039c0048029130a11841038d9905fa36da042c0cf135e1a1c039891d0226105c1c8808512aa189407587af0fd6197c07289a11eb618ea067c0730192033c4cf817902ea)))) (q (q (ReplayFast.packedGroup 6 0x9c012403386a20092013c0110c521a3483c82b71cca3fc406c9067016e310c39c86f9007a155c75c84c3012252aa012c011000e4c4c0664013872619bc06b40118022009402c4011802227ec0098007004e006c1858355131d004e003801113f6009c5de830b0025009e4eb8fdd13e6010c161922f13ca05a44fb40138012304a008c011002601644f2923313e6009c4dc83551f82263c4e4830b029e250c91789f6804f27ec02c8011002627940198027246627cc23c85e10d0e0a6c4a180371392122c0a7808513ee17dc6ed40378d1a0342019c341067626e41a88028804f1784343923313e611e456387db0f723f044e480610cde4f12012c0091b8d004602c89fb0d1a257c01289b90532004491989f2804b0d1c343868d20f214744f98011052e250c917835113ee197c077401188f20d1c2f0809f158e27243ed85510f721cb40088fd50efe098434089f913ee08d4023401f80120c641868aac8017076c052800380d6006c00181d30016007c01384a5004a0d1c1a4833b12d224c40648013161a149c074402583a6281c012806b00361a2c0018a19003e1ab40058027094a1514036806f138a215401b83f10aca15042b385270aea00cc0cc8089009e18b201bc1d3140e007c4e9800314321ab40128a1b00d6006c345800b004e1f5c1c590d91b55009e0e98a07004a286c00f806d13a6000c50c800b0d5a01bc4e2806b00361a2c4fe813b006e1fac40087850f3a1af481e89f106ae009c2b481fb0822097409a810109163f6a01bc0031432007c4fe813b00161ab4035801b0d160d1c19d89690192009c1ac89f1141e266c24f82fb20790096507800b03a6000c50c806b003600dc012803b0a4e36446d5810d0716337c03a403b8aca009601b80031432007c035801b0276028401289f0806f002c035801b068e0d244b4875d126100960018a19141e164400f89d3001601bc4e28855004e3d8c0128969141e000c50c801f0016074c03789c500d6006c04181fb20ba154c0d380290206063200fc06b00161544347907b141e007c00d8969000628641919458803f4d9c005c06b0036002c49883491b0e000c50c86ad0d16007a005c06b0036000c0e9800b04ba00a4169803a8017010403580950aaa00dc1f881af01da0664005846703a6281c0018a190d5a006c345807f00520cec9eb90ec8083283c03789c5006e278c0018a1900d6006c4e9813b072a1524020808b006e0fc40e989e3140e000c50c86ad00d6006c345833b0db6201c0a1878f1ece4bbc4f840418b220fc43568235019e00a419d8040806f01bc4e28037046a000c50c806b0036283c049926c806f01bc4e2803700d6006c507807b0562016c19d807f0191016e0018a1913c61ab4035801b0d161ad465d874513a601d442b8d86806f01ac00d803700520b4c001803b943225a43458f40806f000c50c896900d6006c1a381d30d5a1a2c12e8d87003d00961c88424803f1cfc03a4003941e01bc4e2808b0012266c00f8931013201bc4e28087143601ac00d868b0d6201ec00189d3004a25a40fd803b029227f42ae8a0700da219c42c8501114200da01dc1450eae1d64397870704ca48d40b840038076007c498806b0036065c8578003046a27f41f88d2102921b7201dc06b0346285404386b1003e286c012806b24961ecc4b4893100361a2c3764025803e24c403789c50c4a0ac404681990076004c01289f08077007c498809900d6006c6c380e0804b01ac00d868b26b607544fe401f801201ac00d807f00520b4c03789c50132021c50d8855133601cc02d89d300ee2854120830b0076253c00f810d0e7a278c0a68f63004a149a03bc07f00de271403588550b2e01dc051d0532372118c36140778e7a068a039c06f138a2154312807327f61ce2039c06f138a189404489e3133601fc0148099010e01ac42a8a150482007c4e9807700e5026603789c500d6006c049c33b01170d440644087941e01bc4e2806b003601fc014833b0d6201ec0f781f7142901fe0378351138901ee03581a280e7218c00d406f836e01ae002810a80bb10fc9f4819101f6059202cc00700350136004938b270e36946c540258aba0262009c013027e0132009c0590392004c0eb81fc80271a3c004804d00ba004c00380be80270134003868f0c4a1aec0098f6301b64d6c12280a70392157c004840d0c4a097c30b82b5000e078c04d8625011a1d2c75c809101a9004e009802480bb0d4402cc1c9023501360e48027801a046c02c804d21c601343ae85530abe001c347802701763eac0d088f3121e4e9448992af20f60e9481a890511a20e440b7404d8946046c035805d0d1e01540268fc1094601cc025808b09b61ae403792c280e7128c03793e726ad01be15881fc80d70d4408d405d82363f042af80070012128c347835100aa00f42458059234606c498080dd27ce067c86584db021a4ebc2c684f101a6172c00d80290dd2283a02cc08d03f900f631482b700b21be2012c0250079013e82f836c807b01ec03f93e70562078a01bc50120f24f5a019c1852276490c26b4023868e0582010c0b52311003601e80c7025d001e0048007004641e42ae8037009a0bcc037800d00d6368c2c2811104da1c92006c06f1b1e017401b82f3009a001c3488023058648cc2ae80f7000245d400281950282) (q (ReplayFast.packedGroup 6 0x41d400184c7009a09fc015404d807a01cc0049079098e00c439e8ee320a600041a88119009a48cc98990750052016c72485530282172c001836d011a21dc1498057002a019e02f805d00c7018c17e806580ca0f7459040658b26217a031ccaf10be0f2c7db405d804a01741e288ed1c11017e02f8992804b38fc71a8e0d004a387202fc997108a254a001c03d0aa646dc01e86a7007a000c01e80730bfe00f483c855309a2002403984c5000a00440eb827506023f04038818f0666019a02ece0705fa38ba023c0470031016e0e4803c80a7117c8e2404f8a56057a026c52b217900062b38000805f0304017404b801205ca012c02523d901260078180808f1abc07e4045a0f200f201fd313007900ce001803c8063013c103402d8aca0002013c00f0079007e2528000803335fc00040158aaa01aa009c62b0e62014c583400f8aba41e428e851b24f215fc00a80470026003c03a8009008a00cc230915b00c5003e35390790a3616bc00c802d001e01240f04013808e00542b0927920f2146c007855d00021abc0038009006e01e423081b9044e17e402480270025005683c80150a3a0e6a00ad0790af249e428d851d001e157401f80b500960054026816306b646fc003835d00b60e8400b82e90062010400f404d809a005601f90790a3a49e42b0851b001e1574003801500ba41f200ac62306b6017c004801480bf001c02e8442809700fc14580b520f2147493c852d0af215fc003804b02aa01b202ec06f2491012e83c85790afe001c02e8064807f41e428e92790a5a15e42bf85610aba001c061803f009601745b9404b811e110c8ec805f257a188c845403fa0f2147493c857f0a36003c2ae86a70b9600dc02485f72162001c0948001008a0e2c8df815d0036002401d803f009641141d04045800e04a4022800908c2504c0198408804f140420481731162009a028c993061226f2024c5f71c91003e83c800f008f42c4353400f8afa146c0078e490ac2001c1dd922f0179003e2bf851d000e003c2a780471db5003e2ae851b0a3a01bc28080070252003c023804904de15341cd81e3008a179c03a813107863a441b3808d002608344db400f8aba146c28e806f00a2003c03ac0d300e717dc01b40518aba146c28e806f001e034c0048037011a00cc116846100c5003e1cd8051237e1534315800e8027147400989b480db157c00385610456030c2bf846106ae0d6c1cc806d00c500ee3578925093e246c492892912560b4434e8182802b005401d4033802a00ca038c0152195019e00a806680df005407b406d802a041a018c015006101ae00a91d280cb00548264061802a41ea02dc015270d015e00a93aa80ab0054a33404f802a071a026c015085d011e00a905a8087005435d401f802e00642d04011802a4d5c0bf400193ea00440004003a62600da000c0030012010c00080c51899000600f8001001203145f2401f804a007c0028aa880870094004800302a600045604039a0f214040878430802b1a44346812f0005004e003800916b500360098039001a00dc00a8065140500569898a16801b0e4c003897f001a35ac00a850f1fba13046be87910f7a08040ff8531142900e6009800d1a7641e428089d9000e25fc1a8810506aa30e401c8d3926264d5201cc6870e45004e4ef800d1432452c004800712fe4a041c9850f002604aa017c623005d00ce01c820680570d4401b86a720f2010472e93130afe122c2e582090a021a34019836106aa118402182b106ae00ac1cd85210ad21594275846b00aa088c117844d081204c405480290606020447f402b806e010c1ab9079008215fc989835508c2397424585010d1a06640038519005601348fd8409132a264402b8988808700cc83c857f006e4c4c1aa868d000e01c4316836b00861aec3dd80470a3213342098d7f2751011e2bf8521083a15944124043816a03048294041a45e00da019c00700660d5c2cb835506a2010405b803d0d1a41e491780430b9213c408340438d8614ec7fc404186a251742cb80a2806700dc0cc800d000e002c2e58351008200cc001801b005217e483c85190d161ac419d8501254a010c4288a13141a27847b1858f1d0e069c594403380820d440038009001a000c00d802920f2243428c8b690d6214044ff8a01132227643be858f0aca00ca020c037001600f448685f920f214041a8800703320104023804f00af006c014868b0d620cec9d389ef029e2832027c0370016001c01e85f9121a01041a89079008e14040cc801b0052284c34586b12215011e83c8501000e0664021c01b0052274434586b106764a92020ca011396279c1d5830320f214042e589ff072205dc740403d801a000a015d17d01c64204980802b01e5002e353800a8077001c09c8414806f0094021401d8a1e0072019d24113e61a6c6554027803a264a012c0070412015c00d8025061600244c9820902b641e4104868d0616002401390db132a00cc28e81c9132226340a78809131100ce0048351130a0b4c86d8995281a41e4280898b0726070413d81671d4e246a013c35120f21404185868b001226144cc86b10676009c4c5851d0e462642013c00906a2261416988231fba0e4c13d8991123615742b0915b25a2037c8294025861607ca008c0112626001c0ef8011004e22b401240278066) (ReplayFast.packedGroup 5 0x26341d583410b961a2c280851d02d639246e88c14801f00f40008007003600244c583931f961efc00790790f6250cc0b54015807a00040038037001617dc025801b000626fc00a89b50726003c83c816b0a02004c07282ef0039005601e9079000200f40038037001617dc4df805b136e0eac00489870d36006c001858f05a2172c3458e4908c2374479e82fd0b6e3edc3e287e70061000e000800900a1000601e80150002000c1a8803300b241e4280800904c628344f0839304f5005600b847900b200041a4801906a21ac40144001807a005c00083510d4e172c01584790046009400a8a630d620062015c033125d009600183510002297c358801708f20064011c03d002e1a9c2e5800306a2000402c8007029600540e74019807a0164345943b20f1005e01e8059001e000c1a889a70d62000453089d9002e00641c989fe803300f402c80030072276200bc03d001e249a009c3932159000601e8019035600ac02480f10d4e224c2e58001134e27fc4b080590046280a000c03d00060064015804901e2224c35385cb0026005c0d380070aaa2b2482990790a02000401e8019005601240124001a68e000200bc0070006276c0828aff2125004e01e80190006001c0158017112603c4024819900b21a2c83c85010026041457f92a513c1004e01e8019000e00ac2aa91b7002e224c02481ab0332016434590790a020e4c0098a0d19464a92012c059067600a200cc36d007a106401b4017806e00f40019079004e093200ac03d08f241e428083931b1a1eac08e4003807a000c7e0803700560232002c0410079000e01e800320f213342628010800700f4005800523d6000c919809a800b00f4919805b002a0064029803d002a0064001923300b60d4402791c5007a002c1a8805b00e639240148009028200dc2fc80150b96000c91980c1016e427c231808d000a0c0c2a8802f012e094400b836d040e0a4c0334005807a002c01b800500b601cc72492330006427c0468463016e03041a88029003600240a080150032172c01a8551005e025c128801706da081c149802500c6017a01ac09d00d2248449483910075005601b8015000a000c0468266802b00f483c80050006133c0158bcf04cd000e01e86a7006e154c39e8003006a42048aa83511fd5000e01e9079000a006c1a8802906761ac402d80731c921a2c2a9800902821cf498985cb000648cc280907506ae013426d8497203e062c0cc802b002a01540f3804700ae0bfc02e92a5141a1f9450b405d93fe1f9450140478aa6016c4c880471319015e02b876900b9015e3b48064809b00f483c873d1dc6414c23192332626))) (q (ReplayFast.packedGroup 3 0x1142808007002e006c00c801d08f2004c00180350916008401c8022801f003c00280150066009c0228501000e009401d80170036006400e8479002207443d440118aa2007c0308010804b002c2e58033008a1404015871f004a01f40144041800e00f601880028077122c18180028003001c00040318002006c23c8030800300040254039809200f201ac00110e500c6000816a805f00044db402b800226d2014c00119ed00960008ce8804700041af401d800226f200cc0011385005e00089ba802b00044df400f8002261a001c033007a41e4000803d000e00dc00580090bee006c00a8309132a012c001800f00b6) (q (ReplayFast.packedGroup 2 0x462080b1003218ac02184390246003450540199b3a1b2414c87ab12c2469c48b4017804e00cc0208027006600840114015804e011401685208027001c01840118066009c003803d004e00cc24584df00a6004401384df0a420112002c00f000a073402c400f800a00dc013800f005e00fc00a805b0056) (ReplayFast.packedGroup 1 0x240008007001e004402d9257003500060198005001e00dc01380150d5e005c0098045000e4f6c00585cb00661404001848b0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39359 : (runProg 6 (evenMask 217) (s39359,get4 s39359 0) p39359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h82 h94 h100 h114 h119 h123 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have good : Claims4 f s39359 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,Z7723,(R u1 Z4 1)⟩,⟨Z966,(R (R Z4884 u12 12) u76 76),Z966,Z966⟩,⟨Z1900,Z5422,Z1900,Z1900⟩,⟨(R (R Z2716 u100 100) u114 114),Z6748,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4204,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,Z5519,Z2064,Z2064⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4684 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1378 95),Z5199,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2242,Z5650,Z2242,Z2242⟩,⟨Z3443,Z7146,Z3443,Z3443⟩⟩,⟨⟨Z689,(R (R Z4796 u12 12) u76 76),Z689,Z689⟩,⟨(R u65 Z1700 65),(R Z5298 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2489 111),Z6013,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3672,Z7462,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3990 u12 12) u76 76),Z7823,(R u65 Z27 65)⟩,⟨(R u82 Z999 82),Z4921,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5454,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2800 126),Z6786,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4278,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1205,Z5071,Z1205,Z1205⟩,⟨(R u57 Z2100 57),(R Z5572 u114 114),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u28 Z3081 28),Z6926,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z485,(R (R Z4740 u12 12) u76 76),Z485,Z485⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5218,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5757,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3517,Z7221,Z3517,Z3517⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4816 u12 12) u76 76),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5324,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2556 u114 114),Z6245,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3737,Z7580,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4026 u12 12) u76 76) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1049,Z4942,Z1049,Z1049⟩,⟨Z1971,(R Z5475 u114 114),Z1971,Z1971⟩,⟨Z2885,Z6825,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z332 71),Z4456,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,Z5119,Z1228,Z1228⟩,⟨(R Z2162 u46 46),Z5606,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3319,Z6987,Z3319,Z3319⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R Z4759 u12 12) u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u62 Z1513 62),Z5240,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2346 u125 125),Z5794,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3568,Z7279,Z3568,Z3568⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R (R Z4834 u12 12) u76 76),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1816 u100 100),(R Z5346 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2660 u119 119) u123 123),Z6469,(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩,⟨Z3783,(R Z7622 u119 119),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4092,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1098 u18 18) u54 54),Z4972,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨(R u71 Z2016 71),(R Z5495 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2933 57),Z6865,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4582,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),(R Z5159 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z5626 u114 114),Z2198,Z2198⟩,⟨Z3376,Z7060,Z3376,Z3376⟩⟩,⟨⟨Z650,(R (R Z4777 u12 12) u76 76),Z650,Z650⟩,⟨Z1606,Z5273,Z1606,Z1606⟩,⟨(R u127 (R u111 Z2435 111) 127),(R Z5838 u114 114),(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,⟨Z3615,Z7337,Z3615,Z3615⟩⟩,⟨⟨(R (R u82 Z913 82) u114 114),(R (R Z4865 u12 12) u76 76),(R (R u82 Z913 82) u114 114),(R (R u82 Z913 82) u114 114)⟩,⟨(R u36 Z1833 36),Z5388,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2678 36),Z6713,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3830,(R Z7677 u119 119),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,Z7798,(R u1 Z14 1)⟩,⟨Z970,(R (R (R Z4889 u12 12) u76 76) u114 114),Z970,Z970⟩,⟨Z1909,Z5427,Z1909,Z1909⟩,⟨Z2735,Z6757,Z2735,Z2735⟩⟩,⟨⟨Z269,Z4220,Z269,Z269⟩,⟨(R u71 Z1161 71),Z5040,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2076,Z5542,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6896,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4704,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1395 28),Z5203,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2247 36),Z5717,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3458,Z7153,Z3458,Z3458⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4802 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1706,Z5305,Z1706,Z1706⟩,⟨Z2498,Z6041,Z2498,Z2498⟩,⟨Z3691,Z7468,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3998 u12 12) u76 76),Z7835,(R u65 Z31 65)⟩,⟨Z1006,Z4926,Z1006,Z1006⟩,⟨Z1951,Z5459,Z1951,Z1951⟩,⟨(R u126 Z2813 126),(R Z6792 u119 119),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4330,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1212,Z5080,Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z5577,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z6938,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4745 u12 12) u76 76) u114 114),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1464,Z5224,Z1464,Z1464⟩,⟨(R (R Z2294 u76 76) u100 100),Z5766,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3524,Z7240,Z3524,Z3524⟩⟩,⟨⟨Z799,(R (R (R Z4820 u12 12) u76 76) u114 114),Z799,Z799⟩,⟨(R u36 Z1771 36),Z5330,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2586 u18 18) u54 54),Z6325,(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩,⟨Z3758,Z7584,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4032 u12 12) u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1064,Z4948,Z1064,Z1064⟩,⟨Z1975,Z5479,Z1975,Z1975⟩,⟨(R (R Z2900 u54 54) u64 64),Z6833,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4524,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1232,Z5124,Z1232,Z1232⟩,⟨Z2169,(R Z5611 u114 114),Z2169,Z2169⟩,⟨Z3331,Z7016,Z3331,Z3331⟩⟩,⟨⟨Z609,(R (R Z4763 u12 12) u76 76),Z609,Z609⟩,⟨(R u62 Z1519 62),Z5244,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2384 126),(R Z5805 u114 114),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3582,Z7285,Z3582,Z3582⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4851 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1821 36),Z5350,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R Z2665 u119 119) u123 123),Z6606,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩,⟨Z3801,(R Z7632 u119 119),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4112,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1106,Z4977,Z1106,Z1106⟩,⟨(R u36 Z2031 36),Z5501,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z2939 57),Z6872,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4616,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1282,(R Z5178 u114 114),Z1282,Z1282⟩,⟨(R Z2212 u47 47),(R Z5632 u114 114),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3385,Z7064,Z3385,Z3385⟩⟩,⟨⟨Z654,(R (R Z4782 u12 12) u76 76),Z654,Z654⟩,⟨(R (R Z1630 u31 31) u64 64),Z5281,(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u127 (R u111 Z2444 111) 127),Z5845,(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,⟨Z3644,Z7381,Z3644,Z3644⟩⟩,⟨⟨Z926,(R (R (R Z4870 u12 12) u76 76) u114 114),Z926,Z926⟩,⟨(R u36 Z1837 36),Z5395,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u36 Z2682 36),Z6718,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3837,Z7706,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3974 u12 12) u76 76),Z7804,(R u65 Z19 65)⟩,⟨(R u28 Z978 28),(R (R Z4894 u12 12) u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1921,Z5434,Z1921,Z1921⟩,⟨Z2752,Z6762,Z2752,Z2752⟩⟩,⟨⟨Z289,Z4248,Z289,Z289⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5052,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2080,Z5547,Z2080,Z2080⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6901,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4722,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1401 28),Z5208,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2254,Z5736,Z2254,Z2254⟩,⟨Z3472,(R Z7162 u119 119),Z3472,Z3472⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4806 u12 12) u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1724 36),Z5314,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2512 57),Z6079,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3712,Z7474,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4010 u12 12) u76 76),(R Z7851 u119 119),Z35⟩,⟨Z1015,(R Z4931 u114 114),Z1015,Z1015⟩,⟨Z1960,Z5465,Z1960,Z1960⟩,⟨Z2831,Z6811,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z318 71),Z4372,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1219,(R Z5096 u114 114),Z1219,Z1219⟩,⟨(R u121 Z2126 121),Z5582,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6942,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4749 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u95 Z1484 95),Z5230,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z5776 u114 114),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3534,Z7265,Z3534,Z3534⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R Z4824 u12 12) u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1791,Z5335,Z1791,Z1791⟩,⟨Z2632,Z6335,Z2632,Z2632⟩,⟨Z3762,Z7607,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4040 u12 12) u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1073,Z4956,Z1073,Z1073⟩,⟨(R u7 Z1984 7),Z5485,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2917,Z6856,Z2917,Z2917⟩⟩,⟨⟨(R u7 Z340 7),Z4548,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z5142 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2177,Z5615,Z2177,Z2177⟩,⟨Z3351,Z7025,Z3351,Z3351⟩⟩,⟨⟨Z621,(R (R Z4768 u12 12) u76 76),Z621,Z621⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5260,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨(R u126 Z2391 126),(R Z5817 u114 114),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3589,Z7294,Z3589,Z3589⟩⟩,⟨⟨(R u82 Z892 82),(R (R Z4856 u12 12) u76 76),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u36 Z1825 36),Z5374,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2669 36),Z6635,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3821,Z7662,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z194,(R Z4168 u114 114),Z194,Z194⟩,⟨(R u82 Z1115 82),(R Z4985 u114 114),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u36 Z2041 36),Z5510,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2943 57),Z6879,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z387,Z4640,Z387,Z387⟩,⟨(R Z1313 u18 18),Z5185,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u111 Z2220 111),Z5636,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3413,Z7076,Z3413,Z3413⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4788 u12 12) u76 76),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u1 Z1663 1),(R Z5286 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z5855 u114 114),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3653,(R Z7387 u119 119),Z3653,Z3653⟩⟩,⟨⟨Z943,(R (R Z4874 u12 12) u76 76),Z943,Z943⟩,⟨Z1871,(R Z5405 u114 114),Z1871,Z1871⟩,⟨(R u36 Z2686 36),Z6726,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3858,Z7712,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3982 u12 12) u76 76),(R Z7811 u119 119),(R u65 Z23 65)⟩,⟨(R u28 Z988 28),(R (R Z4899 u12 12) u76 76),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1925,Z5438,Z1925,Z1925⟩,⟨(R (R Z2767 u119 119) u125 125),Z6767,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨Z295,Z4259,Z295,Z295⟩,⟨Z1197,Z5060,Z1197,Z1197⟩,⟨(R u57 Z2086 57),Z5562,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z6919,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R (R Z4735 u12 12) u76 76),Z473,Z473⟩,⟨(R u28 Z1409 28),Z5213,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2271,Z5750,Z2271,Z2271⟩,⟨Z3501,Z7182,Z3501,Z3501⟩⟩,⟨⟨Z758,(R (R Z4810 u12 12) u76 76),Z758,Z758⟩,⟨Z1756,Z5319,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6207,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,Z7479,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4018 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,Z4935,Z1032,Z1032⟩,⟨Z1965,Z5469,Z1965,Z1965⟩,⟨(R Z2850 u63 63),Z6816,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z325 71),Z4416,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,Z5108,Z1224,Z1224⟩,⟨Z2145,Z5600,Z2145,Z2145⟩,⟨(R u126 Z3207 126),Z6974,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z535,(R (R Z4754 u12 12) u76 76),Z535,Z535⟩,⟨(R u62 Z1504 62),Z5236,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2330,Z5783,Z2330,Z2330⟩,⟨Z3550,Z7270,Z3550,Z3550⟩⟩,⟨⟨Z811,(R (R Z4830 u12 12) u76 76),Z811,Z811⟩,⟨Z1808,Z5342,Z1808,Z1808⟩,⟨Z2642,Z6425,Z2642,Z2642⟩,⟨Z3776,Z7614,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1078,Z4964,Z1078,Z1078⟩,⟨(R u7 Z1996 7),Z5490,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2926 u119 119) u128 128),Z6861,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4568 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),(R Z5151 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2186,Z5620,Z2186,Z2186⟩,⟨Z3357,Z7037,Z3357,Z3357⟩⟩,⟨⟨Z635,(R (R Z4773 u12 12) u76 76),Z635,Z635⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5268,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R u111 Z2428 111),(R Z5826 u114 114),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3595,Z7302,Z3595,Z3595⟩⟩,⟨⟨(R u82 Z904 82),(R (R Z4861 u12 12) u76 76),(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R u36 Z1829 36),Z5380,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2674 36),Z6675,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3826,(R Z7672 u119 119),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4184,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z4989,Z1129,Z1129⟩,⟨(R u36 Z2047 36),(R Z5515 u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2951 121),Z6885,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4664,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1343 28),Z5194,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u111 Z2228 111),(R Z5641 u114 114),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3425,Z7102,Z3425,Z3425⟩⟩,⟨⟨Z680,(R (R Z4792 u12 12) u76 76),Z680,Z680⟩,⟨(R u65 Z1692 65),(R Z5292 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2481 111),Z5864,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3665,Z7417,Z3665,Z3665⟩⟩,⟨⟨Z952,(R (R Z4879 u12 12) u76 76),Z952,Z952⟩,⟨Z1895,Z5413,Z1895,Z1895⟩,⟨Z2710,Z6740,Z2710,Z2710⟩,⟨Z3862,Z7718,Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,Z7725,(R u1 Z5 1)⟩,⟨Z967,(R (R Z4885 u12 12) u76 76),Z967,Z967⟩,⟨Z1902,Z5423,Z1902,Z1902⟩,⟨(R Z2717 u100 100),Z6752,(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨Z247,Z4212,Z247,Z247⟩,⟨(R u7 Z1145 7),Z5027,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,Z5534,Z2070,Z2070⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6893,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4686 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1379 95),Z5200,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2243,Z5708,Z2243,Z2243⟩,⟨Z3446,Z7147,Z3446,Z3446⟩⟩,⟨⟨Z691,(R (R Z4797 u12 12) u76 76),Z691,Z691⟩,⟨(R u65 Z1701 65),(R Z5300 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2491,Z6029,Z2491,Z2491⟩,⟨Z3674,Z7463,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3992 u12 12) u76 76),Z7825,(R u65 Z28 65)⟩,⟨(R u82 Z1000 82),Z4922,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5456,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6787,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4288,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1207,Z5074,Z1207,Z1207⟩,⟨(R u121 Z2112 121),(R Z5573 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z3092 u64 64),Z6927,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z486,(R (R Z4741 u12 12) u76 76),Z486,Z486⟩,⟨(R u28 (R Z1419 u12 12) 28),Z5219,(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R Z2291 u76 76),Z5759,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3519,Z7222,Z3519,Z3519⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4817 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1763 u114 114),Z5325,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2581 u54 54),Z6269,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3738,Z7581,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4028 u12 12) u76 76) u114 114),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1053,Z4945,Z1053,Z1053⟩,⟨Z1972,Z5476,Z1972,Z1972⟩,⟨Z2888,Z6827,Z2888,Z2888⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4462,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1229,Z5120,Z1229,Z1229⟩,⟨Z2163,Z5608,Z2163,Z2163⟩,⟨Z3321,Z7010,Z3321,Z3321⟩⟩,⟨⟨Z599,(R (R Z4760 u12 12) u76 76),Z599,Z599⟩,⟨(R u62 Z1515 62),(R Z5241 u114 114),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2377 126),Z5797,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3569,Z7281,Z3569,Z3569⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z4835 u12 12) u76 76),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1817,Z5347,Z1817,Z1817⟩,⟨(R (R Z2661 u119 119) u123 123),Z6470,(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩,⟨Z3784,Z7623,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4096,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z1101 u18 18) u54 54),(R Z4973 u114 114),(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5496 u114 114),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2935 57),Z6867,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4584,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),Z5163,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z5628,Z2204,Z2204⟩,⟨Z3378,Z7061,Z3378,Z3378⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z4778 u12 12) u76 76) u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u28 Z1618 28),Z5275,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u111 Z2438 111),(R Z5839 u114 114),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3619,Z7347,Z3619,Z3619⟩⟩,⟨⟨(R (R u82 Z914 82) u114 114),(R (R Z4866 u12 12) u76 76),(R (R u82 Z914 82) u114 114),(R (R u82 Z914 82) u114 114)⟩,⟨(R u36 Z1834 36),Z5390,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2679,Z6714,Z2679,Z2679⟩,⟨Z3831,Z7680,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,Z7799,(R u1 Z15 1)⟩,⟨(R u28 Z975 28),(R (R (R Z4890 u12 12) u76 76) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1914,Z5428,Z1914,Z1914⟩,⟨(R Z2740 u54 54),Z6758,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨Z285,Z4236,Z285,Z285⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5044 u114 114),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R Z2077 u100 100),Z5543,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6897,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,Z4712,Z436,Z436⟩,⟨(R u28 Z1396 28),Z5204,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2248,Z5725,Z2248,Z2248⟩,⟨Z3469,Z7158,Z3469,Z3469⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4803 u12 12) u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1712,Z5307,Z1712,Z1712⟩,⟨(R Z2506 u128 128),Z6043,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3707,Z7469,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4000 u12 12) u76 76),Z7844,(R u65 Z32 65)⟩,⟨(R u82 Z1008 82),Z4927,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1952,Z5460,Z1952,Z1952⟩,⟨(R u126 Z2818 126),Z6806,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4334,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1213,Z5092,Z1213,Z1213⟩,⟨(R u121 Z2121 121),Z5578,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6939,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4746 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1469 u31 31),Z5225,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2295,(R Z5768 u114 114),Z2295,Z2295⟩,⟨Z3527,Z7241,Z3527,Z3527⟩⟩,⟨⟨Z800,(R (R Z4821 u12 12) u76 76),Z800,Z800⟩,⟨(R u36 Z1773 36),Z5332,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2613,Z6326,Z2613,Z2613⟩,⟨Z3759,Z7586,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4034 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1067,Z4949,Z1067,Z1067⟩,⟨Z1976,Z5481,Z1976,Z1976⟩,⟨(R (R Z2902 u54 54) u64 64),Z6834,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4528,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1233,Z5125,Z1233,Z1233⟩,⟨Z2171,Z5612,Z2171,Z2171⟩,⟨Z3335,Z7017,Z3335,Z3335⟩⟩,⟨⟨Z611,(R (R Z4764 u12 12) u76 76),Z611,Z611⟩,⟨(R u62 Z1520 62),Z5245,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2386 126),Z5807,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3583,(R Z7286 u119 119),Z3583,Z3583⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4852 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1822 36),Z5365,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2666,Z6611,Z2666,Z2666⟩,⟨Z3803,Z7636,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4116,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u82 Z1108 82),Z4980,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2032,Z5503,Z2032,Z2032⟩,⟨(R u57 Z2940 57),(R Z6873 u119 119),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4624,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,(R Z5180 u114 114),Z1288,Z1288⟩,⟨(R u111 Z2216 111),Z5633,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨Z3386,Z7069,Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z4784 u12 12) u76 76),Z657,Z657⟩,⟨(R u95 Z1640 95),Z5282,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u111 (R Z2449 u79 79) 111),Z5848,(R u111 (R Z2449 u79 79) 111),(R u111 (R Z2449 u79 79) 111)⟩,⟨Z3645,Z7383,Z3645,Z3645⟩⟩,⟨⟨Z938,(R (R Z4871 u12 12) u76 76),Z938,Z938⟩,⟨(R u36 Z1838 36),Z5399,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2683 36),Z6723,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3839,Z7707,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3976 u12 12) u76 76),Z7806,(R u65 Z20 65)⟩,⟨(R u28 Z979 28),(R (R Z4895 u12 12) u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1922,Z5435,Z1922,Z1922⟩,⟨Z2755,(R Z6763 u119 119),Z2755,Z2755⟩⟩,⟨⟨Z291,Z4254,Z291,Z291⟩,⟨Z1182,Z5054,Z1182,Z1182⟩,⟨(R Z2081 u100 100),Z5549,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3020 57),Z6909,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4724,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u28 Z1403 28),Z5209,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u36 Z2256 36),(R Z5741 u114 114),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3473,Z7165,Z3473,Z3473⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1726 36),Z5316,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2518 57),Z6095,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3713,Z7475,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4012 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1021 u92 92),Z4932,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1961,Z5466,Z1961,Z1961⟩,⟨(R Z2847 u63 63),Z6812,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u71 Z319 71),Z4392,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1220,Z5099,Z1220,Z1220⟩,⟨(R u121 Z2128 121),Z5584,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 Z3183 62),Z6963,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4751 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u95 Z1485 95),Z5231,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z5777 u114 114),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3545,Z7266,Z3545,Z3545⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4827 u12 12) u76 76),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1802,Z5336,Z1802,Z1802⟩,⟨Z2634,Z6341,Z2634,Z2634⟩,⟨Z3763,Z7608,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4042 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1074,(R Z4960 u114 114),Z1074,Z1074⟩,⟨(R u7 Z1987 7),Z5486,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,Z6857,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z341 7),Z4556,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),Z5145,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2180,Z5617,Z2180,Z2180⟩,⟨Z3352,(R Z7026 u119 119),Z3352,Z3352⟩⟩,⟨⟨Z624,(R (R Z4769 u12 12) u76 76),Z624,Z624⟩,⟨(R u95 Z1584 95),(R Z5262 u114 114),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨(R u126 Z2393 126),Z5818,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3591,Z7299,Z3591,Z3591⟩⟩,⟨⟨(R u82 Z895 82),(R (R Z4857 u12 12) u76 76),(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R u36 Z1826 36),Z5375,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2670,Z6639,Z2670,Z2670⟩,⟨Z3823,Z7663,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4172,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,Z4986,Z1118,Z1118⟩,⟨(R u36 Z2042 36),Z5511,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2945 57),(R Z6880 u119 119),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4644,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u82 Z1322 82),Z5188,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u111 Z2222 111),(R Z5638 u114 114),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3415,Z7077,Z3415,Z3415⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z4789 u12 12) u76 76),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u1 Z1666 1),Z5288,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5857 u114 114),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3656,Z7388,Z3656,Z3656⟩⟩,⟨⟨Z945,(R (R Z4876 u12 12) u76 76),Z945,Z945⟩,⟨Z1879,Z5408,Z1879,Z1879⟩,⟨Z2697,Z6731,Z2697,Z2697⟩,⟨Z3859,Z7713,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3984 u12 12) u76 76),Z7813,(R u65 Z24 65)⟩,⟨Z989,(R (R Z4901 u12 12) u76 76),Z989,Z989⟩,⟨Z1928,Z5439,Z1928,Z1928⟩,⟨(R (R Z2769 u119 119) u125 125),Z6773,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨Z296,Z4262,Z296,Z296⟩,⟨Z1200,Z5062,Z1200,Z1200⟩,⟨(R u57 Z2089 57),Z5563,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),Z6920,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z476,(R (R Z4736 u12 12) u76 76),Z476,Z476⟩,⟨(R u28 Z1412 28),Z5214,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2274,Z5754,Z2274,Z2274⟩,⟨Z3503,Z7195,Z3503,Z3503⟩⟩,⟨⟨Z762,(R (R Z4811 u12 12) u76 76),Z762,Z762⟩,⟨(R (R Z1759 u100 100) u114 114),Z5320,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2548 121),Z6209,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3722,Z7484,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4020 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,Z4937,Z1038,Z1038⟩,⟨Z1966,Z5470,Z1966,Z1966⟩,⟨(R Z2851 u63 63),(R Z6817 u119 119),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),Z4428,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1225,Z5113,Z1225,Z1225⟩,⟨(R Z2157 u46 46),Z5601,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6976,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4755 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u62 Z1507 62),Z5237,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u111 Z2332 111),Z5784,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3563,Z7272,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4831 u12 12) u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u100 100),Z5343,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2643,Z6426,Z2643,Z2643⟩,⟨Z3778,Z7618,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,Z4966,Z1079,Z1079⟩,⟨(R u71 Z2007 71),Z5491,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z6862 u119 119),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4570,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z5153,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,Z5621,Z2187,Z2187⟩,⟨Z3372,Z7047,Z3372,Z3372⟩⟩,⟨⟨(R Z646 u79 79),(R (R Z4774 u12 12) u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u127 (R u95 Z1594 95) 127),Z5269,(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R u111 Z2429 111),Z5830,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3596,Z7303,Z3596,Z3596⟩⟩,⟨⟨(R u82 Z907 82),(R (R (R Z4862 u12 12) u76 76) u114 114),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u36 Z1830 36),Z5382,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2675,Z6683,Z2675,Z2675⟩,⟨Z3827,Z7673,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4190,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5005,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,Z5516,Z2054,Z2054⟩,⟨(R u121 Z2953 121),Z6886,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4668,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1344 28),Z5195,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2230,Z5645,Z2230,Z2230⟩,⟨Z3427,Z7112,Z3427,Z3427⟩⟩,⟨⟨Z682,(R (R (R Z4793 u12 12) u76 76) u114 114),Z682,Z682⟩,⟨(R u65 Z1694 65),Z5293,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2482 111),Z5866,(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3668,Z7428,Z3668,Z3668⟩⟩,⟨⟨Z958,(R (R Z4880 u12 12) u76 76),Z958,Z958⟩,⟨Z1897,Z5418,Z1897,Z1897⟩,⟨(R (R Z2713 u100 100) u114 114),Z6741,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3863,Z7719,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,Z7728,(R u1 Z6 1)⟩,⟨Z968,(R (R Z4886 u12 12) u76 76),Z968,Z968⟩,⟨Z1903,Z5424,Z1903,Z1903⟩,⟨(R (R Z2718 u100 100) u114 114),Z6753,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩⟩,⟨⟨Z267,Z4216,Z267,Z267⟩,⟨(R u7 Z1148 7),Z5033,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2071,Z5538,Z2071,Z2071⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6894,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4688 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u95 Z1384 95),Z5201,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u36 Z2244 36),Z5713,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3452,Z7148,Z3452,Z3452⟩⟩,⟨⟨Z693,(R (R Z4799 u12 12) u76 76),Z693,Z693⟩,⟨(R u65 Z1703 65),(R Z5301 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,Z6030,Z2493,Z2493⟩,⟨Z3675,Z7464,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3994 u12 12) u76 76),(R Z7826 u119 119),(R u65 Z29 65)⟩,⟨Z1002,Z4923,Z1002,Z1002⟩,⟨(R (R Z1949 u46 46) u54 54),Z5457,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6788,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4290 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1209,Z5075,Z1209,Z1209⟩,⟨(R u121 Z2115 121),(R Z5574 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u123 123) u128 128),Z6928,(R (R Z3118 u123 123) u128 128),(R (R Z3118 u123 123) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4742 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5220,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5762 u114 114),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3521,(R Z7226 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R Z784 u12 12),(R (R Z4818 u12 12) u76 76),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5327,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2582 u18 18) u54 54),Z6270,(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩,⟨Z3739,Z7582,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4030 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1056,(R Z4946 u114 114),Z1056,Z1056⟩,⟨Z1973,Z5477,Z1973,Z1973⟩,⟨Z2897,Z6831,Z2897,Z2897⟩⟩,⟨⟨Z334,Z4516,Z334,Z334⟩,⟨Z1230,(R Z5121 u114 114),Z1230,Z1230⟩,⟨Z2164,Z5609,Z2164,Z2164⟩,⟨Z3325,Z7011,Z3325,Z3325⟩⟩,⟨⟨Z602,(R (R Z4761 u12 12) u76 76),Z602,Z602⟩,⟨(R u62 Z1516 62),Z5242,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2380 126),Z5800,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3570,(R Z7282 u119 119),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4836 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1819 36),Z5348,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2663 u123 123),Z6471,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3786,Z7625,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4100 u114 114),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1102 u18 18) u54 54),Z4975,(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5497 u114 114),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2936 57),Z6869,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4596,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z5170,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,Z5629,Z2209,Z2209⟩,⟨Z3382,Z7062,Z3382,Z3382⟩⟩,⟨⟨Z652,(R (R Z4780 u12 12) u76 76),Z652,Z652⟩,⟨Z1620,Z5277,Z1620,Z1620⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z5840 u114 114),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,⟨Z3620,Z7371,Z3620,Z3620⟩⟩,⟨⟨(R (R u82 Z915 82) u114 114),(R (R Z4868 u12 12) u76 76),(R (R u82 Z915 82) u114 114),(R (R u82 Z915 82) u114 114)⟩,⟨(R u36 Z1835 36),(R Z5391 u114 114),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2680 36),Z6715,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3833,Z7683,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,Z7801,(R u1 Z17 1)⟩,⟨Z976,(R (R (R Z4891 u12 12) u76 76) u114 114),Z976,Z976⟩,⟨Z1919,Z5432,Z1919,Z1919⟩,⟨(R Z2741 u54 54),Z6759,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨Z287,Z4240,Z287,Z287⟩,⟨(R u71 Z1167 71),(R Z5045 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u100 100),Z5544,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6899,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z440,Z4714,Z440,Z440⟩,⟨(R u28 Z1398 28),Z5205,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2250 36),Z5730,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3470,Z7159,Z3470,Z3470⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4804 u12 12) u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1717,Z5308,Z1717,Z1717⟩,⟨Z2507,Z6077,Z2507,Z2507⟩,⟨Z3708,Z7470,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4006 u12 12) u76 76),(R Z7845 u119 119),(R u65 Z33 65)⟩,⟨(R u82 Z1009 82),Z4928,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1953,Z5462,Z1953,Z1953⟩,⟨(R Z2821 u114 114),Z6807,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4346 u114 114),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1215,Z5094,Z1215,Z1215⟩,⟨(R u121 Z2123 121),Z5579,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6940,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4747 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1470 u31 31),Z5228,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2313,Z5769,Z2313,Z2313⟩,⟨Z3528,Z7242,Z3528,Z3528⟩⟩,⟨⟨Z804,(R (R Z4822 u12 12) u76 76),Z804,Z804⟩,⟨Z1777,Z5333,Z1777,Z1777⟩,⟨Z2620,Z6327,Z2620,Z2620⟩,⟨Z3760,Z7605,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4036 u12 12) u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1070,Z4952,Z1070,Z1070⟩,⟨Z1977,(R Z5482 u114 114),Z1977,Z1977⟩,⟨(R (R Z2904 u54 54) u64 64),Z6835,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4532 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1234,Z5138,Z1234,Z1234⟩,⟨Z2173,Z5613,Z2173,Z2173⟩,⟨Z3337,Z7022,Z3337,Z3337⟩⟩,⟨⟨Z615,(R (R Z4765 u12 12) u76 76),Z615,Z615⟩,⟨(R u95 Z1580 95),Z5258,(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u126 Z2388 126),Z5812,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3585,Z7288,Z3585,Z3585⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4853 u12 12) u76 76) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1823 36),Z5369,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2667,Z6614,Z2667,Z2667⟩,⟨Z3805,Z7637,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4132,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u82 Z1109 82),Z4981,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u36 Z2036 36),Z5504,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2941 57),Z6874,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4628 u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1291 28),(R Z5181 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2217,Z5634,Z2217,Z2217⟩,⟨Z3388,Z7074,Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R Z4785 u12 12) u76 76),Z663,Z663⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5283,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2454,Z5850,Z2454,Z2454⟩,⟨Z3649,Z7384,Z3649,Z3649⟩⟩,⟨⟨Z940,(R (R Z4872 u12 12) u76 76),Z940,Z940⟩,⟨(R u36 Z1839 36),Z5401,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2684,Z6724,Z2684,Z2684⟩,⟨Z3840,Z7708,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3978 u12 12) u76 76),Z7808,(R u65 Z21 65)⟩,⟨Z980,(R (R Z4896 u12 12) u76 76),Z980,Z980⟩,⟨Z1923,Z5436,Z1923,Z1923⟩,⟨Z2764,Z6764,Z2764,Z2764⟩⟩,⟨⟨Z293,Z4257,Z293,Z293⟩,⟨Z1193,Z5057,Z1193,Z1193⟩,⟨(R Z2082 u100 100),Z5552,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3021 57),Z6911,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4733 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u28 Z1405 28),Z5211,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u36 Z2259 36),Z5745,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3498,Z7168,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4808 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z5317,Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6111,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3715,Z7477,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4014 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z4933,Z1023,Z1023⟩,⟨Z1962,(R Z5467 u114 114),Z1962,Z1962⟩,⟨Z2848,Z6813,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z321 71),Z4408,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z5102,Z1222,Z1222⟩,⟨Z2131,Z5598,Z2131,Z2131⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z6965,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4752 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u95 Z1487 95),Z5232,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R Z2320 u46 46),Z5779,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3546,Z7267,Z3546,Z3546⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4828 u12 12) u76 76),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1803,Z5337,Z1803,Z1803⟩,⟨Z2635,Z6343,Z2635,Z2635⟩,⟨Z3764,Z7612,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4044 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,Z4961,Z1075,Z1075⟩,⟨(R u7 Z1990 7),(R Z5488 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2923,Z6858,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z342 7),Z4560,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),Z5146,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z5618,Z2183,Z2183⟩,⟨Z3353,Z7029,Z3353,Z3353⟩⟩,⟨⟨Z631,(R (R Z4770 u12 12) u76 76),Z631,Z631⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5263,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨(R u126 Z2394 126),Z5819,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3593,Z7300,Z3593,Z3593⟩⟩,⟨⟨(R u82 Z901 82),(R (R Z4859 u12 12) u76 76),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u36 Z1827 36),(R Z5376 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2671,Z6654,Z2671,Z2671⟩,⟨Z3824,Z7667,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4176,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1121 82),Z4987,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2044,Z5513,Z2044,Z2044⟩,⟨(R u57 Z2946 57),(R Z6883 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4652 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5190,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2224,(R Z5639 u114 114),Z2224,Z2224⟩,⟨Z3422,Z7078,Z3422,Z3422⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4790 u12 12) u76 76),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u1 Z1672 1),Z5289,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5858 u114 114),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3658,Z7393,Z3658,Z3658⟩⟩,⟨⟨Z947,(R (R (R Z4877 u12 12) u76 76) u114 114),Z947,Z947⟩,⟨Z1893,Z5410,Z1893,Z1893⟩,⟨Z2699,Z6732,Z2699,Z2699⟩,⟨Z3860,Z7716,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3986 u12 12) u76 76),Z7818,(R u65 Z25 65)⟩,⟨(R u28 Z990 28),Z4904,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1931,Z5440,Z1931,Z1931⟩,⟨(R Z2770 u125 125),Z6774,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z297,Z4264,Z297,Z297⟩,⟨Z1203,Z5065,Z1203,Z1203⟩,⟨(R u57 Z2091 57),Z5564,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3034 57),Z6924,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z483,(R (R Z4737 u12 12) u76 76),Z483,Z483⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5215,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2280,(R Z5755 u114 114),Z2280,Z2280⟩,⟨Z3505,Z7196,Z3505,Z3505⟩⟩,⟨⟨Z774,(R (R Z4813 u12 12) u76 76),Z774,Z774⟩,⟨(R Z1760 u100 100),(R Z5321 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2550 121),Z6210,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3733,Z7572,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4022 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z4938,Z1044,Z1044⟩,⟨Z1968,Z5471,Z1968,Z1968⟩,⟨Z2878,Z6823,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z328 71),Z4440,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1226,Z5116,Z1226,Z1226⟩,⟨(R Z2159 u46 46),(R Z5602 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3317,Z6977,Z3317,Z3317⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4757 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u62 Z1509 62),Z5238,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u111 Z2334 111),Z5786,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3564,Z7273,Z3564,Z3564⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R (R Z4832 u12 12) u76 76) u114 114),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1814 u100 100),Z5344,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2649,Z6427,Z2649,Z2649⟩,⟨Z3780,Z7619,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1084,Z4968,Z1084,Z1084⟩,⟨(R u71 Z2010 71),Z5492,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2929 u119 119) u128 128),Z6863,(R (R Z2929 u119 119) u128 128),(R (R Z2929 u119 119) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4576,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),Z5155,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2188,Z5623,Z2188,Z2188⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩,⟨⟨(R Z647 u79 79),(R (R Z4775 u12 12) u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5271 u114 114),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z5833,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,⟨Z3613,Z7326,Z3613,Z3613⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z4863 u12 12) u76 76),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u36 Z1831 36),Z5383,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2676 36),Z6694,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3828,Z7674,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4194,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5009,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,Z5517,Z2058,Z2058⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4674 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1349 28),Z5197,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u111 Z2233 111),Z5647,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3428,Z7122,Z3428,Z3428⟩⟩,⟨⟨Z683,(R (R Z4794 u12 12) u76 76),Z683,Z683⟩,⟨(R u65 Z1695 65),Z5294,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u111 Z2485 111),Z5869,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3670,Z7438,Z3670,Z3670⟩⟩,⟨⟨Z961,(R (R Z4881 u12 12) u76 76),Z961,Z961⟩,⟨Z1898,Z5420,Z1898,Z1898⟩,⟨(R Z2714 u114 114),Z6742,(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3866,Z7721,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R Z7729 u119 119),(R u1 Z13 1)⟩,⟨Z969,(R (R Z4887 u12 12) u76 76),Z969,Z969⟩,⟨Z1905,(R Z5425 u114 114),Z1905,Z1905⟩,⟨Z2719,Z6756,Z2719,Z2719⟩⟩,⟨⟨Z268,Z4218,Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5036 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2072,Z5540,Z2072,Z2072⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6895,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4700,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5202 u114 114),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨Z2245,Z5715,Z2245,Z2245⟩,⟨Z3456,Z7152,Z3456,Z3456⟩⟩,⟨⟨Z696,(R (R Z4800 u12 12) u76 76),Z696,Z696⟩,⟨(R u65 Z1704 65),Z5303,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2495,Z6031,Z2495,Z2495⟩,⟨Z3677,(R Z7467 u119 119),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3996 u12 12) u76 76),Z7828,(R u65 Z30 65)⟩,⟨Z1003,Z4924,Z1003,Z1003⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5458 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6789,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4304,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,Z5078,Z1210,Z1210⟩,⟨(R u121 Z2117 121),(R Z5575 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3119 u92 92) u123 123) u128 128),Z6933,(R (R (R Z3119 u92 92) u123 123) u128 128),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4744 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1447,Z5222,Z1447,Z1447⟩,⟨(R (R Z2293 u76 76) u100 100),Z5764,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3522,Z7232,Z3522,Z3522⟩⟩,⟨⟨Z798,(R (R Z4819 u12 12) u76 76),Z798,Z798⟩,⟨Z1765,Z5329,Z1765,Z1765⟩,⟨(R (R Z2585 u18 18) u54 54),Z6271,(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩,⟨Z3756,Z7583,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4031 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1058,Z4947,Z1058,Z1058⟩,⟨Z1974,Z5478,Z1974,Z1974⟩,⟨(R (R Z2899 u54 54) u64 64),Z6832,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4520,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1231,Z5123,Z1231,Z1231⟩,⟨Z2166,Z5610,Z2166,Z2166⟩,⟨Z3326,Z7012,Z3326,Z3326⟩⟩,⟨⟨Z605,(R (R (R Z4762 u12 12) u76 76) u114 114),Z605,Z605⟩,⟨(R u62 Z1518 62),Z5243,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2382 126),(R Z5802 u114 114),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3581,Z7283,Z3581,Z3581⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4849 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1820 36),Z5349,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2664 u119 119) u123 123),Z6510,(R (R Z2664 u119 119) u123 123),(R (R Z2664 u119 119) u123 123)⟩,⟨Z3789,Z7628,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4108,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u82 Z1103 82),Z4976,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2030,Z5500,Z2030,Z2030⟩,⟨(R u57 Z2938 57),Z6870,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4612,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z5175,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u47 47),Z5630,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3384,Z7063,Z3384,Z3384⟩⟩,⟨⟨Z653,(R (R Z4781 u12 12) u76 76),Z653,Z653⟩,⟨(R u28 Z1623 28),(R Z5279 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u127 (R u111 Z2441 111) 127),(R Z5841 u114 114),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,⟨Z3642,Z7377,Z3642,Z3642⟩⟩,⟨⟨(R (R u82 Z916 82) u114 114),(R (R Z4869 u12 12) u76 76),(R (R u82 Z916 82) u114 114),(R (R u82 Z916 82) u114 114)⟩,⟨(R u36 Z1836 36),Z5393,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2681,Z6716,Z2681,Z2681⟩,⟨Z3835,Z7705,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,Z7803,(R u1 Z18 1)⟩,⟨Z977,(R (R (R Z4892 u12 12) u76 76) u114 114),Z977,Z977⟩,⟨Z1920,Z5433,Z1920,Z1920⟩,⟨(R Z2744 u54 54),Z6760,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨Z288,Z4246,Z288,Z288⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5049,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R Z2079 u100 100),(R Z5545 u114 114),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6900 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨(R u28 Z1399 28),Z5206,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u36 Z2253 36),(R Z5732 u114 114),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3471,Z7161,Z3471,Z3471⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4805 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1723 36),Z5313,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2509 57),Z6078,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3710,(R Z7473 u119 119),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4008 u12 12) u76 76),(R Z7848 u119 119),(R u65 Z34 65)⟩,⟨(R u82 Z1012 82),Z4930,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1956,Z5464,Z1956,Z1956⟩,⟨Z2826,Z6810,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z317 7),Z4360,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,Z5095,Z1217,Z1217⟩,⟨(R u121 Z2125 121),Z5581,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6941,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4748 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1472,(R Z5229 u114 114),Z1472,Z1472⟩,⟨(R (R Z2316 u46 46) u47 47),Z5772,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3531,Z7243,Z3531,Z3531⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4823 u12 12) u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1782,(R Z5334 u114 114),Z1782,Z1782⟩,⟨Z2623,Z6331,Z2623,Z2623⟩,⟨Z3761,Z7606,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4038 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,Z4953,Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z5484,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2916,Z6837,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z339 7),Z4544,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,Z5141,Z1235,Z1235⟩,⟨Z2175,Z5614,Z2175,Z2175⟩,⟨Z3341,Z7023,Z3341,Z3341⟩⟩,⟨⟨Z620,(R (R Z4766 u12 12) u76 76),Z620,Z620⟩,⟨(R u95 Z1581 95),Z5259,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨(R u126 Z2390 126),Z5814,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3586,(R Z7292 u119 119),Z3586,Z3586⟩⟩,⟨⟨(R u82 Z891 82),(R (R Z4855 u12 12) u76 76),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u36 Z1824 36),Z5371,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2668,Z6623,Z2668,Z2668⟩,⟨Z3806,Z7661,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4156,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u82 Z1114 82),Z4983,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2038,Z5506,Z2038,Z2038⟩,⟨(R u57 Z2942 57),Z6876,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z386,Z4636,Z386,Z386⟩,⟨(R u28 Z1300 28),Z5184,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2219,Z5635,Z2219,Z2219⟩,⟨Z3390,Z7075,Z3390,Z3390⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4786 u12 12) u76 76),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1659,Z5285,Z1659,Z1659⟩,⟨Z2472,(R Z5854 u114 114),Z2472,Z2472⟩,⟨Z3651,Z7386,Z3651,Z3651⟩⟩,⟨⟨Z942,(R (R Z4873 u12 12) u76 76),Z942,Z942⟩,⟨(R u36 Z1844 36),(R Z5404 u114 114),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u36 Z2685 36),Z6725,(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3854,Z7710,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3980 u12 12) u76 76),Z7810,(R u65 Z22 65)⟩,⟨(R u28 Z987 28),(R (R Z4898 u12 12) u76 76),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1924,(R Z5437 u114 114),Z1924,Z1924⟩,⟨(R (R Z2766 u119 119) u125 125),Z6766,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨Z294,Z4258,Z294,Z294⟩,⟨Z1195,Z5059,Z1195,Z1195⟩,⟨Z2083,(R Z5560 u114 114),Z2083,Z2083⟩,⟨(R u57 Z3022 57),Z6912,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z472,(R (R Z4734 u12 12) u76 76),Z472,Z472⟩,⟨(R u28 Z1407 28),Z5212,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2269,Z5748,Z2269,Z2269⟩,⟨Z3500,Z7173,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4809 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z5318,Z1743,Z1743⟩,⟨(R u121 Z2544 121),Z6146,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3716,(R Z7478 u119 119),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4016 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z4934,Z1025,Z1025⟩,⟨Z1963,Z5468,Z1963,Z1963⟩,⟨(R Z2849 u63 63),Z6814,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z322 71),Z4412,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,Z5105,Z1223,Z1223⟩,⟨Z2136,Z5599,Z2136,Z2136⟩,⟨(R u126 Z3204 126),Z6966,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z519,(R (R Z4753 u12 12) u76 76),Z519,Z519⟩,⟨(R (R Z1498 u94 94) u125 125),Z5233,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u111 Z2323 111),Z5781,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3547,Z7268,Z3547,Z3547⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4829 u12 12) u76 76),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1805,Z5341,Z1805,Z1805⟩,⟨Z2637,Z6423,Z2637,Z2637⟩,⟨Z3775,Z7613,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,Z4962,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5489,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2925 u119 119) u128 128),Z6859,(R (R Z2925 u119 119) u128 128),(R (R Z2925 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4564,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1265 121),Z5149,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2185,(R Z5619 u114 114),Z2185,Z2185⟩,⟨Z3355,Z7032,Z3355,Z3355⟩⟩,⟨⟨Z632,(R (R Z4771 u12 12) u76 76),Z632,Z632⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5266,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2396,Z5820,Z2396,Z2396⟩,⟨Z3594,Z7301,Z3594,Z3594⟩⟩,⟨⟨(R u82 Z902 82),(R (R Z4860 u12 12) u76 76),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u36 Z1828 36),Z5378,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2672 36),Z6666,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3825,Z7668,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4180,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1126 u94 94),Z4988,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2046,Z5514,Z2046,Z2046⟩,⟨(R u57 Z2948 57),Z6884,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4660,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z5193,Z1341,Z1341⟩,⟨(R u111 Z2226 111),(R Z5640 u114 114),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3424,Z7101,Z3424,Z3424⟩⟩,⟨⟨Z679,(R (R Z4791 u12 12) u76 76),Z679,Z679⟩,⟨(R u65 Z1689 65),Z5290,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5860 u114 114),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3663,Z7416,Z3663,Z3663⟩⟩,⟨⟨Z950,(R (R Z4878 u12 12) u76 76),Z950,Z950⟩,⟨Z1894,Z5412,Z1894,Z1894⟩,⟨Z2701,Z6733,Z2701,Z2701⟩,⟨Z3861,(R Z7717 u119 119),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3988 u12 12) u76 76),Z7819,(R u65 Z26 65)⟩,⟨(R u82 Z997 82),Z4905,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1937,Z5441,Z1937,Z1937⟩,⟨(R (R Z2771 u119 119) u125 125),Z6785,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨Z298,Z4274,Z298,Z298⟩,⟨Z1204,Z5066,Z1204,Z1204⟩,⟨(R u57 Z2095 57),(R Z5566 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨Z484,(R (R Z4738 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1416 28),(R Z5216 u114 114),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R Z2289 u100 100),Z5756,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3506,Z7216,Z3506,Z3506⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4815 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5323,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2551 121),Z6213,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3735,Z7576,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4024 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z4939,Z1046,Z1046⟩,⟨Z1969,Z5474,Z1969,Z1969⟩,⟨Z2884,Z6824,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z329 71),(R Z4448 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1227,Z5117,Z1227,Z1227⟩,⟨(R Z2161 u46 46),Z5604,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3318,Z6986,Z3318,Z3318⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4758 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1510 62),Z5239,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u111 Z2336 111),Z5792,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3566,Z7278,Z3566,Z3566⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z4833 u12 12) u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1815 u100 100),Z5345,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2655,Z6429,Z2655,Z2655⟩,⟨Z3782,Z7621,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1090,Z4969,Z1090,Z1090⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z5494 u114 114),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R Z2930 u128 128),Z6864,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4580,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z5157,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z5625,Z2189,Z2189⟩,⟨Z3375,Z7056,Z3375,Z3375⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z4776 u12 12) u76 76),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u95 (R Z1600 u79 79) 95),Z5272,(R u95 (R Z1600 u79 79) 95),(R u95 (R Z1600 u79 79) 95)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z5835,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,⟨Z3614,Z7327,Z3614,Z3614⟩⟩,⟨⟨(R (R u82 Z912 82) u114 114),(R (R Z4864 u12 12) u76 76),(R (R u82 Z912 82) u114 114),(R (R u82 Z912 82) u114 114)⟩,⟨(R u36 Z1832 36),Z5385,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2677,Z6695,Z2677,Z2677⟩,⟨Z3829,Z7676,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4202,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5018,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,Z5518,Z2059,Z2059⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4680 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1351 28),Z5198,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2239 u123 123),Z5648,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3441,Z7145,Z3441,Z3441⟩⟩,⟨⟨Z685,(R (R Z4795 u12 12) u76 76),Z685,Z685⟩,⟨(R u65 Z1698 65),Z5296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2487 111),Z6006,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3671,Z7461,Z3671,Z3671⟩⟩,⟨⟨Z964,(R (R (R Z4883 u12 12) u76 76) u114 114),Z964,Z964⟩,⟨Z1899,Z5421,Z1899,Z1899⟩,⟨(R (R Z2715 u100 100) u114 114),Z6743,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z3868,(R Z7722 u119 119),Z3868,Z3868⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39359 ok39359)
