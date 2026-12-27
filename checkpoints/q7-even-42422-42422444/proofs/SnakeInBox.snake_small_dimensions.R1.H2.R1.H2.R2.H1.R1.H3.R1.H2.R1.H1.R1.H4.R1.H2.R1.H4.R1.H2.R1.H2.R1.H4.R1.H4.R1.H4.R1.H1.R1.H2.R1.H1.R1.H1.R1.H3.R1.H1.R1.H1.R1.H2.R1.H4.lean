import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s23222 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 8855446047466539712540) (lf 548883) (lf 548883)) (node (lf 62125695688749) (lf 8486511185782886891584) (lf 62125695688749) (lf 62125695688749)) (lf 123709622493337) (lf 3482023)) (node (node (lf 7527046280383705464964) (lf 126458065109076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362575917) (lf 1117015860944044122) (lf 4362575917) (lf 4362575917)) (lf 128108608643239) (lf 16107266160)) (node (node (lf 7822230220957885309060) (lf 9150539918246993887276) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 5973254153) (lf 7969876220142187741192) (lf 5973254153) (lf 5973254153)) (lf 132507192074449) (lf 9060728922)) (node (node (lf 87045020344130017658339344) (lf 9150620987438333214772) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1080978823360118928) (lf 7969930296323065118788) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 14093884496544902529086) (lf 9150593950447406153752))) (node (node (node (lf 1597603) (lf 112161729380396) (lf 1597603) (lf 1597603)) (node (lf 12282405043) (lf 954875278302806092) (lf 12282405043) (lf 12282405043)) (lf 1008927826794610844) (lf 3391869)) (node (node (lf 1695903) (lf 131956831289446) (lf 1695903) (lf 1695903)) (node (lf 1581121) (lf 1080987063388291168) (lf 1581121) (lf 1581121)) (lf 66528037642343) (lf 94567329153068)) (node (node (lf 2214797333) (lf 1116987273641803820) (lf 2214797333) (lf 2214797333)) (node (lf 113263322349706) (lf 7969903243938975268876) (lf 113263322349706) (lf 113263322349706)) (lf 1007699) (lf 85772107743256)) (node (node (lf 11611185285) (lf 918834386655871030) (lf 11611185285) (lf 11611185285)) (node (lf 12544308434414017740820) (lf 8781695128555888640080) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178785) (lf 136349911810076))) (node (node (node (lf 188423) (lf 12080463924) (lf 188423) (lf 188423)) (node (lf 12148162708) (lf 9150621000632472748108) (lf 12148162708) (lf 12148162708)) (lf 123709958095056) (lf 810731505138958360)) (node (node (lf 12013707411) (lf 9150395803058917769260) (lf 12013707411) (lf 12013707411)) (node (lf 15235342531) (lf 936825696159399948) (lf 15235342531) (lf 15235342531)) (lf 1941613) (lf 98964502642699)) (node (node (lf 10671595675) (lf 864790091615698996) (lf 10671595675) (lf 10671595675)) (node (lf 8117504253868195217548) (lf 7674638249566820237332) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8121147495) (lf 774702704831594520)) (node (node (lf 1417261) (lf 100064014581814) (lf 1417261) (lf 1417261)) (lf 14967054487) (lf 3391821) (lf 8486313007608072929308))) (node (node (node (lf 614411) (lf 12885639232) (lf 614411) (lf 614411)) (node (lf 8120623157) (lf 8855446078252865290324) (lf 8120623157) (lf 8120623157)) (lf 15906709701) (lf 11543863340)) (node (node (lf 117110136283283) (lf 8855301941074556616748) (lf 117110136283283) (lf 117110136283283)) (node (lf 15503843527) (lf 7231799291609604079624) (lf 15503843527) (lf 15503843527)) (lf 69826572574823) (lf 1117004867103031372)) (node (node (lf 990878240020267148) (lf 8855392017465150701620) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16040714443) (lf 7305766419586253045782) (lf 16040714443) (lf 16040714443)) (lf 136905708339416) (lf 864774697379168280)) (node (node (lf 1062946280693858444) (lf 8855355995265201438784) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526963769429) (lf 3408225) (lf 864776898818342940)))) (node (node (node (node (lf 1204357) (lf 8855473069064303984668) (lf 1204357) (lf 1204357)) (node (lf 132504104607919) (lf 1008911878103760960) (lf 132504104607919) (lf 132504104607919)) (lf 52232909840411) (lf 3424627)) (node (node (lf 1187979) (lf 14228111444) (lf 1187979) (lf 1187979)) (node (lf 4094009373) (lf 1117019159478976602) (lf 4094009373) (lf 4094009373)) (lf 128108608413863) (lf 1106046)) (node (node (lf 10268893331) (lf 94565114265644) (lf 10268893331) (lf 10268893331)) (node (lf 7047094281) (lf 8560181037701221892104) (lf 7047094281) (lf 7047094281)) (lf 132506789224625) (lf 1117015860944044039)) (node (node (lf 12013838499) (lf 98964503085108) (lf 12013838499) (lf 12013838499)) (node (lf 6107603027) (lf 8781650085962545086532) (lf 6107603027) (lf 6107603027)) (lf 3293443) (lf 83571340296216))) (node (node (node (lf 4630814725) (lf 126455380754476) (lf 4630814725) (lf 4630814725)) (node (lf 1499315) (lf 1035940071327088716) (lf 1499315) (lf 1499315)) (lf 15101321423) (lf 3506557)) (node (node (lf 2214731789) (lf 16643981418) (lf 2214731789) (lf 2214731789)) (node (lf 4362477601) (lf 1080987064327864416) (lf 4362477601) (lf 4362477601)) (lf 16175145191) (lf 954862086109429812)) (node (node (lf 5972893705) (lf 1116987274044571692) (lf 5972893705) (lf 5972893705)) (node (lf 12249124496039062568972) (lf 8560262104693537964044) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 111830139851395718072385586) (lf 98966247473176)) (node (node (lf 10846928735012479320070) (lf 954863182601158710) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 119311307415701) (lf 3522861) (lf 7084324429206577840156))) (node (node (node (lf 1237127) (lf 105565330604086) (lf 1237127) (lf 1237127)) (node (lf 4228309015) (lf 112158642618444) (lf 4228309015) (lf 4228309015)) (lf 7181492323) (lf 83572212580376)) (node (node (lf 1220629) (lf 7822239236948668891180) (lf 1220629) (lf 1220629)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (lf 7584194637) (lf 100064618856502)) (node (node (lf 15944730714125) (lf 7822338320538517733428) (lf 15944730714125) (lf 15944730714125)) (node (lf 8707854109071898083468) (lf 7674755343157132083220) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7986798647) (lf 7527082313574408159256)) (node (node (lf 90673421238059478307651596) (lf 1008906380545622070) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14161600663) (lf 3375445) (lf 810733703289798684))) (node (node (node (lf 1663115) (lf 131954281152576) (lf 1663115) (lf 1663115)) (node (lf 4362510361) (lf 8855473099850629562452) (lf 4362510361) (lf 4362510361)) (lf 129757943185604) (lf 12080734260)) (node (node (lf 99516071190661) (lf 918828888023990316) (lf 99516071190661) (lf 99516071190661)) (node (lf 7047012421) (lf 747672307484590088) (lf 7047012421) (lf 7047012421)) (lf 131957436235982) (lf 1008922871206674443)) (node (node (lf 4228112411) (lf 1035926877187555380) (lf 4228112411) (lf 4228112411)) (node (lf 1712209) (lf 8560226083593100328986) (lf 1712209) (lf 1712209)) (lf 1040507) (lf 918817892907712536)) (node (node (lf 7449600047) (lf 8265096213702441074752) (lf 7449600047) (lf 7449600047)) (lf 66526426865689) (lf 3514795) (lf 954848890023739420)))) (node (node (node (node (lf 1204359) (lf 1116978477548781596) (lf 1204359) (lf 1204359)) (node (lf 132504104607889) (lf 1035933475868033088) (lf 132504104607889) (lf 132504104607889)) (lf 12765696389844702937114) (lf 3408249)) (node (node (lf 1695889) (lf 16107044954) (lf 1695889) (lf 1695889)) (node (lf 12953575607) (lf 8456585306) (lf 12953575607) (lf 12953575607)) (lf 135805189808295) (lf 94567060422700)) (node (node (lf 12282159251) (lf 8486511174787770613804) (lf 12282159251) (lf 12282159251)) (node (lf 1663051) (lf 7231790286609372577804) (lf 1663051) (lf 1663051)) (lf 1085498367650955440) (lf 136347495776267)) (node (node (lf 15235080355) (lf 7527136373262611120182) (lf 15235080355) (lf 15235080355)) (node (lf 1745107) (lf 8560262136579375169606) (lf 1745107) (lf 1745107)) (lf 3227913) (lf 98966515908636))) (node (node (node (lf 13221568645) (lf 11543756844) (lf 13221568645) (lf 13221568645)) (node (lf 1466515) (lf 112158642487372) (lf 1466515) (lf 1466515)) (lf 1585320401457315920) (lf 3408255)) (node (node (lf 9731940489) (lf 16644030584) (lf 9731940489) (lf 9731940489)) (node (lf 12953567408) (lf 126452293779558) (lf 12953567408) (lf 12953567408)) (lf 136355549880550) (lf 1008905279020367883)) (node (node (lf 84122707067016) (lf 8264961099116549947444) (lf 84122707067016) (lf 84122707067016)) (node (lf 114912724082829) (lf 792714901499150356) (lf 114912724082829) (lf 114912724082829)) (lf 1859795) (lf 116558433779736)) (node (node (lf 819750800901554310) (lf 8855392018564662329398) (lf 819750800901554310) (lf 819750800901554310)) (lf 972894631594852500) (lf 3522869) (lf 774704904928591900))) (node (node (node (lf 684626317392527492) (lf 123157516910646) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 855784546461073558) (lf 1008922871206723668) (lf 855784546461073558) (lf 855784546461073558)) (lf 1859779) (lf 83571944439832)) (node (node (lf 46732801155093) (lf 8855256905078282829868) (lf 46732801155093) (lf 46732801155093)) (node (lf 14295802051) (lf 666607513789169672) (lf 14295802051) (lf 14295802051)) (lf 16175177933) (lf 112159514902604)) (node (node (lf 10478020867438799962132) (lf 918833287144243252) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6375989319) (lf 855766396733489174) (lf 6375989319) (lf 6375989319)) (lf 2023655) (lf 810731504266543128)) (node (node (lf 95119232770189) (lf 100064014712886) (lf 95119232770189) (lf 95119232770189)) (lf 1108007568621060294) (lf 3490133) (lf 7527136358968959959068))) (node (node (node (lf 42334217805837) (lf 123158993305676) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819259563) (lf 1117009263874359380) (lf 12819259563) (lf 12819259563)) (lf 129757942939812) (lf 12886040640)) (node (node (lf 117108525670533) (lf 8855355984270085161004) (lf 117108525670533) (lf 117108525670533)) (node (lf 5436399625) (lf 936823494652723208) (lf 5436399625) (lf 5436399625)) (lf 131407076245678) (lf 7114276871)) (node (node (lf 12819095707) (lf 98964502954036) (lf 12819095707) (lf 12819095707)) (node (lf 7584096337) (lf 8781505954281794551846) (lf 7584096337) (lf 7584096337)) (lf 958525) (lf 918817895323631640)) (node (node (lf 16040468655) (lf 9150539929242110165056) (lf 16040468655) (lf 16040468655)) (lf 8120901657) (lf 3391851) (lf 1008892084881145884)))) (node (node (node (node (lf 1335435) (lf 1116978477951549468) (lf 1335435) (lf 1335435)) (node (lf 1080969475564880016) (lf 1080969472141819968) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 15101304989) (lf 3506553)) (node (node (lf 1302663) (lf 131956428636256) (lf 1302663) (lf 1302663)) (node (lf 106115691372703) (lf 1035951066711900256) (lf 106115691372703) (lf 106115691372703)) (lf 9076843046387410583718) (lf 1080958477629521964)) (node (node (lf 1677910037) (lf 1008900882987483180) (lf 1677910037) (lf 1677910037)) (node (lf 113813212455107) (lf 7674539165976971395084) (lf 113813212455107) (lf 113813212455107)) (lf 958547) (lf 9329164394)) (node (node (lf 11611185315) (lf 7822338321638029361206) (lf 11611185315) (lf 11611185315)) (node (lf 1728659) (lf 8560262142076933308496) (lf 1728659) (lf 1728659)) (lf 3195163) (lf 10469720092))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (node (lf 3557072917) (lf 9150593979034708475980) (lf 3557072917) (lf 3557072917)) (lf 123710025212113) (lf 702645113813434392)) (node (node (lf 14026940553) (lf 810742496966901804) (lf 14026940553) (lf 14026940553)) (node (lf 14161584323) (lf 131949851967594) (lf 14161584323) (lf 14161584323)) (lf 109412288176133265261609002) (lf 1080962874132037643)) (node (node (lf 118757524684936) (lf 7822284277342989189172) (lf 118757524684936) (lf 118757524684936)) (node (lf 121509793849485) (lf 936830091722489876) (lf 121509793849485) (lf 121509793849485)) (lf 991349) (lf 10201415704)) (node (node (lf 11745468587) (lf 1035927976699183158) (lf 11745468587) (lf 11745468587)) (lf 14564352199) (lf 3227975) (lf 6715425576528734748700))) (node (node (node (lf 83572548509830) (lf 136351656640566) (lf 83572548509830) (lf 83572548509830)) (node (lf 1107989974220062870) (lf 1117009263874228308) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15638225093) (lf 1008892084880637963)) (node (node (lf 99516071190675) (lf 864785692495446060) (lf 99516071190675) (lf 99516071190675)) (node (lf 14295801989) (lf 675614713043927048) (lf 14295801989) (lf 14295801989)) (lf 15906480301) (lf 112159515033676)) (node (node (lf 121506572230797) (lf 954862083089530932) (lf 121506572230797) (lf 121506572230797)) (node (lf 14966989007) (lf 972859988789952534) (lf 14966989007) (lf 14966989007)) (lf 8121147481) (lf 8855256894083166552088)) (node (node (lf 792728653582860428) (lf 918839883140268096) (lf 792728653582860428) (lf 792728653582860428)) (lf 1108007568620961942) (lf 3473755) (lf 8486367050803601473564))) (node (node (node (lf 112710479093893) (lf 136353133035596) (lf 112710479093893) (lf 112710479093893)) (node (lf 12752142490) (lf 1117009264277127252) (lf 12752142490) (lf 12752142490)) (lf 61029808136231) (lf 15436144742)) (node (node (lf 7822122132367603810436) (lf 8265096202707324796972) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 5973352517) (lf 7010510420318724866056) (lf 5973352517) (lf 5973352517)) (lf 13577312605488510992464) (lf 131950455947354)) (node (node (lf 14966841503) (lf 9150593965840568942644) (lf 14966841503) (lf 14966841503)) (node (lf 132505178579089) (lf 7674737355146901635140) (lf 132505178579089) (lf 132505178579089)) (lf 1933532) (lf 83569997987864)) (node (node (lf 12819226791) (lf 105560230543424) (lf 12819226791) (lf 12819226791)) (lf 16711950553) (lf 3285391) (lf 1116978477548650524))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150593952646429409308) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446957) (lf 1008911876761583680) (lf 62126769446957) (lf 62126769446957)) (lf 136903762026649) (lf 3506545)) (node (node (lf 7527046286980976582794) (lf 14227947604) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362575901) (lf 123153758814298) (lf 4362575901) (lf 4362575901)) (lf 135805726957799) (lf 16644104312)) (node (node (lf 10256524826167014998022) (lf 954857687458938924) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7046995977) (lf 8560172030501967134728) (lf 7046995977) (lf 7046995977)) (lf 132507191877809) (lf 8456454155)) (node (node (lf 2617548835) (lf 1035926878798266420) (lf 2617548835) (lf 2617548835)) (node (lf 1080987069898670224) (lf 8560226106682844512324) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 14093884496544902398014) (lf 1008889887871205400))) (node (node (node (lf 7158066364012550996100) (lf 116559775957036) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482931) (lf 9150539935839179931724) (lf 1482931) (lf 1482931)) (lf 1826911) (lf 3416479)) (node (node (lf 1695919) (lf 136354877866086) (lf 1695919) (lf 1695919)) (node (lf 4362592305) (lf 1117015860944126048) (lf 4362592305) (lf 4362592305)) (lf 7584161895) (lf 819754097288069172)) (node (node (lf 1677893641) (lf 94566456573996) (lf 1677893641) (lf 1677893641)) (node (lf 1679437) (lf 8560199054298754662412) (lf 1679437) (lf 1679437)) (lf 811091) (lf 702645111867277336)) (node (node (lf 12148056197) (lf 8855355989767643299894) (lf 12148056197) (lf 12148056197)) (lf 12544308436063486509076) (lf 3244321) (lf 10470015004))) (node (node (node (lf 319495) (lf 131953475846196) (lf 319495) (lf 319495)) (node (lf 99517749035156) (lf 1035940072937799756) (lf 99517749035156) (lf 99517749035156)) (lf 123709958062288) (lf 819738704125280280)) (node (node (lf 14161191059) (lf 810742499382820908) (lf 14161191059) (lf 14161191059)) (node (lf 14161633475) (lf 936845487368699952) (lf 14161633475) (lf 14161633475)) (lf 7584194667) (lf 864791193073483830)) (node (node (lf 10537361555) (lf 8855301945472603127860) (lf 10537361555) (lf 10537361555)) (node (lf 8707800064226900869260) (lf 7305793440084505690132) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8121147447) (lf 8264916047727113371672)) (node (node (lf 26941055131685) (lf 1008906379203444790) (lf 26941055131685) (lf 26941055131685)) (lf 16577667271) (lf 3440973) (lf 810733701947621404))) (node (node (node (lf 1155211) (lf 123158187999296) (lf 1155211) (lf 1155211)) (node (lf 4362526745) (lf 9150593983432754987092) (lf 4362526745) (lf 4362526745)) (lf 15906709669) (lf 12080021511)) (node (node (lf 86321931657349) (lf 9150449846254446313516) (lf 86321931657349) (lf 86321931657349)) (node (lf 1035941177349128326) (lf 7305586267904576503816) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826438324327) (lf 112159246762060)) (node (node (lf 120956816359564) (lf 9150539922645040398388) (lf 120956816359564) (lf 120956816359564)) (node (lf 14966972615) (lf 8560145016600784257046) (lf 14966972615) (lf 14966972615)) (lf 16712122600) (lf 8265006119719660945432)) (node (node (lf 7449485359) (lf 9150503900445091135552) (lf 7449485359) (lf 7449485359)) (lf 53332287332377) (lf 3440993) (lf 9150503880653881835548)))) (node (node (node (node (lf 1335429) (lf 9150620974244193681436) (lf 1335429) (lf 1335429)) (node (lf 106114751766673) (lf 1035933474525855808) (lf 106114751766673) (lf 106114751766673)) (lf 50033349713947) (lf 3506547)) (node (node (lf 1187975) (lf 15033172058) (lf 1187975) (lf 1187975)) (node (lf 1564735) (lf 126452293746778) (lf 1564735) (lf 1564735)) (lf 131407143526567) (lf 1032203)) (node (node (lf 100615985504407) (lf 1080958476085837868) (lf 100615985504407) (lf 100615985504407)) (node (lf 7047159817) (lf 7969930263337716285448) (lf 7047159817) (lf 7047159817)) (lf 1085498367919587536) (lf 1117015860944044043)) (node (node (lf 15235063971) (lf 9150666023434607001652) (lf 15235063971) (lf 15235063971)) (node (lf 5704933443) (lf 7969930297422576746566) (lf 5704933443) (lf 5704933443)) (lf 3482023) (lf 1080947481909264408))) (node (node (node (lf 9463472261) (lf 11543593004) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 112157300310092) (lf 12282388643) (lf 12282388643)) (lf 15101321375) (lf 3539325)) (node (node (lf 2214731785) (lf 1032298) (lf 2214731785) (lf 2214731785)) (node (lf 12953567408) (lf 1117015861346893920) (lf 12953567408) (lf 12953567408)) (lf 16712016103) (lf 98962086723595)) (node (node (lf 84122774184073) (lf 7084369478396991160372) (lf 84122774184073) (lf 84122774184073)) (node (lf 12249124497688531337228) (lf 8781650055176219508748) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2023651) (lf 100065759117336)) (node (node (lf 100617059360931) (lf 8265096208204882935862) (lf 100617059360931) (lf 100617059360931)) (lf 121510330671253) (lf 3391797) (lf 7527046286976412385308))) (node (node (node (lf 1368199) (lf 112162400469046) (lf 1368199) (lf 1368199)) (node (lf 3691307031) (lf 9150666036628746534988) (lf 3691307031) (lf 3691307031)) (lf 7181459523) (lf 1008889888475185176)) (node (node (lf 46732801122323) (lf 819749696221659180) (lf 46732801122323) (lf 46732801122323)) (node (lf 5704884293) (lf 7453115184498247565320) (lf 5704884293) (lf 5704884293)) (lf 7584194605) (lf 105562176700480)) (node (node (lf 33537051025429) (lf 918833286070501428) (lf 33537051025429) (lf 33537051025429)) (node (lf 1695823) (lf 7969930269934786052116) (lf 1695823) (lf 1695823)) (lf 16712130791) (lf 7822230218754297856024)) (node (node (lf 90673421238059478307602444) (lf 1035927976967716918) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14966907031) (lf 3391829) (lf 7084369465202851627036))) (node (node (node (lf 1155085) (lf 136352327729216) (lf 1155085) (lf 1155085)) (node (lf 8120705077) (lf 9150621005030519259220) (lf 8120705077) (lf 8120705077)) (lf 129757943185572) (lf 12214919222)) (node (node (lf 117108257235077) (lf 8265060173910305767468) (lf 117108257235077) (lf 117108257235077)) (node (lf 4765294601) (lf 855758700152094728) (lf 4765294601) (lf 4765294601)) (lf 131957436235950) (lf 116555346771979)) (node (node (lf 6375596059) (lf 98963160776756) (lf 6375596059) (lf 6375596059)) (node (lf 6510223437) (lf 7969930278730879074340) (lf 6510223437) (lf 6510223437)) (lf 1007723) (lf 8265060162915189489688)) (node (node (lf 11879702699) (lf 8486457142587358347328) (lf 11879702699) (lf 11879702699)) (lf 8120967257) (lf 3424615) (lf 8855392004271011168284)))) (node (node (node (node (lf 1335431) (lf 85770363551772) (lf 1335431) (lf 1335431)) (node (lf 864788446912544912) (lf 1080969471202246720) (lf 864788446912544912) (lf 864788446912544912)) (lf 12765696388194831515674) (lf 3424633)) (node (node (lf 1302667) (lf 16643981402) (lf 1302667) (lf 1302667)) (node (lf 12953575599) (lf 1117024657037197402) (lf 12953575599) (lf 12953575599)) (lf 9076870068535266394310) (lf 94567328858156)) (node (node (lf 12282224791) (lf 1008900881645305900) (lf 12282224791) (lf 12282224791)) (node (lf 50033081294923) (lf 7305577262904345001996) (lf 50033081294923) (lf 50033081294923)) (lf 1085497268139327664) (lf 136348770959466)) (node (node (lf 8338730055520019054755) (lf 7822284278442500816950) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14295916739) (lf 7969930299621600002122) (lf 14295916739) (lf 14295916739)) (lf 3162383) (lf 100066027552796))) (node (node (node (lf 10000375941) (lf 100067638165556) (lf 10000375941) (lf 10000375941)) (node (lf 1482805) (lf 8486511192379956658252) (lf 1482805) (lf 1482805)) (lf 1585320401457315872) (lf 3441023)) (node (node (lf 11879456909) (lf 7084360466799689891884) (lf 11879456909) (lf 11879456909)) (node (lf 1581232) (lf 9150666050922397696102) (lf 1581232) (lf 1581232)) (lf 61030211084387) (lf 1008905281906409524)) (node (node (lf 972861642219094152) (lf 8855256909476329340980) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 121509793849541) (lf 855765297221861396) (lf 121509793849541) (lf 121509793849541)) (lf 1859763) (lf 10201284632)) (node (node (lf 1035923583015338118) (lf 9150539923744552026166) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 990909030104334484) (lf 3162431) (lf 8855211860285916020764))) (node (node (node (lf 684626317392527492) (lf 126456051843126) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1107989974220161190) (lf 1035944469373599828) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1859747) (lf 810733703893778460)) (node (node (lf 46732801187861) (lf 819749698637578284) (lf 46732801187861) (lf 46732801187861)) (node (lf 14295867589) (lf 7231790284410349322248) (lf 14295867589) (lf 14295867589)) (lf 16175177901) (lf 1008918475777507404)) (node (node (lf 10478020865789331144716) (lf 8855355988668131672116) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7449862223) (lf 882787994900365334) (lf 7449862223) (lf 7449862223)) (lf 16577781943) (lf 819738701105381400)) (node (node (lf 97318390243469) (lf 1080963974583681078) (lf 97318390243469) (lf 97318390243469)) (lf 999917878626533526) (lf 3359067) (lf 7822284264148849655836))) (node (node (node (lf 95118293082253) (lf 126457528238156) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819194011) (lf 116556689129556) (lf 12819194011) (lf 12819194011)) (lf 1892455) (lf 14228185172)) (node (node (lf 117110136348821) (lf 9150503889449974857772) (lf 117110136348821) (lf 117110136348821)) (node (lf 7047159879) (lf 972852292208558088) (lf 7047159879) (lf 7047159879)) (lf 1974385) (lf 9060565082)) (node (node (lf 14966579355) (lf 8486511179185817124916) (lf 14966579355) (lf 14966579355)) (node (lf 132505178595533) (lf 8560226090190170095654) (lf 132505178595533) (lf 132505178595533)) (lf 892989) (lf 954846691000483864)) (node (node (lf 11745452199) (lf 954868682575216704) (lf 11745452199) (lf 11745452199)) (lf 15101272277) (lf 3441003) (lf 1035913683048022044)))) (node (node (node (node (lf 1597579) (lf 98967589650476) (lf 1597579) (lf 1597579)) (node (lf 1080969475564863632) (lf 1116998269160849472) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 14832804045) (lf 3187075)) (node (node (lf 1433735) (lf 136354475212896) (lf 1433735) (lf 1433735)) (node (lf 12819292335) (lf 8855473106447699329120) (lf 12819292335) (lf 12819292335)) (lf 9076870068535266164902) (lf 1080958477897957420)) (node (node (lf 2214797335) (lf 1035922479409578028) (lf 2214797335) (lf 2214797335)) (node (lf 927853687049044106) (lf 7674638245168773726220) (lf 927853687049044106) (lf 927853687049044106)) (lf 1007735) (lf 1117024658312331376)) (node (node (lf 12148056227) (lf 918834385582129206) (lf 12148056227) (lf 12148056227)) (node (lf 12544308436063486623812) (lf 8781623070961850581072) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3277083) (lf 126454307012636))) (node (node (node (lf 13221666949) (lf 12080332852) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025196665124454420) (lf 1008918475173527628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 123709890961617) (lf 10201653272)) (node (node (lf 14027202705) (lf 8264952087519248678956) (lf 14027202705) (lf 14027202705)) (node (lf 15235326147) (lf 136347898544234) (lf 15235326147) (lf 15235326147)) (lf 109412288176133265261412394) (lf 1080962875944468532)) (node (node (lf 118757524668552) (lf 864790090541957172) (lf 118757524668552) (lf 118757524668552)) (node (lf 121510062301381) (lf 1071938082556870676) (lf 121510062301381) (lf 121510062301381)) (lf 958549) (lf 131951596797976)) (node (node (lf 11611234467) (lf 100062672404534) (lf 11611234467) (lf 11611234467)) (lf 14564352151) (lf 3457353) (lf 7084360458003596869660))) (node (node (node (lf 106507) (lf 12214845494) (lf 106507) (lf 106507)) (node (lf 9076653868811560468630) (lf 116556688998484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638225061) (lf 85769020735499)) (node (node (lf 117108257235091) (lf 8265006130714777223212) (lf 117108257235091) (lf 117108257235091)) (node (lf 954875284410613892) (lf 6124994647185017716744) (lf 954875284410613892) (lf 954875284410613892)) (lf 1957999) (lf 1080976068271767559)) (node (node (lf 121506572181645) (lf 8265096207105371308084) (lf 121506572181645) (lf 121506572181645)) (node (lf 16040730831) (lf 7010510428015306260502) (lf 16040730831) (lf 16040730831)) (lf 8121032793) (lf 819738703521300504)) (node (node (lf 1062946280693907620) (lf 8265060184905422045248) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1108007568218308758) (lf 3490139) (lf 864776897476165660))) (node (node (node (lf 112711552966797) (lf 13691240524) (lf 112711552966797) (lf 112711552966797)) (node (lf 12752076954) (lf 1035951066443415642) (lf 12752076954) (lf 12752076954)) (lf 108203214782563847118798918) (lf 15435874315)) (node (node (lf 7822230220957885309074) (lf 8486457131592242069548) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7047094341) (lf 7305658325498614562824) (lf 7047094341) (lf 7047094341)) (lf 13577312605488510992432) (lf 131948912263179)) (node (node (lf 53328528777241) (lf 1008905281033994292) (lf 53328528777241) (lf 53328528777241)) (node (lf 132506252353681) (lf 7969885260326791331908) (lf 132506252353681) (lf 132506252353681)) (lf 69826975227999) (lf 1080947480969560088)) (node (node (lf 16040452263) (lf 1080969471202115648) (lf 16040452263) (lf 16040452263)) (lf 15101272217) (lf 3375473) (lf 85770363420700))))) (node (node (node (node (node (lf 1106053) (lf 1008892086894460956) (lf 1106053) (lf 1106053)) (node (lf 62125695672337) (lf 8855446067257749012544) (lf 62125695672337) (lf 62125695672337)) (lf 136904298930329) (lf 3359091)) (node (node (lf 7527046286980775231620) (lf 131955623329876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094074925) (lf 126450951569498) (lf 4094074925) (lf 4094074925)) (lf 131407277777095) (lf 16644137080)) (node (node (lf 10256632915856673923078) (lf 1008900880974168108) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 7047159889) (lf 7674737322161552801800) (lf 7047159889) (lf 7047159889)) (lf 132507057856721) (lf 9329164378)) (node (node (lf 11208532131) (lf 1080962874132480052) (lf 11208532131) (lf 11208532131)) (node (lf 1080987069898653840) (lf 8781587035567761784900) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 14093884496544365527102) (lf 1035911484293300248))) (node (node (node (lf 872488965) (lf 11543461932) (lf 872488965) (lf 872488965)) (node (lf 12148170915) (lf 954875279644983372) (lf 12148170915) (lf 12148170915)) (lf 69825498701915) (lf 3441021)) (node (node (lf 7600842271574581133446) (lf 15436071014) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362592289) (lf 123153758896224) (lf 4362592289) (lf 4362592289)) (lf 8121032807) (lf 864790093561856052)) (node (node (lf 2214797321) (lf 9150666019036560490540) (lf 2214797321) (lf 2214797321)) (node (lf 12249124497688531386436) (lf 8560226075896518934540) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 811059) (lf 702645113209454616)) (node (node (lf 810742502000967812) (lf 9150503894947532996662) (lf 810742502000967812) (lf 810742502000967812)) (lf 117112149942421) (lf 3309863) (lf 6641602571436743295004))) (node (node (node (lf 581639) (lf 136351522422836) (lf 581639) (lf 581639)) (node (lf 12148048020) (lf 1080976068272013388) (lf 12148048020) (lf 12148048020)) (lf 123709823844560) (lf 864774700399067160)) (node (node (lf 10403111059) (lf 7084369473998944649260) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 936845487771353136) (lf 15235375299) (lf 15235375299)) (lf 7315742797) (lf 100064618561590)) (node (node (lf 711654513434574986) (lf 9150449850652492824628) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8707854109071898132620) (lf 7674728321559367811092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8523800679) (lf 774702705905336344)) (node (node (lf 33538393350187) (lf 8855446061760190873654) (lf 33538393350187) (lf 33538393350187)) (lf 16577667223) (lf 3457357) (lf 8855247889082935050268))) (node (node (node (lf 1269899) (lf 126456722931776) (lf 1269899) (lf 1269899)) (node (lf 8120705079) (lf 1008922873220038740) (lf 8120705079) (lf 8120705079)) (lf 15637979301) (lf 12080701492)) (node (node (lf 99516339658901) (lf 864785694911365164) (lf 99516339658901) (lf 99516339658901)) (node (lf 5436399685) (lf 7674521149379438624776) (lf 5436399685) (lf 5436399685)) (lf 69826438324271) (lf 112159515197516)) (node (node (lf 4228128799) (lf 954862085505450036) (lf 4228128799) (lf 4228128799)) (node (lf 16040714439) (lf 8781505945485701529622) (lf 16040714439) (lf 16040714439)) (lf 16712122584) (lf 8855301930079440338968)) (node (node (lf 4228243499) (lf 918839885556187200) (lf 4228243499) (lf 4228243499)) (lf 8120901717) (lf 3473761) (lf 954848888949997596)))) (node (node (node (node (lf 1597573) (lf 1035913684658733084) (lf 1597573) (lf 1597573)) (node (lf 132504104607917) (lf 8855473088855513284672) (lf 132504104607917) (lf 132504104607917)) (lf 12765696389844703002698) (lf 3252619)) (node (node (lf 1302673) (lf 15435874394) (lf 1302673) (lf 1302673)) (node (lf 69823350956087) (lf 131948912394330) (lf 69823350956087) (lf 69823350956087)) (lf 127008828350631) (lf 918828891043889196)) (node (node (lf 10671562903) (lf 1116987273641672748) (lf 10671562903) (lf 10671562903)) (node (lf 12101460473105837752328) (lf 8560226073697495678984) (lf 12101460473105837752328) (lf 12101460473105837752328)) (lf 1085498367919587504) (lf 131948912394251)) (node (node (lf 11476983971) (lf 1080962875072053300) (lf 11476983971) (lf 11476983971)) (node (lf 5704933395) (lf 8191291226307494019142) (lf 5704933395) (lf 5704933395)) (lf 3514795) (lf 1116976278928293912))) (node (node (node (lf 10000343173) (lf 131952938975276) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 1080976068271882316) (lf 12282388627) (lf 12282388627)) (lf 123160269275294) (lf 3359103)) (node (node (lf 3288604689) (lf 136355548954736) (lf 3288604689) (lf 3288604689)) (node (lf 12953567408) (lf 1080990361923174502) (lf 12953567408) (lf 12953567408)) (lf 136905372803303) (lf 98965375369268)) (node (node (lf 119307280507029) (lf 7527091336166825705524) (lf 119307280507029) (lf 119307280507029)) (node (lf 114912724082885) (lf 8781695091172493295628) (lf 114912724082885) (lf 114912724082885)) (lf 2023635) (lf 105563317338136)) (node (node (lf 127005875298467) (lf 8486457137089800208438) (lf 127005875298467) (lf 127005875298467)) (lf 990910679573217476) (lf 3424565) (lf 774704903854850076))) (node (node (node (lf 1630343) (lf 116560447045686) (lf 1630343) (lf 1630343)) (node (lf 100617327796375) (lf 1080976069211586636) (lf 100617327796375) (lf 100617327796375)) (lf 7181459491) (lf 83569997447175)) (node (node (lf 29139004497941) (lf 8264961094718503436332) (lf 29139004497941) (lf 29139004497941)) (node (lf 117111747289283) (lf 8559919828922833928200) (lf 117111747289283) (lf 117111747289283)) (lf 7315497005) (lf 1116998269764829248)) (node (node (lf 18143888187405) (lf 8265060178308352278580) (lf 18143888187405) (lf 18143888187405)) (node (lf 7449747535) (lf 8781587009179482718228) (lf 7449747535) (lf 7449747535)) (lf 2040055) (lf 8264952076524132401176)) (node (node (lf 97318390292645) (lf 1035927978309894198) (lf 97318390292645) (lf 97318390292645)) (lf 16577716375) (lf 3424597) (lf 819740901202378780))) (node (node (node (lf 42334217707533) (lf 12885934144) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120606745) (lf 1035944470984310868) (lf 8120606745) (lf 8120606745)) (lf 127558517031076) (lf 12214951990)) (node (node (lf 117110136316053) (lf 8486421102795223040044) (lf 117110136316053) (lf 117110136316053)) (node (lf 5973352519) (lf 882780298318970888) (lf 5973352519) (lf 5973352519)) (lf 131957436039342) (lf 1080980466318344203)) (node (node (lf 6375596055) (lf 1080962874132348980) (lf 6375596055) (lf 6375596055)) (node (lf 7583965261) (lf 7305766428382346068006) (lf 7583965261) (lf 7583965261)) (lf 1007707) (lf 918817893981454360)) (node (node (lf 11879702695) (lf 954868681233039424) (lf 11879702695) (lf 11879702695)) (lf 6510288921) (lf 3457383) (lf 9150539909450900865052)))) (node (node (node (node (lf 1597575) (lf 9150666010240467468316) (lf 1597575) (lf 1597575)) (node (lf 1080969475564880044) (lf 1116998268758081600) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 15101305045) (lf 3449251)) (node (node (lf 1433739) (lf 1032282) (lf 1433739) (lf 1433739)) (node (lf 12953575583) (lf 131949851967578) (lf 12953575583) (lf 12953575583)) (lf 9076870068535266394278) (lf 1008900883591462956)) (node (node (lf 6715326495144419672198) (lf 8855446056262632734764) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 58829979623499) (lf 7231817308207136849932) (lf 58829979623499) (lf 58829979623499)) (lf 974965) (lf 9060728938)) (node (node (lf 1351717) (lf 8265006136212335362102) (lf 1351717) (lf 1351717)) (node (lf 14295916691) (lf 8191291228506517274698) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 105563585773596))) (node (node (node (lf 11074117765) (lf 105565196386356) (lf 11074117765) (lf 11074117765)) (node (lf 3557187605) (lf 1008918473831350348) (lf 3557187605) (lf 3557187605)) (lf 1585320401457250336) (lf 3473791)) (node (node (lf 14026940557) (lf 7527082324569524437036) (lf 14026940557) (lf 14026940557)) (node (lf 13356277955) (lf 1117019159881777254) (lf 13356277955) (lf 13356277955)) (lf 61030076801099) (lf 98963160465419)) (node (node (lf 118757524684948) (lf 819754096684089396) (lf 118757524684948) (lf 118757524684948)) (node (lf 130305886871749) (lf 882786895388737556) (lf 130305886871749) (lf 130305886871749)) (lf 1728691) (lf 123155503644696)) (node (node (lf 1035927981531652230) (lf 954863185017077814) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 990910679573102740) (lf 3547567) (lf 9150359765465805717532))) (node (node (node (lf 79174032212100) (lf 12214681654) (lf 79174032212100) (lf 79174032212100)) (node (lf 1107989974220161174) (lf 116555346821204) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 15504007363) (lf 954848891969896476)) (node (node (lf 46732801122309) (lf 7527136367765052981292) (lf 46732801122309) (lf 46732801122309)) (node (lf 117111747289221) (lf 7305577260705321746440) (lf 117111747289221) (lf 117111747289221)) (lf 1941709) (lf 1008918476045942860)) (node (node (lf 86322065875085) (lf 9150503893848021368884) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027448523) (lf 891795194289324054) (lf 14027448523) (lf 14027448523)) (lf 2023607) (lf 8264961083723387158552)) (node (node (lf 130304007577741) (lf 1116992771602710582) (lf 130304007577741) (lf 130304007577741)) (lf 1108007568621060246) (lf 3391835) (lf 864776896402423836))) (node (node (node (lf 112711552868493) (lf 13691076684) (lf 112711552868493) (lf 112711552868493)) (node (lf 12013887643) (lf 9150666041026793046100) (lf 12013887643) (lf 12013887643)) (lf 61029942616163) (lf 1106010)) (node (node (lf 117110136283269) (lf 918828890439909420) (lf 117110136283269) (lf 117110136283269)) (node (lf 5973270537) (lf 999873890375434248) (lf 5973270537) (lf 5973270537)) (lf 62129856946225) (lf 7114276875)) (node (node (lf 12819095703) (lf 1008905279691817012) (lf 12819095703) (lf 12819095703)) (node (lf 132506252353743) (lf 8191291210914331230250) (lf 132506252353743) (lf 132506252353743)) (lf 1711434936395595836) (lf 9150539907251877609496)) (node (node (lf 12819226795) (lf 1008911876090445888) (lf 12819226795) (lf 12819226795)) (lf 16711885013) (lf 3457387) (lf 85769021243420)))) (node (node (node (node (lf 1335443) (lf 100067101294636) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 8265096220299510841420) (lf 1466419) (lf 1466419)) (lf 14832803997) (lf 3219847)) (node (node (lf 1695879) (lf 15033417824) (lf 1695879) (lf 1695879)) (node (lf 12819292319) (lf 9150621011627589025888) (lf 12819292319) (lf 12819292319)) (lf 9076870067985174806694) (lf 1116987274916986924)) (node (node (lf 1677910025) (lf 8855473077860397006892) (lf 1677910025) (lf 1677910025)) (node (lf 113263389532298) (lf 7453376395475658784780) (lf 113263389532298) (lf 113263389532298)) (lf 974947) (lf 131949851967499)) (node (node (lf 99517413499013) (lf 8265060179407863906358) (lf 99517413499013) (lf 99517413499013)) (node (lf 12544308436063486623764) (lf 8560289163674697580624) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3391773) (lf 10469851164))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 1035940071595622476) (lf 99517816152213) (lf 99517816152213)) (lf 1013431976714764496) (lf 10201686040)) (node (node (lf 10134659219) (lf 810742498040643628) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 1117024657439916144) (lf 13624729795) (lf 13624729795)) (lf 109412288167125515646877738) (lf 1116991672695062580)) (node (node (lf 1269787) (lf 8265006135112823734324) (lf 1269787) (lf 1269787)) (node (lf 114912724033677) (lf 7231916391796985692180) (lf 114912724033677) (lf 114912724033677)) (lf 958517) (lf 136349643374616)) (node (node (lf 11745452195) (lf 1080963973643976758) (lf 11745452195) (lf 11745452195)) (lf 14967054535) (lf 3490121) (lf 810733700873879580))) (node (node (node (lf 221195) (lf 112163071557696) (lf 221195) (lf 221195)) (node (lf 4362526773) (lf 8486511196778003169364) (lf 4362526773) (lf 4362526773)) (lf 15906660549) (lf 1116978478823964700)) (node (node (lf 99516339626131) (lf 8486367059599694495788) (lf 99516339626131) (lf 99516339626131)) (node (lf 12027736546106338197510) (lf 6493929528659879837704) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856929895) (lf 1080976069815566412)) (node (node (lf 120956816408724) (lf 8486457135990288580660) (lf 120956816408724) (lf 120956816408724)) (node (lf 13893198023) (lf 7305658333195195957270) (lf 13893198023) (lf 13893198023)) (lf 13872496543863466164312) (lf 7527136356769936703512)) (node (node (lf 1062946280693907596) (lf 8486421113790339317824) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 1777753) (lf 3318163) (lf 8855301932278463594524))) (node (node (node (lf 6346382602072256233604) (lf 14227816532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11946770586) (lf 123152416637018) (lf 11946770586) (lf 11946770586)) (lf 108203214782563847118798886) (lf 15436177510)) (node (node (lf 7822230218758660702340) (lf 954857686116761644) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 5436383241) (lf 7305793433487435923464) (lf 5436383241) (lf 5436383241)) (lf 13577312605488510795824) (lf 136348502523994)) (node (node (lf 53330676293661) (lf 1035926877456089140) (lf 53330676293661) (lf 53330676293661)) (node (lf 1080987069898670284) (lf 8560181070686570725444) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 69826438225983) (lf 1116976278525394968)) (node (node (lf 16040583343) (lf 1116998268757950528) (lf 16040583343) (lf 16040583343)) (lf 16711884953) (lf 3408241) (lf 8486511165991677591580))))) (node (node (node (node (node (lf 1138821) (lf 1035913683316555804) (lf 1138821) (lf 1138821)) (node (lf 132503030849709) (lf 9150593972437638709312) (lf 132503030849709) (lf 132503030849709)) (lf 1117015867454554264) (lf 3391859)) (node (node (lf 81605370723245044590002182) (lf 136353669906516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4094074909) (lf 1080990361923141722) (lf 4094074909) (lf 4094074909)) (lf 135805324288199) (lf 1032199)) (node (node (lf 100615582834835) (lf 1035922479141044268) (lf 100615582834835) (lf 100615582834835)) (node (lf 5973352457) (lf 7969885227341442498568) (lf 5973352457) (lf 5973352457)) (lf 132507057660081) (lf 123152416636939)) (node (node (lf 11476967587) (lf 1116991671688314932) (lf 11476967587) (lf 11476967587)) (node (lf 1728595) (lf 8560262135479863541828) (lf 1728595) (lf 1728595)) (lf 3260675) (lf 1116976278525526040))) (node (node (node (lf 1409392645) (lf 123156845821996) (lf 1409392645) (lf 1409392645)) (node (lf 12148170899) (lf 1008918473160212556) (lf 12148170899) (lf 12148170899)) (lf 69825498701855) (lf 3473789)) (node (node (lf 1140957193) (lf 16107044970) (lf 1140957193) (lf 1140957193)) (node (lf 4362575921) (lf 9150666047623862812768) (lf 4362575921) (lf 4362575921)) (lf 8121098345) (lf 918833289358835764)) (node (node (lf 5972959257) (lf 1080958477025542188) (lf 5972959257) (lf 5972959257)) (node (lf 12249124497688531386380) (lf 8781587004781436207116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 679987) (lf 94568200896536)) (node (node (lf 56628540203047) (lf 918834387998048310) (lf 56628540203047) (lf 56628540203047)) (lf 121510599237781) (lf 3457325) (lf 6715389547731715719196))) (node (node (node (lf 1122439) (lf 12080627764) (lf 1122439) (lf 1122439)) (node (lf 4228309031) (lf 1117004865827848268) (lf 4228309031) (lf 4228309031)) (lf 1859683) (lf 954846692946640920)) (node (node (lf 14161240211) (lf 7527091331768779194412) (lf 14161240211) (lf 14161240211)) (node (lf 8338874188302428700867) (lf 1071953476190060592) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7315742765) (lf 1116992772206690358)) (node (node (lf 1286173) (lf 864790092957876276) (lf 1286173) (lf 1286173)) (node (lf 8707854107422429315212) (lf 7674737328758622568468) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800631) (lf 774702707247513624)) (node (node (lf 90673421238059478307651620) (lf 9150593966940080570422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14967005335) (lf 3490125) (lf 9150395794262824747036))) (node (node (node (lf 1400971) (lf 12885770304) (lf 1400971) (lf 1400971)) (node (lf 8120623129) (lf 1035944469642133588) (lf 8120623129) (lf 8120623129)) (lf 15906414757) (lf 12080021515)) (node (node (lf 117108525703317) (lf 7822338316140471222316) (lf 117108525703317) (lf 117108525703317)) (node (lf 5973270597) (lf 7969669054559328321544) (lf 5973270597) (lf 5973270597)) (lf 132507192058063) (lf 116554273030155)) (node (node (lf 6375612447) (lf 1008905279020679220) (lf 6375612447) (lf 6375612447)) (node (lf 16040845519) (lf 8560226081394077073430) (lf 16040845519) (lf 16040845519)) (lf 136905708339416) (lf 864774699795087384)) (node (node (lf 4228243495) (lf 954868680159297600) (lf 4228243495) (lf 4228243495)) (lf 5973385241) (lf 3490145) (lf 8265096193911231774748)))) (node (node (node (node (lf 1138823) (lf 1080949679992946716) (lf 1138823) (lf 1138823)) (node (lf 132503030833297) (lf 9150620994035402981440) (lf 132503030833297) (lf 132503030833297)) (lf 12765696389844703002650) (lf 3375481)) (node (node (lf 1433745) (lf 868442) (lf 1433745) (lf 1433745)) (node (lf 11732417495893667069982) (lf 136347495776346) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 131407143297191) (lf 918828891312324652)) (node (node (lf 12282175639) (lf 94566456442924) (lf 12282175639) (lf 12282175639)) (node (lf 12101532535098593280008) (lf 8560262102494514708488) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 1085498367919390896) (lf 136347495776263)) (node (node (lf 12013854883) (lf 1116991672091082804) (lf 12013854883) (lf 12013854883)) (node (lf 6107586579) (lf 8560226107782356140102) (lf 6107586579) (lf 6107586579)) (lf 3178761) (lf 94568469331996))) (node (node (node (lf 11074084997) (lf 136350985551916) (lf 11074084997) (lf 11074084997)) (node (lf 1466531) (lf 1117004865827717196) (lf 1466531) (lf 1466531)) (lf 53332689952801) (lf 3383707)) (node (node (lf 5436088337) (lf 16107159664) (lf 5436088337) (lf 5436088337)) (node (lf 1581246) (lf 1117019159479009382) (lf 1581246) (lf 1581246)) (lf 16712081641) (lf 1008905281637974068)) (node (node (lf 119307280490633) (lf 7822239241346715402292) (lf 119307280490633) (lf 119307280490633)) (node (lf 121510062301387) (lf 675621310113693716) (lf 121510062301387) (lf 121510062301387)) (lf 2023603) (lf 112160387203096)) (node (node (lf 127005875364007) (lf 954863183674900534) (lf 127005875364007) (lf 127005875364007)) (lf 990910679573217428) (lf 3473717) (lf 8264916049926136627228))) (node (node (node (lf 9739988966106397196292) (lf 12214550582) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105015642742935) (lf 1117004866230616140) (lf 105015642742935) (lf 105015642742935)) (lf 1892579) (lf 1080947482513244184)) (node (node (lf 46731190542357) (lf 819749697295401004) (lf 46731190542357) (lf 46731190542357)) (node (lf 13758931139) (lf 5534689829625983565832) (lf 13758931139) (lf 13758931139)) (lf 1974509) (lf 112159246467148)) (node (node (lf 33537050976269) (lf 8486421107193269551156) (lf 33537050976269) (lf 33537050976269)) (node (lf 6375989323) (lf 8781650059574266019860) (lf 6375989323) (lf 6375989323)) (lf 16712130743) (lf 8855247886883911794712)) (node (node (lf 97318390292621) (lf 1080963973644107830) (lf 97318390292621) (lf 97318390292621)) (lf 16577519767) (lf 3473749) (lf 9150404801462079504412))) (node (node (node (lf 42334217674757) (lf 13690945612) (lf 42334217674757) (lf 42334217674757)) (node (lf 8120705049) (lf 1080980466318524500) (lf 8120705049) (lf 8120705049)) (lf 129757540286628) (lf 12886007872)) (node (node (lf 99516339626117) (lf 918828889097732140) (lf 99516339626117) (lf 99516339626117)) (node (lf 7047094343) (lf 891787497707929608) (lf 7047094343) (lf 7047094343)) (lf 1080995317645164718) (lf 116556688949259)) (node (node (lf 10671579287) (lf 1116991671688183860) (lf 10671579287) (lf 10671579287)) (node (lf 62128917192781) (lf 8560145025396877279270) (lf 62128917192781) (lf 62128917192781)) (lf 1007725) (lf 9150503878454858579992)) (node (node (lf 12819243183) (lf 8855392024062220468288) (lf 12819243183) (lf 12819243183)) (lf 66526963769369) (lf 3359083) (lf 954848891365916700)))) (node (node (node (node (lf 1204363) (lf 1080949680932519964) (lf 1204363) (lf 1204363)) (node (lf 1080961229026328720) (lf 105561572851776) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15101305037) (lf 3473785)) (node (node (lf 1695883) (lf 15033253984) (lf 1695883) (lf 1695883)) (node (lf 106115691372719) (lf 136347898544218) (lf 106115691372719) (lf 106115691372719)) (lf 8781695141208057757862) (lf 1008900883859898412)) (node (node (lf 1253401) (lf 9150593961442522431532) (lf 1253401) (lf 1253401)) (node (lf 58829979639883) (lf 7305604284502109274124) (lf 58829979639883) (lf 58829979639883)) (lf 958563) (lf 8456585227)) (node (node (lf 99517413499043) (lf 864791192469504054) (lf 99517413499043) (lf 99517413499043)) (node (lf 1728707) (lf 8560226109981379395658) (lf 1728707) (lf 1728707)) (lf 3162391) (lf 112160655638556))) (node (node (node (lf 13221601413) (lf 112162266251316) (lf 13221601413) (lf 13221601413)) (node (lf 4094074901) (lf 8855446073854818779212) (lf 4094074901) (lf 4094074901)) (lf 1585320401054597152) (lf 3506559)) (node (node (lf 11879456905) (lf 7822230229749414133804) (lf 11879456905) (lf 11879456905)) (node (lf 13624713411) (lf 1117024657037197418) (lf 13624713411) (lf 13624713411)) (lf 109412288176133265261609034) (lf 98965375500340)) (node (node (lf 972861642219094152) (lf 7527136372163099492404) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 112713566560397) (lf 891794094777696276) (lf 112713566560397) (lf 112713566560397)) (lf 135255098540210) (lf 126454038577176)) (node (node (lf 1400875) (lf 1008906378532306998) (lf 1400875) (lf 1400875)) (lf 14967054547) (lf 3162439) (lf 774704906270769180))) (node (node (node (lf 83572078723204) (lf 131953610063926) (lf 83572078723204) (lf 83572078723204)) (node (lf 1107986125593821334) (lf 1080980466318393428) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15504007331) (lf 85767946993675)) (node (node (lf 86321931657363) (lf 7822284272944942678060) (lf 86321931657363) (lf 86321931657363)) (node (lf 13758931077) (lf 7674512142180183867400) (lf 13758931077) (lf 13758931077)) (lf 1941677) (lf 112159246598220)) (node (node (lf 121506572230805) (lf 918833288486420532) (lf 121506572230805) (lf 121506572230805)) (node (lf 14027448519) (lf 936831191234117654) (lf 14027448519) (lf 14027448519)) (lf 2039929) (lf 819738702179123224)) (node (node (lf 130303739076749) (lf 7822338327135587500096) (lf 130303739076749) (lf 130303739076749)) (lf 1108004269683425430) (lf 3440987) (lf 8265006121918684200988))) (node (node (node (lf 95118293049477) (lf 131955086458956) (lf 95118293049477) (lf 95118293049477)) (node (lf 12752142506) (lf 1080980467258097748) (lf 12752142506) (lf 12752142506)) (lf 61029808365639) (lf 15033491552)) (node (node (lf 6641530511650192507012) (lf 954857685043019820) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7047012361) (lf 1071931485487104008) (lf 7047012361) (lf 7047012361)) (lf 62129722499121) (lf 9329000538)) (node (node (lf 14966579351) (lf 8855446060660679245876) (lf 14966579351) (lf 14966579351)) (node (lf 132506252353741) (lf 8560226095687728234544) (lf 132506252353741) (lf 132506252353741)) (lf 1941725) (lf 1008889885857890328)) (node (node (lf 16040452267) (lf 1035933474257322048) (lf 16040452267) (lf 16040452267)) (lf 14564368537) (lf 3506539) (lf 1080949679992815644)))) (node (node (node (node (lf 1597587) (lf 105564659515436) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 8486457149184428113996) (lf 3691421747) (lf 3691421747)) (lf 14832738461) (lf 3375485)) (node (node (lf 1433759) (lf 15435907174) (lf 1433759) (lf 1433759)) (node (lf 864796144030826654) (lf 1035951068054077536) (lf 864796144030826654) (lf 864796144030826654)) (lf 1908841) (lf 94567060717612)) (node (node (lf 5972893719) (lf 1080958476085968940) (lf 5972893719) (lf 5972893719)) (node (lf 112163810721930) (lf 8560181039900245147660) (lf 112163810721930) (lf 112163810721930)) (lf 974931) (lf 136348771008632)) (node (node (lf 12148121765) (lf 8486421108292781178934) (lf 12148121765) (lf 12148121765)) (node (lf 102762974708232082422267924) (lf 8781650092559614853200) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3522845) (lf 131951865233436))) (node (node (node (lf 73735) (lf 126455917625396) (lf 73735) (lf 73735)) (node (lf 12148162724) (lf 8855473095452583051340) (lf 12148162724) (lf 12148162724)) (lf 123709958095064) (lf 810731504870522904)) (node (node (lf 10403094675) (lf 8855247897879028072492) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 792710508083281932) (lf 14161600707) (lf 14161600707)) (lf 109412288176132714901618730) (lf 1116991672963498036)) (node (node (lf 10404098780955983101962) (lf 8486367063997741006900) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8707854109071898132676) (lf 7305703368091958116372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523817079) (lf 10201579544)) (node (node (lf 783720904639398026) (lf 1116992771199811638) (lf 783720904639398026) (lf 783720904639398026)) (lf 16577716441) (lf 3375437) (lf 8264952078723155656732))) (node (node (node (lf 352267) (lf 116561118134336) (lf 352267) (lf 352267)) (node (lf 3691421721) (lf 1008922871877861460) (lf 3691421721) (lf 3691421721)) (lf 15235326117) (lf 85770362912779)) (node (node (lf 117108525670547) (lf 864785693569187884) (lf 117108525670547) (lf 117108525670547)) (node (lf 15503777987) (lf 7010438362724686807048) (lf 15503777987) (lf 15503777987)) (lf 69826572574827) (lf 1080976070084001868)) (node (node (lf 120956816408716) (lf 954862084163272756) (lf 120956816408716) (lf 120956816408716)) (node (lf 14966972619) (lf 8560036930209727168534) (lf 14966972619) (lf 14966972619)) (lf 136905775456473) (lf 7822284261949826400280)) (node (node (lf 1062944631225090188) (lf 918839884214009920) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510288981) (lf 3375457) (lf 9150449837458353291292))) (node (node (node (lf 7526974222789667537028) (lf 123159530176596) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362575925) (lf 1080987063388209242) (lf 4362575925) (lf 4362575925)) (lf 128108608643271) (lf 16107233392)) (node (node (lf 7822230220957683957892) (lf 8855392013067104190508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7047159877) (lf 7674728314962298044424) (lf 7047159877) (lf 7047159877)) (lf 13577312604388730732592) (lf 136348770959450)) (node (node (lf 53330676293657) (lf 8855473082258443518004) (lf 53330676293657) (lf 53330676293657)) (node (lf 1008921229322190992) (lf 7674755369545411149892) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 14093884496544902529118) (lf 1008889886529028120)) (node (node (lf 1450033) (lf 105561572720704) (lf 1450033) (lf 1450033)) (lf 136904298930389) (lf 3457393) (lf 1008892085552283676))))))
set_option maxRecDepth 524288 in
private def p23222 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x324e01b807e99230c7419082b717a9323e20c8162991b00ac03f4c8b8122023c2764c89816e321e01883d88b2b114401143c1822a0f0409d42c1816e016215fc41d0af1079616082bf0a6d017e02f81e50b29321615d82da99070d5c1714c8187220eb263fc52b0ac50d961b282e298fb088411f4c7b883e31aa63cc04902ea029263bc177022931d600383d898e700b41ec4c7183e2084a283c5070af131be051837e82b7056c2bc4c6d883615e2631c29f045209f2630c295014931060f7817918c130f607c8101018208fa616c4d10af1305601e82da97cb05d40248c408a0b14142bc4ba7856a0b6a317c365179518ae0ba8629817a045215dc2bb057214da0ebc1d70af1189e61d857e8c47182c310c5e70861186e2e3860a8c2b0e24165839a80a300bc02842598aaa094a128c2510a5e09622c1c5690b0511fe026847e8c1315a461e4601893e2f9225fc04d18c512f62b48c2c897715a460a4487860e121a027c03f009d12e62b584be896f15ac25d44118ad612f2206c56b09710b762b584b6835315b4208413f8ada1032081c05d027d010e02181a8808b011416e40418082040a082c041020917ae1b78ba6847714f411d439f8a760e7a1d1c53b07450e8629d83a0873b14ec1ce457f8ad215fa209c56d0825103e2b6840e873714ec1cd45818ad216022c2c5690b0917a630a86088b8318542f545918c4616422dac6230b811676311859c810f186c04345b18b6a16c22d4c5b50b51167e2da859e8bcf17a42f345db8bd2176a2e8c5e90ba1171e2f485c68b7b17a42de45f58c0217d22f6c6010bd9171630085c48b7718042dd45ef8c5e17ba2bac62b0ae9182e31485748b2318842ba45878c4e15d2294c60b0a51000e2c38002815702ac01f8590989b012c62641918a9a06425fcc06717f1021603180848103018c04041b1809606c218dc06906350c7e034831e8367012c0d941b5809606d20dfc067037d0b8e02682e2822b012408a4059808e016203fc06300fd01f6031807c8107018c0414bb180ca2ec20a2c065028915862a58560988307f46204c6b89aa15e22c8c591009d1696008801f05c5162600185890b492f460178bd0847308e44224c699172243413588d880a700c40294c6783ee13c2205c40b0c093196058802b07b1318e05d83570149318605d835901490156009800b00a90c76034831c98bf083c052432180d20c822c9c4a90a25021e2c980868c0f188c303852898bb07c42784c5b806a074462cc187034916560438595027d315e0f8850a8b2316440c04c55807206140d24c53811a084a617c04b185d31462558562989f14fc61cc42517e51c8e03180b303a630e22eec5dd019a03443f445dd8ee6034c39145898bba1622626c1ed0361312e2ba86110c461882624c28b055d16362c685d0985f07b46174c478c62175631185d48c27185430945cb8c46172a622c0e50481187e30f85748c5b18bc3168c20988707fc1594c4186b6029261fc36708592ef601680568c1b00bc02b45918b4618342c846058a5215d45de86048b0730ec2c14c3d8a72308461dc575177a18b2312c6250ae930e601a807c8b7318342dc4c31805e2f22506c02f07b118762718a0c8b2f186c2cb45f9809e021c618858e8b3717e42cd45b7859211ba028c04700a1166630d85b68b2b166430e8594815b02b461bc181010e30c42d04bdd80d22f7261ac1f904ad30ce31885f18c4617c2618c61b0b2530be0c281b08bff012c0fc81850365162e2c585fe985b14fc2c08bb5976a1572615c00d00420692614c03117912fce1f58371094e2fca0c8c3f50ac9063e0c781910a6d16362c68618984f05ec2194c25821e095a611c541094a1572610c53f180d307e26085788b57188c2d54c1d81ca302e1108240886b15d421a8c0b0c41306e2a7856498332f7c0114c178a9a0ff42b24c158a8e160a609c0e51823088c1204c0f886230362e58c0b8c461782604c39107ee107407383ae980f15a42c14c05844603b412046098c1214a22e6c6150b99300e2a58562980317242e9c62f0ba52ffe2e9862f0c1d1586256856097fb09e413d822f037d16b630a85ac97f7084410480a497f307cc0df4bf788361354169833e97eb15a42bf84f90c5a18bc2fd4bf38aba0e1621886130c2a178a1bec37d01220e125f8c4690aee0eb25f7c009003e0b6a5f6c189030e09f25f5c27904fa019c0c381f5037d015e023805697d301a41ae82bd06412f9e05e80f697cb2f9458582ef160d2f962438b0d05e62c122d9c61b0b65121e18282ed161111fe171847f090e14da5f1c223047d2f8604b809d00452f7e0c4818b0a6d2f761af832097b714ac29883d497b3152c2b34bd7817a03e25eac41706912f4e26c857897a3011c05b805487b3011c02a43d387b214b41e94bcf887215e25e6c359070602342164bcb809a0ad41714bc9808e02e402a4053808e02e40294bc7872e0e6429a823f178b068c0cd80229787107c2bc4bc18ada0c54262840d177f15d42e98bbd8c5e187a5ddc56d098a0c5425d41c78ada13340e385a78aea169c30086269773105c2bc4bb78ada0c542094bb58c1e2ece317862c9763031c0a24baf87260e540114bab97562eb626388a6975720b40cf88429753132c10184fe974f13241924ba584ca215a2aec5390ab92e8e1b683711471) (q (ReplayFast.packedGroup 6 0x8a41294ded988613fa6f5c5c70c0506d60f681b49bd314cc24c4de78a6a095a6f2c22304f1020e05a80828087060c0214de386ce37860bc842c9bbf00e407f4ddd91fa132c5374ddb850e0a244604dd98176110a6ebc2f116f937562a98d9b889e124a300cd9b0c01368613e81cd17d5121e6cd8b0d090e2c3a6cdcda11b3532360588c8c9ba714dc15d845788ae008a5dac53f176a15fa3adc75b0ea209843c64485890a0d925fcc18d17f137461af842c9b3b10646ce44eb82ea0a7a274c4e9014613aa6e7c52b0a62063c0f681b29b9b00dc03e4dcb84fe087c3024dc9883e058a6e3c41b076537161c4839a9b87184466fc38919bd345e68b84369b8310ec2bc4dbf834a11ba321c049009a190c1e9404182da01025becb7d05fa0c0c5c74b7d96f20c245be425b8aaa096a6dec4691b7714c41d94db9883636de1c883b29b6b01340258551093136361778d8c9b67347427c4db18aa20f6a6d7c44f08d136b6270847a9b57013402485310a560f6a6d4c4e1051a34826d3c5351b4b14bc1ed458d8b1a0e6a179c2f305fe2bf25c8cb9116f60c2c5be4b9186020c0c5c84da385d60bdc17a8b869b430bd417882f717312f2e2aa8bca9b3f2c241738b029b3b134c2bc4d9b9b360c1c1848b909b372e2c1858b8e9b1b0ba457f4d85889e11aa66ac5310a560f5a24dc4b1089e11ba24bc49b0a56125a625c391083633525a1c4a90aa23622597c53f0afd2b5626c807b06912b4e2638c4a95a30324098412182421942567c4cf08d1193e026864f05e20bf45a1464f809a011c56a82e515a50466024804702310486090864f0ced19462a685628c9f12bc1b8867e8c97153c6c746218a9a048e026804907220f5a090c62119c9047e08f8ad88233048c08c812102362b3a08cc0490246011c56c811915a1048e0928123023a2cba321c09d013210b2310c6210a9a158c04e808b0c863632322c4e1173d1886322862107ba0ff432586510a8a10c42ef8bb30afe1384257864e8c8b36143104643895e0e0a310c3fd07ba192c3288d990c861914157828b0c411916321864b0ca20f74322828d0c4312ec31086369b33153c2b14653839a084a31cc6530c71365e10681a49b2b135c0cf8d9399d208fa6c8c66b0c76097c3324d8f8096012411082569b1b01240238d8d15ca046c5784d8d824a04745ab4d8b89ae11c26c4c04d0096361e22784989b0b12ac33c4d83845209e26c0c0fd01ee10741d640578062015a6bfcbe105c535f6048808f09e130de0b282a5186d35ee2d081809af3063c0d84d7780fa2f0c0404d75872e0b1429b46a98182002c11280f68cab09a4422464785b200e4237463f8bea176231cc6390c8e034c31f46538d52194c06886548d53033c06686a89ae715042ae4d71899a0c926b7c3911adb155429b4d6b8832110210dc4c3084a086c291851f05ba35a6619857e84371094261821b027d359e29f855c9acb0a246b24ceb88d611a401e8cea9acb13340388d638b0e17141954d618aaa0f426afc22701c2090a09fc425027d17ae30d85ea9abb137422482dc9ab700dc0424d5980c6019c26b819f03bd100e201856496e3092c5b84d578a9211243024d5586da13e26a9c2170565354668b84329a9f0fe46724d4d81920e826a5c533047d34f60318067041a34f22cfc41507e6331a0a9c5750b3e054a6a4c315027d351e1f18d4587120e726a1c4af0acd35062c38d3f8b1613e269ec4d303b934ee657840c9a7330ec2c04d378b0e162c27e466d8cda09843344d3597a20aca699c383068934c6212840e9a5f018c032841902bd34b604b8089070532d665a86249a57339c1cd4d2983e606340d94d2783da348a5e5c10f07220eb41ea83d706c62f2a692c569098e138c2c886311a41348e0c281b2839f02cc0e780809a4315142c0462d8c5a183a68fc4fb1a3b162c30b4d1b8b9a17ca68cc03901f9345e2f3860a9a2b00f40114d1388aa33de2a9853680eb01d40ee40558146024402a81b286bb0d7467b4d11881a343e14581b704ed086e2ed86370bb217d426f82dd0a3a15fa0eac1d50166020210ac21b011e0852686c291045209da66cc41f19b1342e31884490c0d341e68382b29a130dc45fa4cf3882a33ca683cc410889341620c8cf49a0710cc680c5e70c6d33fe20c843e99fb14bc1204ca7882a0eb2080c54f194d03ee080800901f533ee26f858099f307d414f4cf7857a0b8a67ac4d70af133ce222843f056631041574cf1899e144a677c5870b1613fa676c0b5010133ae15b82da99d314cc2374ce78ba2182a672c54d0ac9338e212843299c3088c13e4cdf8b960e6a660c4c3198133760cf824299b7088c1214cd980f6058a66bc19f0489335616983b2896f187c2f784b699a7043c668c55507b5333e2aa8254999b0e441d84ccb8b0e17d42084cc98a6211ac234803d05720b6a663c391075d3316169846e9987155408782549983137c25b4cbf8bc210c265ec555021e0fdc1ea4cbb88a6008a65cc425035132de2eb8cb58b9a0e72659c19f17c532c607883b28b2b114c2ca4caf8bde187a656c3e1073a03240b14c5f840e317a655c4cf0af132a610682b2994f12bc2b14ca5841a0ac2651cc4b0ab932861118276993f08342874c9d830e06fa64dc6130be532662ae839b093e0b242344c978712104a64ac0090349) (ReplayFast.packedGroup 6 0x286650c89648297325c0a5839c92ff25bc10d898e901f0a2c404c13d04f11ff6255844f0fb91fee44784251c96176c31b8b39113d1f9654682a3169d11ee2558dae873f0dc468b414f977e392a07dc5790666105c0a7836106aa38040db8311167603ec1cf853d0ff611ec5a084b78a7a170410d84b7050e1f922e0ce5514d2295c2a284b9084a35a223dcb3b036e11ec24f897e88f714f42b588091cae11ec6608caf0be617dc2fa82870bb618d43fe87f1192e34842248545071204f414585e9043a09e223dce5714fe2a6c40083890892151425c80d30be617342e083a1073a0b9c23d48099012130c66084df167d202663f8809101e1fda63fc0d311222d3e72583890bae173450547fb8a7a35d45a787fb12fd2d3e29e8a9f1552201422484c31c211fee24f88af09861fec1c48b4f101a137459f8d5c969f130c29e856b050e034c5a6c60b0ba2282a3fdc53d0ff62a2c1438b358892332a1cfc1b7108e25fc24f839f166925fe63f8468873f14ec593856b12fe25cc4bb87bf12ce112425c84c31c160e242f985f70be217342e085db0bfa36b420984f905da052c172839e92ff2c9c4bf84c319822cfe2f885fd167b0dc427c497f92da203c4bf40fb967a2cfc07d8a6f14be29547288a6681f7225c07d84251c960e242eb85db0b9a18dc5a68b39100e034c5054b4d8546282a07dca8d0fea2a14069837109c22d3460b80fa967f2a444098aa514e6034c1c48e2d07be0e742e585e1086e05ec60b8788967b25d44c2898912be25ac4be84251c96311c59c4b3b8956300a59cc54509c215fa59ac9591433258410d895a94170f7c1ce480f9c9618fc25c44f589ea29ba3f0c2831275053e7008579082e0ce4197814e8fbb152c24947d794261384505414f86420adc162846909562cec19082b7058a2fa42378195039a053c046861c8d7b0a1c13f87dc8c3b33941fe8b3e89eb138453342a3901e034c537414f8642007c00680ff036e0c4427a814f0a7a0a8c30e87d7195e226230ec53d15522a7c2ee8e30854701a40dc8321002a029400683d9056e1af45f48311054510be434825d10ad0a8e29e81b7054610bc3cf821b195e09fc3ea442f8a7a0a1c657888501a62cd430e842e854714f40db85dd0fc2286413487a30e7e396415147e1896e29da2eec28704fe1f820a7c56b036e0c440a7893d12ee1efc4ad82830a76382a0a7c321001a007c07f86bd036e0c440a78843043620ea27ac321003e003407f86bd09ea394a27bc54d0a6d13d635e88970a7a1f6c19082b7058a0b0c5f48311169e17744538b390ad22cf427a85750c1616c42ed823b0a4e087410f813f0a6e153c4dd44f589ee13d45a64b399c5a285c409817d167139660ba8130969f0c8400683d907fa04ea59dc321056e0b1471d82b2885f2cec5a7842f16991fae3f287ef04361faa5a0ca6116821f9a72bc4df09c62a6a72ac4df09c629a26baca770fde2d0614384b68e4b034c0688724967f0b0c00f854d07b635d41148114964f137c271897e829f26343e489651306130c29d844909ba0dc46658b27029e2d3259ecb3d16820b9459f4e53930a26244be896b12ea39462708e4d884a0dc45cf4e0183722fa46528e0101420dcc1b08579082e0ccc287850b039a12bc7264e4f9c7a280c50a89ed142e2ffc4fc4e4d88de14c429986018a5618041ed83d1028a101c13c810f053d392e1c4813e97ff0e2409f83e117fe359a724c0230462391e1cc85368c030f6c1e88109080d121e30084869c870e247218c969c8b04fc721cc01073539061cc811119a1380619082c5056e38ec19082b7058a11a423781d11c7e0cbc7004e3f8a0a0d2259bc52f04f12cd6069817d166e2cd41728b389c7b09ac454448386420adc16284831c7707342374e3997fe308a2efc5d30bbd120e19082b7058a0b0c241832f0a0a11a2241c2750a1e120c2894ca5841a38e419082c3058a15e4197850f0a26329413884838a6e120c6334e3986e638de1b0850e9c6b087c6ab46c784d609743634e1d9c3a12e225bc4c3195e12dc719c4dd14d92cce4f98caf13dd12e622484e3097128665048a1114321f841b884dd166538c626184dd096d12ce259857e9c5f061c2374e2d86e22ae2715c4df097938a612e89c29c4f1f1414189429c4b18d42c04e238f920a0c4a34e2185ae387e0d0846e995f15a46574e1d8bd217ca70dc5390a76258a70cc4e11a411f5e143827f0fad385e5518e1584d6280a709c261138538461438cca9c1f12842708bb4999715ac6654e0d87ba159a705c4c30b0e17d46608d5d130538260be8d169c0f15a42c886111acd32be66084c3195d1f6e143827f0fb538161308e0384da1caa3e1c7c305062502599c0d316992cc60fb850c8547034c0be8b3105462cca700c50f0a2607dc25484f09bff17bc66041538a760a1c06981528d7b07dc27646a58a7e150c49a46a38d4a1af413286a29bfb359c6fdc265126912de2b584b69baf15a42b589888783263c4c589870ad232bc660416982ee0f0202fc16900bd36b62a28dac97970fdc5e54da386d2375a6c6c2f71b192e466d18b908437137c10d465584de19526fcc1731ba1190e2cf864295ab107c56a4d5d898635726fbc28d0975373e2408dce8c430fd43104df58a46104a6f9c28b056137c61b784308e0715a42b687029bdf))) (q (ReplayFast.packedGroup 6 0x120e5f4827704f614d411881d702890cc612e89b2865b2fa400f8e410642028c14f4275828a318a0ebc1d702e205d46d2827c83af09dc13d852f02de0f6a0a9c9a9051a296a063c229053a09da03ac20d03b6077419c81d680bb317c02e81fd0a1d017662f8075014900a65e18bb900522fa4063832d06aa0cc419082c508de30c40a9805d00b62c5458b82eb1591054e197832d06620d5419082c508d238fc3668382818f031c5f480290dea15e2063cbe9037606e4014831104e61b1c2418579067236bc35584b70cb6031c358827304ea06dc0a9867b0caf113c300c5510a6d031e16180c717c20c8225bc1b70ffa19ec3008153096d180638387170e1a1fec37541538a7a1c0c02e805b0c02130c26e81531656196432b84250cbd1ac637686e90dce086c37746ab8d561ad435886b904361b0225bc6e9096e1bba300c71d10121bea241c27517d206e465285790666120c05083611762143c28581cd095e180423746f580ba016c19c8333162e2c641728b148cb71c1c37a87170cb61bac38880d3167d1b3604686cc942b0d541c149b180d22ebc1d683af056e264e06f80229317098442a497f8ea2099c49a493f86420d541a447db81420a7a3e1c7db0f851b360a28091003e0c82363c009001a051405083208d87106c16a8cb08d471a8c36386cd04c21b0a497c54d182e2fa460d83d107a60e5c1cc83210142045240bc56b0a76189466585ad0b9a111c72e48079c7a28523fbc63716711fce135886c8ebf09ac136875e8fd709ac13089928fd309b413587668ecb09b413587648fcf09ac4ff45c1943609a43c64015802a17023f0c397004500a65e180288f83262c4bf89788f47151c14685808de324e4132892e8b93394c49e45c1813a0c822d5c2c5064116261c4841f1c96175c2e68cac8a3315341e843c186d211020c1c56b0892151470e40fb81f6145c28c84110c7e104a07dc61f1996174c6fa402997d206dc18881b91c0203ec6d7802903062ee41c682870fce1fa21c6c9591432257a0c1c38d0782060c2c48bb9050e16ac66085f30c2617041c483e51b5917063f883e1196e359c3f9849f0aa2366a2d5c2870f45162614388130fea15c45dc87fe8ae30e241f08e4b1b5a175a0c1c3c11cbe2ee40c144a18f820a0c49f41e78fc21ef20c1c5710942330429f85f30c2617342c4844f03060e240f3418392ce0f840c14589998217cc30985890436382c4b9458992ce25a41f08cb6894315cc4b887c912f60e241f0814b0822147425387ea87830f0414388111aea2ee440143c1930e25fc5dc8978871b0e341e08287102e1fdc1c483e51b5a175c7258bb910010f065dc8e6e871b262c1438814805306e470080fb036e0c441e0853d00520e3425085890ad6130c657861f1996296c2e98523082604f41358261166638444da458994e629546278bb914bd12865388caf14f10e366d78be9062229dc53a838d177229821f4c3fb07a10e3629f8a5714de06dc2e0842507d60e34308860f0baa2ecc65c8c07027a0a2c6c1826113610e366b3849f04c237544d84029878214f40dc8e0101f636bc0dd81b7062238945a080290ad6130c2c88625199618442e684470a3a148c0f3c3e5193100a65f4831111562ee40144043821e0f4a014c53f00520f94021838903ce0e740698c390ffd079e1f285d10c32060e2538d6680870f9422787f501a6129c6b386110b9615441ce849d070e14dc11481b0805300a41c4804303060e7406987ff100e109470741838b9217442e986191c9632dc54c404387ba0f841f440298a7e1bc43fa8a7d150a034c1f084e10942399465b86110c2e16ac2e585ed073a0e8c291852707160e3423e823b03ce091c0c180430052162272cc26b142d32de2508d72968336bc5f48311168222bc5dc8cb701a6200473687f6996f14f465b8e5907120f941ce85c90ba2174c30c8e4b1ace127c1308dd5138939662278a7f07c2396c30885ab0b960e741d185271cb1396e6b3849f04c237544de4cb791220e247058a9b07c232dc7254b4196822ee45504e258a7a06dc1888e251ce615ac2618caf0c4a332c40c85ad0b9a111c291852501a6396a739cabb151e20441c480d31cea0e742e485d31c9639ca73ac3df1ce72ee45514e698a6214ac1e84e2586222af4549881501a62d3c5dc8aa69c17151427184b9101217d41458e2490130e242b584490a8a12e42f985f70bd2176c10e8809192d0f0670080fb036e0c4470d83c112be2594657896087830c440db8e0101f6386c1e08dd71cd22ee47054e71894e1572705ce6f098632bc70585910c4a332c4bd844f0c22173428e852307c23262737c98d12ee25b4736c3e1084a392c1c485d70baa184c2e685e11ace0e6c735c2fb086139a618881b71c360f0472fcbb91cbd399e309849f1acd399627084a10979398e12a8e6182de03140a24e5f931214fc4b58985187225d21e0c98b130e130c1e04e599cb208ea72ec5251cb708ec1d08e59832a16da0a5c3890be617dc2e685db0295394e13289309ca30a1c13f87de9c631f1c14189448e4b1c941ce4e118522360a6d7c36109d91fae2ae86110b9617540a547e78fd61f9a6d6c5cd046e0e726bac7f9043620621f4c3e90efe09841e9810f138535a655d8a8f18ff15a40a74b4195722a341518ab7167f392c1c483e1196d) (q (ReplayFast.packedGroup 6 0x181e4a3826f0ea116360a5853b17d20c442c686e906420c7c1b98361092e15e4285841f093e181c33d87ad0f6a200c14283df0fb91eb629d87ad09661ebc14283e50fb91eb629d87f10f5a0f8414287dc8cf71ef43e38bff0f7d181e2b5853b0f6e1f2440c8805050a2b4a25cc449071215ac29d85d50be2181c64b867b0971197e2b5853b096631a414284c70b0e09ac2fa8b888cb318dc5c2458d8b1a083432c8d61063916362b5853b17d20c442c6865f1402283c503827f1ac20c7451c835506c2131424b861f16562a72507c53b17d20c446b0831d063e0d541b082b7092e2c541c48e4b084a176c31b8b85141e290413f8bc0970b138c2a2857e962b2a2451784e305960dac5c24a01962a2fa41888d61063a0c7c1aa8361058a125c675849f1aea13141f28d6704d6184462b8a009aeb09ac4ed4b1597d20c441f084b31ac20c7418f835506c20b1424b8ceb093e359c30885f1162a13141358b898e0e27da58ac26b13b1197e2c68be90622358418e831f06aa0d8416282b7092e33ac24f865f12de25e44aa8b15084a0b2c5c4465f907a0f845ff8d67129625a430884c518ad16362b5858d1ac2197c5278a1b152e2aac26282cb07be09fc6a1c3891665197e6b0856b0cbe282451d8a8304fe13141c483e51a85197e6b0865f0fcd35865e180288cbf0e241f0856b0622197c2628d4305960dac2e1cdad0b860c926a1c2cb166516360a58be90f9225c44c7897b07120f845e1831d12ae0d541b0849713060b2c2c68c22969f0984466452984c2232a259c3890a7e15ac29d8e4b084a2cfc24185db046a18dc259852892fb098446944838a76392c2b88bbe843b0a2c10e827682972fa4188814b09061ba4190831f06e60d8424b871d177222ac4be80d3169e225c59f888e92fb25ac4c3897512fa0f7c71c8e4a969f2a3c5a78aa29a57028c01081be969b0ddc18e497392122cfc4894483828e00a4241467b836e35820a5c14b050e034c2b581470a762fa41888d2b005225cc5dc867b0dd215e4190832f06c2125c38e8b4d1a86131c30f85ef0e0e2a245a78a9c9a87245c5a7890c969b15ac29d8a9712522aac1c484c716991ad609e827a8cf72ee414380d317d20c44374857906420cbc1b084970a16127c33d86b5104e2cfc412467b850e15ac29d8831098e189433d8613036e09846868da5139925ce0a389731a551ad626383e50d6934ae18f86e9028e120e18e835506370d8464f831f003e02840518275056e0b1471d86588297052c18d81470052120c2bc8ddb065e0ccc257871d08f60176405805c8907052c18d8147005234ac2b5853b17d20c4430f85ef0dd215e4190832f06c21c742414d2b898e230437484af0af20c84197898186c2142a241c497131e1c1c4c0431b863a0c7c1aa83611aea051c18e831f003e0d841aa80a1014614ec5f483111a560c741b0835506361c74718431b863a0c7c374836106aa15ac5f483110c3e0c6c2f78d4286370c7c00f8021063a0d841aa80a101460c4413a81b709061c7418d89809ac304f410e827c8297051c0a58d8300520c446cd82891ac1366e0a58d83028e00a46cd856b0a762fa431286130dd215e4190832f06c2142c24b849f1b5e0f946b34daf930636961f28d729b370c442638d6191861ba42bc8321082e0cbc1b08d611176142c2eb83e11ccd360e18e831f06aa0d846bacc9f0dd1358645c8e4b117509d60a282748297051c0a589738052079a386c70712d2392c4b941e78dd21c34190414b86222fa40a3831d014602841aa8361063e007c69581451ac2079c711849709421c1c1f2814a9ac30c7c15b82c5063a15ac29d86250c2611a4237849f1ac220d41f28dfc9ac308a46d086589a87255c3838497129d34ae0a2853b098a255c4a58497129e382c0db827584ea09ea689c2291a1a0a442a78ce797f2094a665c54f04a532ee238846b05ae32ea658c2611355315e2f887069017315c28947dd8ad2131c2c387dd093e12a4703880a98bb31742894cad82fe345a64cc53317d5318e1fe854d0acd2d062578650966b15346a146b58ad214ec2ba860b1c0e16c42e8849f073a0e8c29382c90d6a08ea599c53b1a552cae2f78706963334341488a18962f0f947034b15931e138c4c04ac986ee142a50ccbf91bdd23ee4bd84e312e523262b588e711f613143f54085806a0212459c2611331205e13088c8900b203440283e11ae5202629785628ff709844e847eb8b0e1f762fa87068e3b12bc28544978952196c24b85111baa30ba38bc261118d1c4613588e48dd3008400686e88e1b028c04882130cb11c1e22484e305b91c0e26384c511691bee05d82128deb0a2414188b28de309fc14288d68ddf087c11d46ed80e2182c375c5c706511ba616282b71b7d1b9e16d846e8d9b00d403f43318d9a258c19889f08d9b1fac37846c784d6217a360c25d138d1ae6135889a8d6b065423846b199a2358408784068d5709ac433467b8a760a1c0698ccb0a46205a18dc44f095211ac23481a1056e2f8418d465f84d6279232dc44f095211aa32cc3551c6d12de03581e0895b12b43ee4483898a2cd219ccce707450cb61b58d168633154424941d78452344a02ec36109e100a60148be900ba028419082c303ad017601480750af20cbc19c81df0342120c0cc801500d2017418c832d0045) (ReplayFast.packedGroup 6 0xb2c2f54b198ad214f447e8b19050a30ea3d7c53d123e0a143d74c5797d214f41888bbf0f5e315c30ec61d1575315e5df853d0ad2187c5d98b191ad21ff42c44b1994e21ff43fd4a67956e132c4904a459572132c4914589977e14f42b4861f0b222ecc2e985fd0ff616247258a8513f21384101837109f91fee52a838f14cd1ebe5378a8d18fe2ae211ac02900be1c3c58c8c570ae2107c52282348ae30c4418e831f0696028c01081bf1a1a1fec2ab8261135e1ebc4dd4235862215c45f484d50dd237742658909046a248a2b8c28511fa24242b889228dd3098413686e9193e274466987888dd30f8437489ae993f14f4636c4a71c0d315e014805f0e1e155c1888c57083e0d2c5ba4c578052017c3878557062215e42608b7584d627b44fc87af142d2c661888a6f151a2ae42b68483098208d41a54a45858631ac18f470f97d214f41888a5f14fa2a84489856d07120a1426586250c3e17342e98c97027a16b43878aa30a9a0f441ee83fd073a03443bf470f862229f4142853d099615b430f85d3192e04f4322ce151c22384a2d6c5310a6a0b0c5f5831f09aa11ba293c023045e374a28cc55316310d2e2938a45099a247a1a4c291055d04b61b88d3e80bf00a4096805f05a60adc18f405f97d20c4462b8349063a0c7c051834b06aa0d8401082c300be1464547405f837e14f4636852700be0a14477892112462cec1b784250c8a246a293c4c9099623ba02fc51900bd0e3e2128b3880bf15b430585c70c3e174c490870f148e2aec1b78425027e32e41938b750a3e0e3c036807100be160a1a4cc5717d20d246278a8e8693106c5f483490766032463685ad09960a1429345ad8a322482293cbe90a4e146455d45278ada14f430f85d30c4a16b426a8311027e149c11d8195066a3312636c519156d0d2620d84d50a620e4c237832101220d541a480351aed315e5518be9189f0e4428c4c33827a38424e1cd0d0522039c5fc83b30a5a37ba3e6c53f0a8627423d2c7a513f104b6096853d00520c4435589c3063a0c7c0518021037e3434130826d1342233c4e789bb0eae0dbc26482850ada182c2e3832700e230243e64bff923e313c49149c389aa31b219ac41b05a60ecc26a80150a66114c1628823064202fc050835512ba0512096ce1517fe106c09683350af104b6619832105860ecc1d6826104da270c3bf8d0d052204b45fc82509867028461983b304c209b44e1877f1c22036c0738144986714b429a8261138634341488ce697ff0c7418f80a3004206fc6868e12977f09fc14288de8e8b09b43a2415182f60542507c9c304be1dfa49ec287050a1ec23e4c28511b514661fa8518863707b42864029805224f418d84d3057d0c6e3e4831d06c20d5449e831b01420c7c00f80a304ea134c15b82c5141d2e2614287b4969b10945c24b2b943209da58ac4251bed2b4e13f828511c51b063608a06953b00cc059807c941f11bc0e6850e927b1f2424b831e917722ec140893c94030b541a4495d883601a43618023056e0d2445bc1550765208e13e827903ea06fa407cdfb128d20161b584308feb08a46b747f18a72328a3eec28b04f51f2601487bd89a231b23ddc40119e51eb6267844f095211a23b9c53f0a82290a03acaab0e0e2a72014c0750052220a374c3dd07de010c3b9458d884a175c3198cb90973203c6104497899e1ba203ac075092e13442c684b88e3b0a34692458d8b1a125e03a831d06aa0d84197c4cf0e39079e114854f0a6d01d6014831103ce133c2bc87bd065e01d419984170f761ba419080a30f7e0cdc68687ad14b229e44808a63092e29aa3d6c823098e1eb219bc337037d1efe4ac8965116e256c4ae8497898e125a3dec4cf1b051eb613087ac80eb134465280748f5b26d44d689a91356125e21287a88637134c64f41e780520c4426781e70636279c4f989e9084a125c1978d610f76235c4f584c70f51125e2678be906220c744eb835506c2131424b87a913d50c6e0f380290f5a0c6c3de832f899e0cbc2bc47bd80521eb418d84cf06221eec1358a5914f2298c53584251ac21ea426389008f77133c5f4844f0952125c2348361059e0c8218dc4cf17d20c4418e831f06aa0d843748497063609ac52c8a7914c6288c53584250f6f13143d447ad8f5a079e267831b03cd1eb6014895912b62fa41888965084a133c3db8d610dd222dc19084c706e60d843d647b7899e2fa4188831d12920d541b084c50f5b125c4ae87a98e0e30cc5c247a584ba26ea0f3c4cf03cd1bd637a87a505021eea3a8c27f050e0a143d4458d89a23582014c4cf005116262b4853b1212244c46f8e4b04fe2efa0a7c5690a7623bc51a8a2b050a053a0a5c9a71c6a290a014c14b005212e20a5c7510b1a052c18887ad0dd20c8418f837306c22f0c28587ff0fea204c408849f17fd0cde2298e2e846b14fc1c485690a760c447258bff167e16242eb849f046a0cdc2f4844708d11ebe2b4853b090624841428d688f5b16341888d61063a0d541b0850b193e127c72788408b1b16343d784b98dd20c8418f83730f5908761c4856b0a76112427185450e0e12e42f986310bd208742c047af8b1a00a62bc8029063a0d543d6c3610e3900a620f80288e1b174c2f7870c8b1b16343a8c31b0dd22ee418f431b8cf615e420c841706360c7233dc3551699)))) (q (q (ReplayFast.packedGroup 6 0x1da23dbc53f0ad214f4136876906de161c30f858b176613f42c0878b83fe37ca3b4cc090ed11d86604826d0ef51826136826b18121d82161c53d05462a3211dc53f083a1094304827f050a1e2c11d8bf30c120a144788315025a146416147b1884a23c418a837d06d62e5211dc8d5062a08ea3c5c78b0c1310942b4853d0c3e2ecc5978609027e137c18a88768c131094304828b055e1aaa3d7c0e702c51e2e1428bfe8f1313845fa477f92121334515475391be13344ef4505899e10745fb83470a0a11a423885310a6622dc5f54461913a1184445470f9892160236ac25d136d1b4e1b684fc8d2f0a446f74695883a14c4229845113260eca230c6c3039e1d4c23082850d2a1a5c3bc891688c31d4c16986c3039e111c38785690a7a107423085870c3e17d45d985d30e8628e436986d50ef30b64168841d0722313c1fa8cc701be1d542a68763804608bc29b475588a6113c6bf446185a61c3c2b4853d146e2a9c18a85790b0e11842fa870718062a6a3a9c6c3039e111c20e8c7b0dd20a142d689168dd31c3c2b4853d083a1ba42c3861f0bea2ecc2e987430b5a28e23a1c4df062a2eec2b882dd036e0a2c291827b027a2eda392c9db0f462672374c5ad154d104e2348c9908e10d561ad8382839f111c387835505920b4c16c81cf050a245447584df062a0db425383251bd613e20e7c70f0ad214f4130826d0dd21c940e783150e22161c30f82290bea2ecc2e98412839f10744ce876b1a1a0a440738163039e0aaa392ca37138a0c5407dce111a1a04f40db80fa8e2315a418a8caf0b0e187c0db85f5176609dc14585708e1f130c263891486ab10741aa827f050a236c130826d119a270c3a143558a7e111c2b4853d0dd21c3c13085870c3e17d45d985d30e22137c2c0828b06aa267418a84128e230d244e2470f89aa09844288d0d05220cdc0f582aa8dd309b41358c090ec51b0e223833503222a8a322c2310a6d17a620e85ad87220fd41d643359542244c26582850a7a129c19a8e068a4b1b04130826b1329111e20e8caa866b0fc4604877e808701a4021835f1bf210b404f817917f9010e1198be9189e010a096c425043623c43db891c808704b4014804312520cd42f4897c866b1c444944043825a16b40218029066a243463485e90a510cd620e83110436249411d85e905870984468423b843614f4470857904fe130409f412d97d2313c01480430b5a1ba426382850ad614f409685870aea17d42d88be9083a00a418884111aba08ec18e831f0142007c16182b70766039c08a833504be1d6a19acdb1139908ee26a82d3066a11bc0ca8447043e08ec0648c4a888f27341c885510d861912208c9d3157a099c604878a838709844e0412d898e0a1420e856b0a7a0c442c385750bea162c2d8813f0e1e137c657812d05ba0c7c223852505860adc1d980c9047606540e1846d093e13ea09fc56b0c3e174c2c385f5084a32e409f813d0a46147c20885830b5f06dc3ee412d89be1354169833508de11a40ca849f181236e40648725043e08ec09685ae8e4b26fc13687528e1f26f41308a928dd310742bc84d5063e0b143fa45ad97d2010c01485ad0bd21ba44668261189e245a374c029008616b42f48be9050a131c62786e90ad614f430f85d31766161c2fa83110826098444d4413938a104c4db46e9955609844e4464597be069230ec26d0ea917a668685e9063a34ac18f43358a620cd22f4c2d309aa00547088d0d02860cdc04780a3037a0c84161838312b916b600a841d0b5a236c48a827f098631ac18f8021001a26c41fa85e88b5b15ac29e8311050a131c2c3861f0bea2ecc2e985ad0c3a27d4504841389be33042b882dd036e0a2c291827b027a104a30ec285098e2fa420e8c4f0bd309742b5853d0b0e17d4188857909aa0c7c161826b00ea075c4e345ad850a15ac29e84c70b0e17d45548a050e0e2a6c22787f504ba27122c4c229165515c626f82dd0a3a160223dc29106ab34342aa8a18866715a42b68a908087010c15b831f00861354199857885470fac63642358ada350a0a7ca1713f21f5c726405f840613f2021c029046a24f402f831117d2010c18e831f06960244050835506c2007c006807d028a03fc15187af08f6315c708814f14e62a4430e8aba88f70d2c18885570ae22dd2151c34b127a14f452f8a7d12261ffc51a856d0712034c038862516222c4c2e682e70739010e18884d50bd2010c6ee8a4505461f94265890912421094725847b0bb61fdc48d42a39bba0a8c26587b101a625ca151c2a3167e2a32021c4d50bd22fa449e853d06221ebc2d680430b1235a4689861d1376097c60b87788c3b14f4188856d0712189430f85cd0ba624bc60b8e4b07ba1c922c4ca7314e22c6423d84e8808724f429e861d1ad211ec2c48813142e2a44069856d0712097431289d10b9a0e746a383dd00861e2230eca7314e211ec2c445ad97d224f437482c30b5a0c840508bb08bd324f429e831114be29f455089130ffe15b41c484cb01a6189430f85cd0ba60e7464b83dd027a19144978aa288ef127c23642358052017c1888be90e1e08d463d831d063e0d2c05180a106aa0d8401081bf18ae34343d7861d029f14f42b48b19029e0dbc63f8285121224844678389084a392c3fe821f0a8e2e345cf85d7123611dc2f44c7f8ad2) (q (ReplayFast.packedGroup 6 0x8c401143bd88a6064a1c2c37117510c4e2b6856b151d0a3e2b6856b13f108de49f8346839f07ac0df417f84fe1f2207dc56b136e2674057c61f0ba62eda054c36b070901be136875680c3098430e4043808602a40bf8061061e02bc29e81cf00de03ec4948a9715760b24142856d0c3608da0e7c0a900c202bc604878304da2aaa057c41d077a16b2030c569008602a40bf8c09084614f418983bd039e0a3c223823b00c202bc1f7836b121a118428e43ef8a7a0c5409f821b050a2492057c53d11e61dbc525828517461042030c2d905a20e4429f83ef00c20a140578315043604b434c869b089e154421a428f8ad214f4223823b051e291c490878706d61186142841187da188a0e7c0a906260ef46048423088e1b0c0e78a7f15021ddc26f83f1094e2ed20e7c6c3008602a40bf844704760c4c1de82c90ad2073c19343bd85b20b441c88423083a153409083f5075e037c19a802317c20d2e049842c866b08bc2298536864f14f45538a39122e0c54142836d0c3635c2189c043015205fc1c88423083a16b41d683bd077e0c4c193844704760cd41f7890d15260a142d8433584760cd42c2828511e6249418a821a866b10741d980f101be14fc0308285015e0c5410d812d0d321a6c22782c70ec50c9e189841d015216b4021817f1116111c0e786e9050a245a189c0a9083a16b4021817f0626111c11d828f151e248414285848627111c19a8aa282ff0b4c5fb8505179902a602180a902fe070c18782d30a090c3e18784c5098e23d2187c923099a29220e1ca45098e130c493417f8152118403780fb02fe1c1454b87010ef105fe29e817f050a1a7c49486a10ef105fe2b682d30592161c2e2817f046e070c16986e50dc61de211bca4f12520c541b58d7082ff1c6438a8779157503ee037841d18f603ec2d68a9681f71074293841d01f60a142d6892881f7111c2b6853d083a161c2fa80fb02fe08dc18a85ad157a35746048ab50f1a146412f89d482ff15b429e841d046e16b455e8a1b06de302468b817f0f1908de2d68a4e81f716b455d406f80860c4c07d82d307d6111c1be806f050a249c48788f506de0c545c983a9046e2d22037c3eb05a60b242b5853d028e161c30585bb0b8a162c2f38327121e28c454a836b094e345c195843117520c3c0b3806f04da02aa193c53d0ad6161c2e282d3059216840e1c31506d60c9207dc313088e31ec07d8285181209b43a340fb8b0615ac29e86250c2603ec54a8cb715161f9c28c81c281f715ac1a585a1062a03ec29e85870b8a155c119841d08220dbc193806b02c6039c2d9c26d0eb51686604826d0ee10d2e20e834b1b6d160e20e852787ba3202272c27f050a23921a5c0e70fd10c4e199853d12460a143128613088e2ae41f58cb7094e2ac42ae844f0fea1f32054c761015108ee1a584c5098e130c47840a98c120b4c23080430a7a08ec054844706fa0c4c27282850d261a443bc890c89cb13941f6851d0c42302432487788a3b30243be44e589ca0dac2b484e50b0e162c16c82d1059210746b1806b02be058c0328143074a0ea428e84df09f22e6c24f84e90b06152c6c485268b071bf42a885268a3b1be43bc8a9289cb0b4c51786cf0da21de221ac6450a4d0c4e169853d06260a143d8821b062a23cc347868d0ef10c4e21285690b0e187c09f85f51766174c18a851d05a61b7c36e8779149507a61f68cac815308ec30484610086111c0548a8f0de61bdc3bc40a985a60df416485690a7a10740a384250d6a187c3058bb30ba6179c272836b1ac610d45ca843100b601ac054831302be058c09e80e7081e147c2c1857f03d2049c3268c3689cb0b4c36c86d70ef2291a1f7c3ef09ca0a1448584df06de0fac18b44e58a7a09b41518c090ef50fbe51683ef09be0dc418bc4a71b66359a057cbf311e10186212853f0ad214f40a3813f0c3e182c2c18061062a0c5c5d985e707d62cbc218843304da137c27280af0db630da147c53d028e0fac0b28a8d12120a14151416584d614fc2b4853d084a2ffc142861f0c16160c6a88bb30bce09841368165165e10c40f480af051e06042d985a08f0b11242718d111a4118263b086088ed31da454684c712151da626184cb12111d8620e8c1e8e83299c26384c312491bbe37784c5098e23ca377c921099a291a304c609083a1d0437782850b5a2432377c7410c1211842238c7b0ec216c620e876909be15a42d6853d083a243437f86fd145e161c2ba836f0722162c2d884fd076613e410180c901e2127c4fe869508da11ec0ca86ef137d1da62d68a8e8ec310742d68a928e8318242308043083a10942238585050a1ad43a087b104360c542d688f28e83107463546b5850a247c490857909aa23bc1b78b3b09d2246c270837d173d161622384250ad214f42c3861f0c1617d45d985d30bce1d043b0813f170a0c543b4851d89be15fc2c2851d0a3e0a2c206840f036e1ad23b4ca4b167628fa3b0c5690a7a182c2f3861f1766109420e876116721da41b7843508620f7409383ad076a14b407387870f0a1ede25585668ed3291c59d8a3c8ec310742d68ab68e83107426a8bf7068e0da421883dd075a0ed4298853502aa2fac6624609883a307c11d42c3898e130c468423b88c2111c63d823b05860a14604826d0e810b0e16186090ec2137c3db43ef87de) (ReplayFast.packedGroup 6 0x28bc54b83df05960dac59983a31a2e358c21883250716034406a806d069e109c12e89fd01560604157830d0b460a2c2dc8d250089040e29e861f1766182c2ed8327020605ae1ef82cb0469040e29e8a47149e269409f8547084a087c20584b50afd009e01382610197032c26684c5119d032e4d084c7118d009e1998261109e14f430585e707c2098411a82cb134e381c2128e6a8007010c0f481470dc6000c1428b4f122d000e199853d0c16171c2e885db0a0a271c51c8aab0e161c2434a8a81154606f410f82cb0a8e2f04302831506521a4c0b5844d0896009c06581030b36000a282c3330d1e14f430585d104c2267430a89b683d307a428289a904c22962282c25b0a0a0a1440b89008a0b14f42828a710e0a288a282c53d116609844d785a11369096e12d84cd098a23f212dca21098e239a0f4ccb114c501d602180750d2208a463d816503d2386c282825b0692177a12dce1b0a0a1a9c2eb825b027a38442dd85b10c3a0c5472546a79c3614142e68dc506920b2c30e4505866e375c114860b0b2217442ed86110d4e14144b746a7866e0e2412d8235073a197e09e82c901921a6c5f5846f0aee0572282c94b0596308c599865f12d10cde38185051179096e3728c9712ae0c544c441e9929a259c4ba86e3062a0b2c11a8e43186622ea0b2c043129225944ac895f12b60c54212836b071a1efc38c81a880eb31ec0b28074837b28e434a8a81176e2a8a03ac34900861c5418986ef0a7a08a4569860b0ba201d43538bf903d21a6c5f58823001600840de82db066e11b42bb84cf093e1abc1c4815d0192282a0f4c3130c16176c114813d04e60c9c51789fd06d607a43be810f04b51a9e377853d0626182c2ed822904fa09dc09e828b064e28bc35382cb07be1bcc1c38b32864f1b9464b8a4f062a2aea03ac6ef0a7a0c4c30f85ef0c16176c0218a390d2a2a04551831505962edc03a83270e3304f425484cf0ded1c56377853d14b2298c538890114460a14382c315027e29e20b2c34902c91bf618a8e428dbb23d448786db87122eda36cc4df09f11b5e19b81bf0ab7002c01082da896715b42b58a7c89070f1c29b41658a7a08a463d8043028e0ccc2ad84c1099e1b64259861f176609ac36e83e10dae120c0b282cb13c9120e16589d882cb14fc1f08483084a059418a857f09be278236bcb330e2a197e1c386f28ab70ccc29e822918f6010c32f82c90dae12cc13586db0dfa127c2ad8cc90dee1bcc09e87050e2a1ba46e28c010dc91c562c882350c22308c4fb47058dc608d44fa46db861e1b6c4ff83e104691bf637e83e11ace381c3088cdf0dd11bf63718b168df3147c59946f78d362fac23546f3889e33da32fc22918f61b5c259826b0de608ec36e86f7093e11a422786ab0cbe218237bc6f304d612cc11d86dd07c214f419985910c22359c43646f384d61eb4355886110c6197e42e865f10d912ce272828504fe05fc5df88d511b20c5425943338ad60cca36dca830db60f9411a46e98efe131426388e88dcb0e2469846e38dc6131426388ea8dc728d426689128dbf129444046dd8a7a385c5048a0513b61c444fa46db859628ea36cc53d0de209ac36c441188a6114420846d993de27b44f389f30e22275a32fc3150cbd1b5e02186c68da31a6c26a846908d60b3c5f684108d9f0b3c23746c395a6251414088c08d770f9c2d646b79bba130c26388fe8d6b20cc13288348d67107c26a800d00f20b5c11b46af86261d0429e8a97151e243454984df06e20a146a046ad87be271a353c53d152e2a3c4868a89050a3492350ca6f0ff629ca347c26107c21a3a304c14302820194229845117c21824208469f84c2214234dc53308a6208a223c3eb13d1003e13c827b001e08bc223469981fa057234aca810712298a349c3a114c51a46348897907be258a348c3eb07ca256a347c3e513551a36320864590b20974435464184d60984424461b84d61cb22d6c78107be1dd22c1c06300d2022404b8d3288c3011c0248138801f019400784608a33129c39d445d87de09da223c58308210fd60328019104500560458014815314fc2a185411399005604e801507060cfa021c5e90b5a0b4c20e80a919560df4168831f05b2010c1c88c0907ea18842a683350822111c35d86b70d4e1904356837107da0c545c940a98bd202a2223c6b30d5e1042054c0430b5a0b4c223823b0a32302430d841d0af211743fa83eb0151186e322861a8c9b2624212896a8c8b0fc43a6461d916a0a0449b45df91720a0449d440d8892137420641a98862177c0d4461b92f2147430e45e9844603cc12045ad8bd2010c20e839118120eb41d983dd01e6111c63d85190c3602a605484a70b5a1d3a054c23b0152187230dc391045215543fa83350c36019441140a9815208ec322897f09be359c5da8617084a162c4a5864986d613e2054c95312da263421280a91acd19164c287cd131230e44b5461d929a25d44bd897709be359c1b68db28c3710741c883b301e2037c22984510d2a2f8404c8609885a36aa2ddc9470502230a2d8c8bd050225022d6c2671265168618a813e8b0b20d4140881a8b07026c0df4527894e210a28ec4a712ed14664c3896f12aa0c543e04505899a2542230c27904f6019c1f7443580ca019c13d441187de008c0a18822864f0c9c54043ef845e))) (q (q (ReplayFast.packedGroup 6 0x70c3b484250dca04842eb84110b9a11a41648e0d1b89059619985910c1617f431885db0d4212d43728ab91562128c0b244b5951a2a144fc8909085f128c1c24161808632ac20f810102c21d4c12e80ca82c30ccc0e3813d02c229cc5248a9105960f7c6a141618a7a182c2ed85910c62058437287a482c329544f68b15135d050607d8003093e12bc25581410ae60a1413f84e5177e238446e84df06e215145fa842511b1050600184af18f608ec0a0856b093e03ec29e85910bfa058425a842f10da0e1441844b58ad614f411d85910bfa10bc26f8b3c8967289452d8a6d14ee05fe18a8d5c82c3010c63d8141000612ac257849f01f614f41148161027a05fa0b0c56b0476182c2ed85910bfa05840a7844d095a0e1436e44ad93ca1b6c4ff444d949a1b6c54a414f829e240a0b0c56b0c16176c2268161065111360a788c911ce0c5447b438f84fa33e413c434f8d6e070c3b484c3098e1b94212891d0bb61962194c6e5104905862b5861f0bde182c2ed80d50dca22320a7c56b0b2217f40b08a6d13e629dc26e814e82c315ac30f85ef0b2217f406a8e5514d227ac0a7c20309f5050600184af18f60df411d84ab093e03ec29e80430666164431886a102c204f40bf85fd02ca18c40a084e9064e07d42118425051a053c546417f8006010c114854f03d2208c2bb800b02fd0c9e19385471bee1f5c2bf4327939e2ce44e541418c62050448488df12462c5446741418c6217f40a081f50a8e12ec2c084250fae0e1454641f59376273c1c789ca82ff08a413e882317f2007412b810f0d31058619985910c1617f42ed816102cb050449141618dca223a0a0ce2d142e2ea455c40fb913a000c0a08161038e31ec3718d1300860c9c19480fb050a23ac47c88cd043e241429e831502ca300c48840fb800605040b08c7b038e0c9c19485690dc6344c29e85910c16187c31885db0bde05fc26f80fb0e8615a429e85910c6226dc2a385810ac60a2c59b40fb8086000c0a0816118f6071c193832902fe137c2b4853d0dc616443188d13143a26742a381f50b020a2c13d8a27036e03ec2048cae82ff15a429e800318f61b8c30f85ef0282071c1938329180605fa194c5690dc614f44898aa1050a164431885630a5e152c13c8a9905163862193c327050a209a193c0030956127c2b48141038e31ec371853d0b22187c2fe85ef112e395c0bf84f903930db4438417f8dc607220b0c1410a7a000c021817f18f61b8c0b08a0914762a9448c856b0b22071c2fe8aa9064e097422589c8864f127c186c36d1751058663d86e302fe050429e80030ad205840e3830d0b221894305861f0c6217342ed85ef0dc6071c021834f0652137c22587250e860c9a225c69b0452109e5f588230ab611b2194c6e3038e29fc51b81c90a960ca21a7ca1d14c21d0c528430d8ad21b8c001849f09561644305861f0bfa18c42ed85ef1cae072427d830d11d61d0c48241c994fe28dc54d83150e0d071e26784af10121bda0b0c56918f61b8c0bf81410a7a244c51a8a030aea18942d485cd069e2a8410184271226280c55082030086297c51a86e302fe1a6c29e8a7d0712112c0db81c703920654035846b08da15dc1648d4d02c1112e501827d045238a2213c49f08170db4677434f8086297c51a8003069e29f2007c09901360a7c007438b883e135420982d70b061b42186c20310c5050629e8003008604f40a084b3061a344c63d86e30716102c213828511d6246448288cd062a087c0b28b3b1221109e09e853d0b22182c31885db089603ec4db8547084e29fc26f870e884f019438784af099e136c271832f0a1a29ec104844f097e12b207dc53d0c16176c31285cd07122edc07d821f1aae28cc2a68c1709563834213440b8a7a23e414285910c16187c31885db0bde102a1c5cc17141d0c36259813d0a7a000c021817f18f61b8c2c8860b0c3e17f431885db0bde0e2c205844b061a0404226890513ea29fc513820309be1b4a226c54f045214f41c48bb711d603546288a32889728ec36d8a82861b05fc18686d513e90c3629e860b0bb616443188389192e2edc20780fb13b61c942bd830c884f0e245db839d01a21daa205ca51143a29945db83150e86148c3838a6105ba297426784db089e12b43d6865b05be30521c5ca5f154a280c7148a03122614f40bf84b30dc618942e68a7d146a0d3c55082030b2217f411486d31542136c2708a9909561bcc3fe83b917b10d3e2a684af0653159c1ee8614864f27d43d189b6861b12d46e5421d8bfa17ec2f88bb31982343c2b841f589be151c2bf41e984fa09e40fa86d6837b236406a89f6830723a406a8a288303113c2364165871208740db81828207133c32d40d59a4a138c2248d108157133c2384003800631ec021883d0d2202ac41d8337106e009e1c482cb06d6009c6e283150b96193465f40ab800631ec0218691008625644a4895f062a0e340b287bf099e196c11787ad00eb00f40d2400380ea31ec001406d87120c541ef802785960dac1cd83250b8a173a001c04303d2000c013828500da243449088f312520e2418a83df05963912036c2850a520f841428573071201b4055892305960dac18a85c281570e241f084251b5a178c402406d850a1c5a013c3330a7a051c01386ef0c1616f42e385d10bce040c4df8a8f121a) (ReplayFast.packedGroup 6 0x17545d984b9081d07164308265109d070e423826110b506f6407826104d6265a0d4c98f143609744ea41838aaa30920bfc39708aa18020b5c6c112f101e603c8dc882cb04f40ae41619a06301a0abcc970c7e0b720a7c3150649052e1ea83d706c610b20a0c1fb1af101d603a8468827f0e5c5e240439a3a13fa013c203050234da007c35f0639000e013888f027e009c00780031156010c44b8165110504fe013800f008629c455d8a8f154631ec212814e804f003c013813f112a222c0018c7b0086088c0a586e907d621bc448836b09be0c5a09fc027001e224a013cc7b004d03ee1cb8536804f009c44e8027061e010c43d806d1111009e007813f18f6000c021814110fe1b8c111812d07ea010c1c483e501f6175c2f986330f0a055c26781e9027a050c36d8a330952009a0abc8710e8622620a0c53f0446010c212816517e6052c442413f98f6003c001822300861bbc09f8a39122e298c165853b02822a9c0a5c4cf0af2055c0f44141862a0db426f8711043a35c427e85bf038a37fa09fc6ef044604b41fa80430282288c18a8161029604f40a1813e82831bbc111817f0282133c25481e9027a1b942ec85db0bea18dc3c2806d14810506377816b07be05042f0417f8dde088c0a5813d0dca17542f0816b099e15e40abc157048105ae21283df00da10c41b88a4a82cb10941c4822307c203ec2eb86330dca308409e828b1bc903ee2e680fa82c3109424f821b0f52054c1f58d670c2616320a9ca6b095229d20a7c0cb148d05061c485cb0baa0e6c1ce865f0dc904fe212831506d61ea40d483eb004e29aa07dc0fb0739009e22785511b6a14dc1cb813e801f003c0218651093e12ac2578c7b047605040a78027129a25d44b3897712f60c5447d836d0e1a17ec27c414f929225644af83150719009e013864d12a2032c4b54027847620ec0a7802712ad053e5938425004e253c4a985451a110506111823f04822fac23181570af104fe16d8bc508d904b607781a3048503ee0648240804f0f7c01340d5884a032e165836b07be00566078dc4801f08cc00186510006003c07d84af18f612ac6898043002a0a14410823b093e032c06a806d1049035647b8903062a04b2065c36b1246242448f88cf123610942a38788802b010c63d84af0956127c11d853d066616442fe8631002a032c06a836f09f2137c26e88a481ab14f409f83df01a904fe53b85a114ad03561b5853d0b22178421880d5059608d444840d594ee109452b40cb8a7a0ccc2c886310d420dac065816b1519005643a801506e213e426f84dd1485032e2c885fd1bd900565268a2d169a28fa007c0fb0006010c0078573050a09fc27286f1177e23642128c7b11aa0c54725821b0f52175c47088dd0b9a15843d683dd05923712007c14102ca032c0b08333028203ec29e8043001e08ec2c8861f0bfa17bc00a813f0966035411d8389029e284412e89cc829f14f430f85ef02a6087c0a741538c3e17bc6ab814f93a605fc4d3414b8d36109a09fc53d002a0ccc11d85910c6217f409f814f06fa052a0a7ca87137227dc26f87a2829713a4271814b13f627641b784a31741052e3d188cb085e26f209fc13f084a0c545c289dd1bee267a00ac0430452112c09e801481ab28c454a8a8b121e27fc1b784dd00bd0056199823b0c3e17bc2c885fd09d20df400a80d5152a2a2c487842f13fd03560c181bd06d60354543890709be017a06ac4e301aa2e84251890a802b0ccc11d860b0bb6164431885fd002a053c22684ad0db6290c21788f4802b04fc21286e5062a2e1450f400f819605840a080fb0296010c359800f027a0d3c03283330a7a005416481c302a62a54545890f13fe0dc410184a319dd054e02183330d66003c09e834f00ca005416481c3059e14f40a981c707de1b1412e86ca838f0ccc29e861f0bde182c2ed81bd0652097406a89b8838714f42c8860b0bfa18c42ed81c3038e0f7c11a41c794da27cc481842f14ed070e21286e5170a39544d687a313d5052e26a80cb02c2050407d8003008608a437b813d069e08a41fa801505921acc26a83330a7a010c0a581c314b61c0420881c6838708a40a781c304690056359841f09aa005420884688387153c706414f94da29dc251814e8297135411486f7027a1acc199853d0086052c30f85ef038618240e3c54f08d2079c16483871c1a2cca0e1c8f701aa294a0a5c22907ea109430581210bb61044207838703cd032e0a080031806000c655841f02c2050407d80430202052c199853d061e1ba412d80cb098a131c2128389043e151c46a88ed1a1637da0a5c3330a7a1644305861f038e18c42ed85ef027a070c0a589ff04ba27020a5c53d0666182c2ed81f507121b6c0a541f5936a09744f941c38a7a070c29e81f504ba20240de41f5919626e440480d482a723dc52989e702a634920e1c13f0dca109418a89d71bee26620b0c14101f6000c0b081659806000a0b0c16100860ccc29e84b502ca08ec2c885fd0c621a840e18a1712462ae45248ab115222744101836f0a920e2427f84fd08ea372a0e1c1f5038609744fc41c3884a0c9a0b2c0430d66003c09e81650d6e070c3b484250dca311c193400f89aa104c1c582cf001d12d60b080430a7a12d411d844b027a059225ac22909aa1bdc09e86b307ea153c02181650d6e)) (q (ReplayFast.packedGroup 6 0x14ec2c841fd83fa13b2093c11b024a049c573475b803a03da3abc0b705651bd612586f48ea702e402c4751805e06943a3c4d708d107ce22784ab08d506360c681f303611d0e0168be686a7088401c8240869b0d4c1a684308e57134c0ed47258e4a2644135892c8e4b099413089368e33043c09c471781da091238ac70f0b8a060a388c5d900460364120470f88aa0b7c24c469984421a6432a470d8a6a14bc1ea470b8ad234e2384c29905551c1641f870384c2214a187c4df0a7e0abc1458cfb0c6a162c1874701899221d22f5c4c90bd51bde024804702611bd61248b6c8de30bac5c146e9809a012c0248b6516b611e45b046e78a9a1a0c3738664838f10940e346e78aaa1b96130866a8dc715546c746dd80960124299852b04ad1396227804d0096139236bc4d71b7611ba33dc31d09a219ec64845dd8bba388a36ace511c61159e2a685668da71d4437a46d189b23882353c4d519890d0e26b86a6843f153c10f4341868615dc1a046cb80762fbc07c456787f2159a363c19f03c11b1605d82b28d8300ec16d46bb880210fa219c17d08651ae662e850a8d6f1adc55b84c9148d1ade26184c5149518b63168d668d6b1cc413688388977109425d406980c601a41a342e997222c041748b0e8d6704441eb863f07a91abe08882568bf717142fd431985c2139c18c40b1816202022e4c45105a211a2292c5250b911ab6238846b08a20b6a32dc641056113f61c483a08287154c24c40cb8b8613f2039c65b1966032c20e814300e61ebc25a46a788a60664235463385b633240eb40cb98f6050c267838d0966032c319826b0c0a20ec420806d106d1a860b1815f017e3462322c03b01f9056622981588ac30e5c16340fb8aaa03ea2a5c2650cd512d62b08645096a152a06ec1a301b918ce31984b28d37069434cc18503051a561f5883c8d2700e40d241e9872207a2347c4cf0719197e1688393076518962a88e468c270194033827c82b3133c0ac432d899a0cb20aec06902b916b60bc82788b43022404a82128b371294452416f814605ba25ccd7d0b9d0ade01e846883a7027c62941899afa31c20b7c091042501d6299818900e903160b780c50229074600e8c9482bb0adc011415b8b5a0fac0ad40f381e6211a0adc3e510fd056600580210dcd055610681e080e701cc0a1cca90cb503ce136873e80e718940a1841d00e603cc1d98535048101ce0a186250f5a018c267865b00e601dc226822902aa11bc0ac852b08a2114c69481b902ba184a0aac22900ee10740318c5b033209f413b815505360ecc691852d175e012412b4143899e050c111815b048104fe31b85fb027d050e267838d0c4a1eb4031865b00f601dc0a1849f0a0a11342d0822903a211bc0ac852b08a2114c6948def04ae0a2c0248023020e032c2cd856083a3113411485a10a0a12cc24f807b03a209dc145829b0196348c31981830b35050e03b807300f6133c1c687ad00c611a4238853308a2114c0e881d304fa050c25c415984fa05642bc465b899e0fd20bbc1770265196629e8e1a8cab043c0c18ccf0c9b07e40d94645896a20d2320c1fd09e118fe1b182e28c6f08846b645c387ca21322cdc26f097a1cdc27187388aff099442d45758b3615fa25ccbe100460dfc04d85c285d30ba458340cb8a0a12cc25c860510c221742ba80ca8c67221c1af889300da21e2312c4cf057e18920aec41d17c2037c0a1815c8c4b133c1c68003099e0e3401b807b00e60b6c228862508d6074c2e7c5130b9e1432312c46517c600dc03d82db089a08a42aa82ba8c3b221c1ef889a8c37226c1b588788aeb15d443140dd978a176406e461384a631e412b46098aa6171429b4607856a17620b4c16902611816363883881bb037412045fb8aaa391a2f8c81b04d6207a2f1cd4b08d5177e235853308a2114c12180dd0045176611282270045171611585c48baf35f428743c5878a0eee1dd85368b9f0d6c1bf45c5845a008a2e1c4f10a2117060fd81b28b5b1aec2d683ed14c516f66af8243044a008a259c4b3107901b6262806c8b7715541cc822d0a6d16e6348826b088d16a62d485b0897312e450345b1894a21922d4c26b0b47129441f45a1888e1a441358691110e0f7c259410b821604ca2cdc9e5059627ca2c6c10f04a1160e0728244869f16342c1834e8b1b1d9c50d826d128d160e135860689fb1ab44d94447888e27c41ef8a06888f0f9422344b989fa12e22bfca1b142227cc4ff8dc3184515ee39f8269108d15d621288608ae700ec16d80fd04420aea2b0c86b0caa1cf22a5c6550e511526435885904c61cf2294c26f0a470994395450591621fcc42344fd93fa109450340c18182030c29b44e58956152c24c44db84d6129c43444bf817e057a25cc9e313fa032c4f844b584da186a259c6b910c511d61b6847488af0dac22b44ad958633ba23ac4c919dd1136225844c88af0b2c1ef8b80889b1914422444b8c821ad2149c29318c110be26f8bf4884f154424a4413993a3282208c25f0e79103e1eb8c7707a10fd6001838d883215e21c5c08f011a0a7a1afc807130d0d3e2e0898e865307bc14f43278aa61252192c5690ad629ca18bc4df1a3e359a187cc4309f5096e2118d6a843f10142b240af8ad602ba10ec5510a6e115422b41f5859a0eca0f4c5511ba5071e1c486110c1e) (ReplayFast.packedGroup 6 0x12c024891d16dd137626184dd09f11bc63d98287117d07060e08b0d0de22e3a3ebc0ed19ad1d465e88130828314cc2978535093205043eb41c19b46070458445ad89aa0b4c20d8dbc8b4f13246aa43a581820e94178448b88a6061423541b185b613546c24021808e00bc0c283d903621834044808f1a46122c010848d0b4e0ad42d645a78aa602240238751044207942d3448b808e00bc0c281b107b202240478d23125a122c493492d805e0f640478d23008e06140d88dd509020224493c22901f50b7626f82dc924715541eb8cd50a6a03ea490cbaf076503ee07d85ac87631aec1d8491f8f261e8413287948ea3113c3a84203915a20bc101886a887b0fe421e48179bbe1f94237405586f6143a010c8170912008402a808f0365103665b8c9b081924264848bda836306c41ec491d84962d8a0e9c175055e074a08ac1750229246e05d8382808b15dc222403f808a00fa1a2c41706ee144c1a280b3068a373419f474d8992187a2fdc5fb0a621a9a1f3c74d07da0f9c4ad474d8e9a0f7c3a549019202184248cc4c50671244e1c888b307ee02c435d82b5075924461f08d44921f113c45247c186e21f0219ec33d03c1243626184c512a5242e00f800d01fd242631f8cd48fff02542e287fe920f2fbc3f247ff8aaa30d43ff49058722329a480c5cb1a8905363b085e10a760b2c1b583df067210dc0a68d6291ff14ec29e88388eab21a439d826910851d0e42e826b106d1cae1bb851282471b9c091470f87d624c237cc37106da289a35dc0db01d6008a23ec43517f90bbe2a2847c83830bbc0e040258176009222ac55108a907d620d81f48d5704ac3a14653841a1caa058c3f7016119262a8870e82ab134c0aa45f5872217d219ec0b5067915ce5f78572804f132c01346158a72381a2fcc4510ea914b6604814485e300e460c42ed882e1112173c52d1bcd041608282f105ea0bb41738afe820b04142fc830105f22c122fccb79060e2bf2082c10516f5166607688b28b2f1be446f458f89ae0afa281c003092713645e14351899219220fdc44f1b0e124c0fd8350832706b40c944ed8a7632d21afc4191a0e0aba1a8c36709d905960648164862f0f9430a41bd87f22cd20d4c55700e5069e20a86ba82db0b243d641058ca62e2a053c4ab1b31016e2618316809f0d7c3558840808b011455984e3156d011626f84e1155d01060de81a8807f2ad455e84dd157500961ad85028003029c012804f0b1e165c2cc805b007e05b41a880410bf2000408281a7008923f62a883d68b4f1c440748c0a88fb1124271847c83970a2403885a7039523ee266877a91f307446ef48f787ae02f420743bb84520a441dd418f84aa095c0fc818e91eb133c23548f182e20a7a09fc221027d23be14888bd8452330a34dc10f185622f42e2869a91db1fec24a4607809a181a19cc53b067123ae005801d01f11f8619083408187030c3f043d38852110c1ab83d291d3319c320827691cf16540cf88a491cb02fc0a248ab833e14962bb88ab19d2090a0b5c52502d5237e1f087f091bb165423648db89a22ee2466c5d90485232e23685330485232616a8dc686a70d4c63e48c3872e0b7c1eb445588aa0b7c24948bd807200bc09b48bb8442060a45cc415088922de00f800d01ed194e17882fd160d0eee2a78d991836332c12a82ad1b9e0eea093c04b0ca5047e093811e916b0e442fd48b387ee331a455c2d105b20eac2de46ed85121334376440d89861032452c4d708dd06760ce80f50485222e05a807c8ff714cc29582528363023c0d84653830a203a0f5c1eb0ca5063e0c781b280ab0f6402a87fa9107043c09848818702105c1c1487b80120f62248c48d092214da281c503070521c61f78536906b02840468382902f122402a82e29027011c05b80a4901f0aec68a42f1901e2c041788b80901f0b941758b0a901308fc605803901f11d763ae880904da09a44f14809926e09bc4aa412987860ee429b411f823e2bcc08e8b58823f04a408f480793e21f7c06989448fff1714667476f824a04745a9475d8ede1d24135875c8ffb31cc09a47fb801a0b8a3f2c03b01fd042e08584b48f830a0c704467d84fa05c413b46618a7a35920e0c2f105ca2c0a032c7fd0cfa01943f281c1000e006408187a50349019603287c10cc21fec33840af898a02ba3e0c7e51a7a127c267800700321e943e086128ffb129403247fb9ab219a613586688fef0e4430047f386de10da3f4c097012a13c2034c4d508360b4c03447e78aae12d23f2c065094e1a023eec41519551f5e297853309251f2624f82f716f90196342849f00ce0194404827c8f830694299846a8127024c14f47bf80c6019c26b81dc8f6314bc6f447af8452184a3d2c06700ca33823c6c4d519751e2626a84688f0f106c1698dbb0d4d1e0e2b584c50b211e0626b82d91c3d1dfe0ef807f816601fa3bec45303321a9a3bdc2890b211de61fd84448eef0984443433d867a324a3bac315063e2dfa3b8c1bb04f91dae26b819f1b091da626b81e08ecf135c23545fb88360b4c1d645ad8bf6008a0b9c1730b5902c61c88555021e0f5a015c02b01611d8e01a8cec8c6b0e4465e45f58b3e10541f9803b075915c626a84708a2f10741d9451583f206c216ec56b098614542fa82dd0ae2145c61d45158c6a161c28a85808ec3))))) (q (q (q (ReplayFast.packedGroup 6 0x127c02e43458f5a0d1415c81d6868b040c22784cf093e050c3448643068a139c391867a8dd30e5c0eb426f8e9609bc49c46b38a3e15045998a6c8b83236414487d48b5304440c7431b8366170418d410780ca127c093810707dd108608382570042030409b42198aaa1aca0a1c4cf159e305423541138692050c210811304320d240a185a88dc71b340ee41138aae01cc08986e2824f14cc09346e3899e0bda326c065093e11c423582d907dd16c629986f684b3019424f82588843062c13785b086e7183402b84708317129439b41278a561b8a089c6e90316050c089812684b3008c1f782cf159d049e2678065024e044438a87e70132114409f41278aaa133c032849f09162b3c16782d702461b8a089c18b0aae1ba40a18073116a127c26786f50aaa019465487110226044438a860d185601d43268421024e2f7c12c83c9052e0dcc243464d899e1c54032849f08d2114c1f7864d006a1fec14b83730fc226041a0471580ca127c23882cf02311c462aa848b0dc61bde03a846a8deb1554110880902221b8a374c18b0aae1ef420346e384ae1b8c12a46e7807204ea326c64d055b349c15646e587ee22d2245c4511211062e032818b059e0b5c0918143099e127c32a83798916060a1b9c37906e601320c5c49f099e11a429985710316050c32a46e3891619320a1c5570f5a040c01e844f099e127c0a186e30fea1152371c49f0aa61eb4081803d099e019408786e30b920e441fb86350246052c0bc8cc28dc7050c319c49f0f5a040c01e84cf0c651b7648381308d93113c2a98065093e16ec09481271b0d123e2e48391080911562a982db1992101c324845505be123c1e8414380ca1eb4081803d059e048c227849f0aa61bcc2dd81270286095a1bbc4c5062a1faa02ec68909a20ddc02e83448d770a1c06984ec8d4709ac4c146a187220f6a34dc135027200b45e44401880222e233ac299055d058e01b8162876b000c13a404b8096101214dc29b053a01321d7c535049a0f6a16ac0f50ce90b3620d82d5075e0eb416685bc85ab106c1c9804b0b7a0b541da468989a22b22247c48f11fa044c61f46838aee14320a1c5310792050a33fc2290522398c7084679901223ac08885de8cef13340e5467581c2008a0f8c297035e0aac2a981ef03e223b2339c107004519ae09180fa8c03030c3004665872e0872327c0bf01f1192e26f83508057089c015464389a21caa176c41505d918ee1f9890485db0fcc21f416986ee0bb2015c419191e367446d8763005605a4220435f9a5e0d7c67f447f83ca11fa31cc391043918862bb81e0843303b460541d9843207620efc1db03be02cc10c43a591d6090a002c0050749182600289208bbf001449140fb800a03ea1d8c0050761176600288708b8b001448942f1800a0bc22dec0050d75165600287fe8acb001434d435f800a0d7a292c005115513e600288dc89cb00144664461800a239a061c00501850876002821c88bb0014292443b800a1c52210c005101d1016002860887df00142ca43b3800a39221cec00508b90e1e002871083d300140f44327800a177a0aec00502b9037600280dc827f001409f4293800a0a4a0f3c0050bb1075600285bc824700142e24121800a0fba08cc0050f1903f600287ba814b001462f409d800a310204dc00517f502660028bc4811700145e3404d800a0292011c0050045012e0028bae8093136403d81de808f13545ea4013835a0c9a008ce71094e34742d3400580262f8c3738049008e0ecc00880050aca0ffc07e81190c75012602381210846004c0248421047d0126023812108461012009c0470ca2004c0cf80470132026c04584af1aa5004e0248d91008e192c2a78621009a012c009404d808e079c090404b80920264002838d08320acc35084d503a9004e023856308ca15940028049002203f431c84f90876004a024cc17008f011c31d86830c9e099c371866a808f139409186730cee011c341809d093e0f84024855d0c22172c37b80c91a8a19d2024c6e30c85011e37386770d060f8404e849f009a012c0248047026203241ce838707b6108c344862d05160944332439d813a127c34183e1073a174430c8d670d110276341809d08c1152e0cf84d70bc5027604e83dd0cfe1b8c026804b0cd61ecc2a5823f0f62108433c8423094a18b4344454b87ee152c33f83fb0ce619dc1ee809b0116067c10b8b430cf2308c30885cb122219d233fc099055e0a44332c6e50cc9193e32786828cdf13545dc464f8c7609b433241e78846079a321c53f0a861b222a5c2b3013113e602680470c9e2d1c5a282eb15ad13961fd846082470fdc091864285cf0b9c1214421809a01246d34013800a004c67a81a4880b305c0f38d908767101423042f7884215e2173c5350765048e076812283cf0134025804905ce334204cc1e70096012404c82e70dba18da04cc66f0a96026434141e78092012c04c86a30452155412b409d8092011c56840998096012404c82e70dba079a04cc66b0136026414f82f70cde027425784e50cfe13bc344828d009619e42708b710dd10bde04d8099053e013402580490cd61ecc27c891d05ee1bd45b0491d809601240238af904962b7a3d9c04d0096012402387b30492091c56d82f716b91dbe3b78ae102362bb23d9c04b009209241238b5e89f3) (q (ReplayFast.packedGroup 6 0x15a42b589d0818f131c43a4075831601d4063418b83d2084c0d4818a8427127c2a5418b842612940f480750026214c1338c050315084e12c84a500ea1b7c414887304260e1c16584cd046a22321c3c82905121e6a12cc3e909a207a403a8065093e099c0c585e30346066c12c801f070d0fa6252807507d1084e18282ff094a227c2b5821287d3004c429433d8212122a14ec6e303b507a603a85a300ea004c25287028397072c140827f117d072e4708285128501d62538075053a01d40e581e9094e004c247806501f909f622781f083d301d42538013093e07a43b5827c853b004c18d41e9893e072c22781f100ea129c29c800303d20bfc18283eb122a2a8451b829d100107a6001849f0396113c0f88075094e14e40f48c050216226428c8877105a0cf43cf817b065907a603a8003094e127c0e5844f03e2004c1f48075094e004c0f4823b0a72042c30585e7092a09844a9898d100a10944b6449593a6268c40284251379123e42b82670a311156168822505a91086499826d0eb10fa64e282610a390ed63e48d8d15fa0bec58243998b7a22ca1bcc3790a52099c42443798a461cb21a2c34504c2099c394435583ce0b5412043459c0620ca14ec56b1ac9072e03a81cb093e1dac14e41cb839601d42538884839701d400984a703960c6e5d288688397072c18d83e5094e01d45f1819b114e088c63d882310ee04f416586fd1121072e24f8075063608cc2538345089e004c29c806517c606540cd81a302161e7c416885704ce1cec1c382b304de07fc0e58876868b13045d58d84867b1e7c144882c83030b240c040378d8200dc647433b87f60d7a18dc07505390ae66e2896c83d31bc40f482890f890a7600984a704fb215c130852684eb0a24141881e80eb0194081807503361eb401e844f044618046084171898e207203ac0750026112a03acca902061eb42ab8073099e004c2a8803d089e019403a819b04ea0aec1d9407580ca127c0e88c5900ea087413e827702e22ec2015cc4501ca00ac2c1427580ca127c0a082df03cd09be1678788828734a40a1424f818203e2107c90d1081063e299818e836306c455684c5147d07f61cc821882df0b440b741f185a61e220f4c233050a1bc20d8c4c3099228f2085c5690ad62ae202ec2b50bbd004e02e8013021601941c883f30bea031c653844f05a21012085c05d018e042c227806500ad0276157843f013a1112085c05d018e017429381e90216135c2bb805d0a4e004c24f84db056607c410b80bb0ef1042e0d8849f089e11a401e855302160d0c0fe82db056a361c010805d0a4e004c10784db055e093c098420f871a241a0fec065007a0b3c09185530046113c00983fb0841042e2278469007a01d408541b18362017429381e984da14620d8c49f089e1d9c009805d0a4e136c0f882b3042e02dc1fd87188027017400980c6835f135c363418988a2114c16a408d813e023410b4143836607b40ed4113975a20b2063c4a7094a2282009c013093e113c3b381a109ae01942478013093e113c3b381a109ae11a41a1855700ca031c22a82cf0cd5031e0878013093e113c3b381a10686154c03280c70bbe0b7c01181230841031e24f844f00261d9c2a980650342135c234805d068616ec36480230a6a050a02bc13f18f9004e00985530452000c2c48beb053a2ec43794013889e019424f818100260b443fb822b02dd004e089849f0302015c0098557080e121c170844f093e154c2dd805d031207f424a81af17f2031c0d841898aa61622089c113089e154c032849f027e062404882e1141a361c62a8882836334341da418980ba113c24f8189084e07f42c641898226113c032813f18aa0084441416f889e0b640254113893e06042a9805d02260ae40a1c2b503f6334a089c49f0302113c03285bb022606c409181e88227127c0c0803b0062220a085c3790349004e02e8013093e113c26b846906fa0cec5e9401380ba113c2a98065093e0df426a87891b0a0b3c00980990182302a009c37d09aa36142278789007a06940098c8b06a9041e3af826e80bb044c3ee855700e6044c267849f00ba236c3198ca90216144c405820f028607ac0838bef0d72028413a410780ba133c08981430342067c46d86331952127c2348557020e12d20a1c113093e133c085850b00ba236c3198ca9199211c423586ad0c5e14cc35c803b06ce3374295855707d212d2085c11300ba155c039849f11b618cc267837b06ea042c28681430d9a319c0ee4143867a11c2085c11306ea0dec02e855700e6127c46d86331952133c1a1831b00ca02940b7819f141a37040a189070215050e24f814308d105be089837500ca0174052849f11b618cc2678343063611ac0a1c7fb02ea049a02ec49f0286114456782c900ba155c0398113068a166c2b4816f09ce33c20b7c49f0286114456782c9099e0174089855700e60d142cd856903120abc0b786b909cf0da4109c539094a20a43cd8d6510e506262ab807302260d1424f84cf03de0a4410941438aae01cc089834500ba133c032849f028614cc29584530636139c0c48cf10a1a0dec5f282528313127c02e8143093e044c2ab8073068a139c2678453063601943fd81ef0c86142c14881888c870dec1ba8c7889cf133c0934213842605bc1bd86b880bb044c2ab8073068a) (ReplayFast.packedGroup 6 0x1cf439f8e650e6d1266094849889cb066c22783018c4a199401142f985f6139418082f916191396581830717051176258846a83ab11740ea41c983920dac1b888768393072444c44d98a5e146416f8de30d410c26184873d07d61cd2184c3f107da226a181c267109503961ab80e485f70c2418182fb05fa2c3a181cb0b06062e62269c4af00e507a6111882303d22392246c8cb01ea13e20b5c07502d622b2156c5ff0559111e39182b2875b0eb42bb846e886b022404a82168827106c1a34309970e2e041848b00876b313428a82b086a314dc22882f0863734d418d43318f9a1fc2193c5330ecd0c861be8d2d0dc50c6e122802d0eae0f62173c8e51b4107061da81c08587046c1258ae884ff00ec01e824484eb2e446cf4259977a183412241e3814602446a94171985e313411f86a9048905b643c8315112505ae25188a282d30dac52540e592360aca06ec23f048200e45eb40b5891a095a040cd95033e01e62c1824480830fbc0918d6e806b1e1c03482d30836135432f8237006a18243be807d012202d41908bf6805700ac42a802b02d20de403a844b0082020417381e3058601e2040c041005605a403a816d0e02078c03cc16b02e200ac2e14041889605a402083790aae32cc072808100f234bc11280dd003e0e5c13782230a4505a62ab8379008201cc0b8802b00ea1c040b481e3064e21341f2816a846b0b24376417180820de4269844a82db130c2cd40e780d21e1c35380db01d60fba020c04100560de42ab844b02da032c1bc804108960b9c01580e700ea05c40b5c61504b1011e02386d6808300ac2ab8041019608d4020802b0ad601d429c816b064e182c3f885d10a3e09d44d5899d04fe0e6a13ac02b008208d42b5816b064e09d4425827f80560b2c426416b80ea00ac020823502d615ac0cf8d95048a0b24064827f135624644ce427f9b2a0b242b5802b04ea13144254275805601d41f0884c82d715ac2ab816b0e4a0cc426282cb07c108d601583790896039e0738cb303c5039e366800280830de403a80e7180a155c0b58725098a0fac2ab86150081039e01583790aae08d4073800308c2113211ac1e30fae09fc49582870f95078e2cb8528805709940158866815b0dbc26483510fe637c427f834d03c6059c056404783421822015c265086a00ac2098379089605b42b580750aae14e43d284470cf6136448f831b04b230445f1823504ea137c07480d90132023c6a082cf00fa0da402344d98cf615ac2a18557123e218c42f827511bd111e1bc844b086a104c015816d0ad6150c03a855711b6247c431885f103e09d430044358896304c1bc441386f200ac22582e79ab2067c17380e901b210d4167864e85cf067c26c824305ce14cc36742e7833e356412184e50a661b420b6c41b0b3105a61fd81688057099442e807500561c0411d856b02da14e42c3858b10da1bc418d416d888e112c1bc87010102134c173408181ca323c66d80350102023c1c58412805709941bc84470e02112c01585270ad6155c29c886104b2247c40f885d062a0ddc376816d10c9149e22383790896134c380802b05cf149c1f282e68a470874258431793de278418b89fa888f09942918557088e0de429183eb0aae30140b5452384ca15ac2a1837900ea1c0432986df0e061c443f882e78a8601d429185270aba18442e585d50b820b9c26786f28b83088c5f5813d0db61702388c703180a0de2381c7010ca6150c03a848b0ad61fc2380ccb308951bf64eb8dc513b116de26287f085cf1e9466d80c901d203641d183ef0b6d089626a823f0a66089c112846f059e0b5c01141d58cbe0b9c16c81d48def131c26188be8deb319464481e08de71e5433d856b10be09d43b046f189be169a230c4611ab2067c2c28cdd0cbe0b640f345898ad61622371c26f01320462008c4df002115c626a849b0ae11b7e1bc855700061134366c0e519ad0b5616a82408c9f079c11f4471893611c2207c407081d084e109822317c6304441181a30c9d1b2616881e680532f7401446c7898a2082078c7870d4e03c406f83ee84ff0a0c13f87b88d1301c4319467b898e130c4704653898e131446a463386da0caa300c4c711bd178e1b884dc8b4713144f0412d9ab2135c23585330259166e26289a2864f131c26288c6825b04b4193459785060a043d34589898e1dea0c4c6a700d206243c345859abe10d445285330339122e00186d2875f113c245402b983a00aa1c9c52f075d046608c826f88a209ba0fac39303e914962b58d3a87c30f842cb443b8aaa10ea151c539054511866ac8524886b3564230439d886a0e72077c0dd01dd160e01d8c3c8aff113c3fb45298f960a24462452791ae0a243e945238a461f4414488d48a470a0414187aa8a331544299851903cd14763d282231822038431c451985be127216ac53503ea089416a88c903cd139e1b48cee89b71614142827f103d12fe20c84bf191d084e0cd821289a703b42cf44a789861c0221bc17b086d1286250828704fe1f62252c13b017a04e224ac4d30dc6194a247c0a5039a19f21f4c3891a910a5614a83a5850e0a143c743878f2e13143ce42958f220a2440d40ef847e091407781e684b315fc436423584462f8c11a88f117d508d61118be3193a09da0f4c09f037e07a2109c225074907a614a8ca08317))) (q (ReplayFast.packedGroup 6 0x212c4198287098a05e20e4c213033a01d413081c9046e2104253830f108d072607e819d04c220e43c88837042607241448ca91035072613083e5033a21042628075049d05e61f2827681fb084c12b8ca901fa095c0ce824104fe05e442b883310961e4c26482870546216a0bcc55709ae11c4164819d00ea150c130855d106e210c0e486110c2e13242da858b065605e427f427f8d3e20f212bc0fd033a095c120c69504c2090212bc07504ae09841d2884b103a133413bc61510b5095e0ce881b033a01d419b87910512093e30a8846818f0e1c06386c71055031e2b788fb018d09061f5885081fb03f40ce8415195608de42b8261108503f6109823709e610040d383590702022407e4237846e067470283f10e5108de0ce8e05108208dc3528011043908de70283030e91089e29c85910c2a15ac52442218b9616d429c85910c2a14841cd89030fde1a24512421d8aae16cc4bf4213833a112a0efc551076506ae69481ab03bd084647480a50a2108264f98a7712060c3451241ed9912175c643419d98fa06720f4c46d08de133c25841d980ce018c044809503b1079e1fb8ccc83c71e8443c8071105d074e1bc8548833b00040154197833a08fc0cb8354838302ec1bf417582ea23cc2648924836b0ffc60d417983fe12da0bac4cd0996292a03ec2370066222c03e833f012216aa059c88b067d01566be80548137026c05988e282e3208c0b588e48167026c059416b813e06fc33e4129818a0e3c0ba827881f309dc33e829e80a301445e8837b0a2503d616c86c881df28541a340a381461f6a072c39709ed037606e8e5509e90386047809109dd037653b8e3314e502d62b4862681670a0c3da409d8efe076a04dc28905021f7a040c415088101e603c812502362b7a03ccb51023a2baa012c0c50c5609e200bc36f19dd000618d8001002e106467a8d2f05660c9c15781ef06be085c05d80b31ad6323c25f83b7077e2f8c11e8350802f000400b8b4100e5005e3d2800101de1144006801f011617a460982230cca14dc2a6840709620c8437182e880030acc00b87a50422082400082af004a0fec09c864318f210a422140258002005c10687a5004a084a00bcbe3033e0acc6088be30f4a000411e803905f60abc0f7821701760094337808b09ca005c1fd80d9027237641e68350802f1b2c00b402587e6105404e40179a9e12c431d81c10b4a03e2000c0170a9a158c0c88c170002119403c4001802e1e94045800109aa15342b18d9308b6088c29b401786920acc06e808100021e9400b835d004a0914120872304fe02d41a04025802e0374106800109a2020454e8025013602d6284826f1905026e1ae834108ca0bfa012c0dd01021e9400084d1047e14cc13f846e802f037410687a50102005c170809b03a605e406e820d0f4a02042a8801700022a7405a82df05c215443d2823f0a6a14cc13f81ed0fc21424012842681bb020400080dd01ca03841ae80f5056a0b8c0cf81e281eb111c1a040e189621e9411f853304fe1e2206ec7a501020b7c1d48081002e000406e85510169037611f827f0ae102061598c11010208345f1819b03d102d611e808b06a214dc06c80bd080e0eba040c7a5016a12c4000808101ba0902040c0170f4a02d407084b100021b8c0cf80d9017a101c0ad848701ea047c04040f585f6246a070c7a5016a12c4000823f01bb089c37140b5802e2f8c11182410072066c2a8823d0186087406c840711ed005e00087a505aa000400b87a5083630b425880e10dc50206155828b0a29005e0c481e7189500060008c7d18160d4c1108555002e305c0c88d99049e037412b84810559005e000855504420d4c6058c7d002e079404080b50d3218fc203824f01ba2f6a05ac2e706fa00046058353002e02041108555016a22ec24883b909120ba205ac221049e037405a4081844235bc07085f8802f0b9c1be800118fa005c34c8c0b0962020200bc0010aaa08841a98c0b05ce0df400b8c05190a0704000835318fa302c00b8c0501e9005e00b8115844215fa00bc0f9002e141a000c00117c615342b1819101eb118c17b408183820c14243400198220acc08a82e7096203d41be8be3007208f4000808101b205ac21a83ef02520ba20b5c1971afe07941e183cf0271020607c8081003e0bec17140018e4608f401c81b502e203640cf843507de022c29b811709620df424383c5077e12c41be81c902d600020b8c37d080e1b2c082411598220acc173844f17c600e411e819b033e10d418040f598220b9c08a84b1056603d4070854b086a0fbc0b8823d08aa12320b8c4b10a9610d41c8823f01320b445f881290a3104561598c0502e20b9c26c8241048a301423081a3086a045415744d981ea14720f3c23d0afd00065b98b0d164a2d9c5c78001173904560f38227022a13620a0c2df0281148e04c85c90aee197a28cc4b106fa026416881c08a0f08842038678875309141208227013105e61228241055e05e43a884070e190b9e15983a917c6088c60880a105cd09fe13f860687530abc15982110f4a0a4a193c4190a0e0be46b5430b99ba067c193430587521b2a0f6c1ed1af10bfe15a862f05c6142c17dc0a30122085a17cc42b0852026a179c16d11510ba62438ba705f20bec18582ff060a2bfa13ac2e917220bcc13a45158e76) (q (ReplayFast.packedGroup 6 0x1bc2a9867e84b7376c5c4425781a6221a12ac727103609a440f425390ba1cbc134883684a31ccc43082691075093e11d8838844f089c432423b90be09a4398422d8af621b2113c73704d220fa110c735107a09a443140ef81de0df202cc0590ea6175a10bc22d0d5d07d645b81f4816b138405a420f8ad213846a0420d93e2298c3e087ec82d32e8c0b48aa68167106c05984128177004c15982af05160a5c14c80f30176096c3164209903609b439340bb817601341ba821683fb06b40c141ed84d6210c1c2881a83d3043c3fe871883b3154c091825304aa06b433941cb8bea105421d81ad0b8902c631a80b106c60fdc6f0858d00421c620e4c73b04da210a050c09f014213c205fc07b083e336405f815e83632f7c01140bf817e19120d5c98b1081016e6b3860f176614fc67d878b00b506a61b88436803f007c0a2419d9202359a0c5c83704c2212a0b7c071062a2c8a05cc0b90701051e00f81fc825b067c0964127833e1612085c56b06ed041e227812681c70c8c3ba40dd841a1252063c44f067901763a18878809713842d340438172173a01bc21d006e040c00881d90086012c02e406d816212240c1405d8086087401b8011033a155c28284d7096a113c45282c900ea18141f28d67021e184437a85cb15a20e8a025c44f114a0b443c0804b02dd004602180370022113c3fa4011843a06742ab84b50086087401b819d0aae14140278743020608ec227807500220f74104805d021e11bc34d8044802314fc1078011039500de12b81ed043a06742ab84b50352067410e80370086155c25881b103d207242998654806f08740ce8037020e00dc10e8043033a017602e8208806f08740ce8557096a155c10e80e3018e00dc039819d028e135c16480750216062c036861101ba16d42e581ff054e06ac0f086fd00d618ca036c55d1ae6359c3b98a8b15622a7c0368a6c81bb184430b85cb0b1606ac27d84ff01ba371437c40e3818e00dc26b8557083201cc07184b10d5900de0638043006e000a02ec55b07f6043c38c813500621b0400d805c806f08a42aa82bb006e32120d4c1a9018d06ae13b826b062d058e0d5814281c7038c0b140c7843a06742ab80c70969083e3f886150ad639646eb40c7818e07b60c98042836319a4338419387ee064a0a6c39107ee0ec2099c415179607b2083c3e5020d031e063821d0086067403a85570452088409981b1020e053410441b1833a010c10e85570452088403a83e50265051e107826b028e168c50941478992130c4ef4133845204cc0a38539041e06c41358d730c22183c5d9822719860a2c1288a130f062782113c20f049e1d92099c7c3094204cc2ee840d1a1e38aa110c1590caa12d20a6c4d701fa1172099c6bd1c4d031e063821d033a1b4c03a85570216041c3ae834f07ca14fc3f88337098a13343a2410b9bae09ac14740c7843a0674369807502660824063823b0c2a042c28d85410ee62034536814d153d042e11d855d044e1fc430882210215031e0ce821d0266031c104c5570b71031e021810f0aaa133c09980c7031e11ba063c21d033a01d42ab82c90a0a09946b380c70c2104ce133828b043a06743698075026608ec199814704fe156411d85390b0e187c2c58bb30b020f94104427f87ca03720a3c3330aae1fc429f85410d4615d2099c19d0086133c08780fd07f611bc48381470265089e2ae86110fe2089c165832484cf22f402142658aae1b4c25986050a0a15a41f04257843a06743f3424f841e09b4127418f8a62063a128c1b10986132470c8a48849f130c264876c80830b64168804083270e4431a80b1021e18fc1d782d107590596258816482df064c0b7421d8692010a10cc44f01620e441fb82df075a0b6420242138a561a5a025c1bb0095064e1158192818f14e4063414b87220fdc2aa810f029507b62cf85f507220fcc45b821901ed0726005801d0ab613e20c5c6150d661fc20b2c12708d5051e61481ec81fb043c1fd83ae819701cc25840ad995612c2037cd0d1c2234a4730825080c315542418cce8087032c05680fd033a010c030806e819702b42ab8043019601be0ce855701fa01cc02180ad10a208dc42a884b00ea01bc127885a808703f46828042815b010c07e858f02ca09840ce85570d2206740b282610aae03f4039826704ca150c0a380750aba185c30c858b0bce08dc41e88370cc6199c056416584c203f40ce807504fe00ac42082af06be0a2c1ee82371c56211a021c043000603f2030c70f18120fac030406f8a7e216a021c0fd033a01d413f802b04760acc1af81ff07ba010c0b28c0908420874109805b00dd059603a819d01fa09fc015804303160d7c1ee8419005608ec29c81c9053e095c10982ad050a0cc430a861f0c1626d42e985d102c9072649989d311a20a1430a404380560d7c1ee82b303fe08ec2a1826704c20724604874f0e9215741b68042839309842a1802b06be0f7420c823b0aba18442e585d503920a22156c9a1061e269a14fc9bb061e2702109c2131081095e467830f11a50726420825703920c3c0b28956851325b44a9896102ca210213fc1a901f909de15c896084af2584187896482cb1b6c0b28d44839325b4187897082f30d6c63340fd81fa07240bc884c849f157468e864a84270c3c49a41798392067403a879310aa) (ReplayFast.packedGroup 6 0x104008804706860602023c0d30022135c02384a90092126c0698011009e010422780f30342029c604819300f6012a053c10f0aaa19ac16f8675016101ee079844f021e155456a8123106a0b7c0584049808e013c0208c0901a6004423288ef03260124025c05d0966141406a80ba809301ec20f82cf05ae01240af827303b1011e02780d30195010600880470686034c25a8ca90aaa135c027804b089e11a405385bb008215cc0ad40a789ae113c234827d017d012e023801109ae0dcc1a180d3096a32a40a1804b080e051c011826f014d011e00880d3096a135c02780730962113c08080f30936068430680ef06fa011c20385bb00460b7c08240478022013c26b80d3096a01cc080849b034203bc07984b1089e107402380df00460b7c2b083010aaa04c424e8361063904c6007839281df01ec20f8ad501de082c0b2410181a6013c00880730962113c24985bb008219142ad815a81a715542b18c170956064408083bb03060882058c3970ac237441ed40a786fa0ba2027c01100de013c08084b5021e029c08187ad09520684058843b00421b74053804f0022040c0cc81ad0f59029e037804f020212d400880a701e60602053c06f009e040425a8161021e004426b8181003a06643f286f50261013e027822b00220d0c03780a7096a07f425840a784560d0c0cc84d70956058c0dd83bc809f063c2a980a700de0044087804f0f6e12cc069837d016201740ca81b3920e04d2058c0b10431034e08782cd026a242c091404f80de029c1fe804f00ba12cc009837107ee0f740c7844f0aa6004426b85050ad2034c23881a10dd20eca069c4c909ae034c6c28cc90342075c16d40d38592127c23280370daa034a027c18f089e004403780a707fa004c2598505035a048c1cb82df058e0c4405d821b009d06b622780110da2154c16783b2832b115c0c9c605110d02ee05d8892831f029c0c0c2290ca9004e00988ac814f060403780a70969060603782210302060e11d8755045a0dc41138269084a09420c0c06f032212d20adc40702b6155400884d717de06040d08465190a008c66482df0c9209341eb41118a6211440884123889e1b44091830083030df401b8169169608e45b5414389620d0c26b81a108d6050c10941198686008c0d081188223155409185a90045012e26b84b1068617240c080230222012c2ca81b28303135c0d082d908e1059614882aa81e7135c229819908dd035e2128c0f1a89020e0418ce281a7196467780d31a2e0aa440340d38672083453a4083981a3512025c555042d0046008804b0aae020c1fd810f0aca03f401b808d0bf6051c26a80f308de01cc0b240bb90c209ac41d408380961f9c025801100de0d7c1ee80ba8097012c1a480111a9e0c4c36184b5105e01cc1fd810f0aca302410188ad0e32224c09a8659110e132c01683890192035c1f7860b0ba20e8416484f908de127c273804480970d2436980110096087c41785050f4215a406983fb0aca040c10a8203115a020c046c103021e13542b88d8505ae09940c181ad0912177a041c05d00e2132c227836d011a020c55f8677081635940ca849f0301023658d808d1ab6021423b41658fca04d2069c0110692012c0878555031e034c1fd8719026a00b406080fe81e7043c26a816480971b4c25a822d04aa153c2b181b5020215a424f84ab11fe093c3aa84cb0ec217f431882271672012c107842304a6105c1e040cd87e622d2013c4150b89004613380cd002212cc0798827112e131c01340f3907a09b439a401390d209ac4214011819a099c008850511de03ca008c011019a004c13385690a7e11ec25a80730da6013c0b0860511be131c2f84011819a0fac0098011115e359c30b858b032607b44344193819a004447781c88227044c22981f0819b0334133889a82cf11242924151828e205c09a40cd84ce033442240d387ee15940c940cd8022099c18988ad105e224c45880730f42033425a886b02ce05f421282850a7a10cc19685e110f2172c372888701a63512066c0730f4222c44498425050a03340a8816787be0584443415191260c4c0b088870712054435d41618162040c0c94151898e22a2066c3090e7a309c06685e10b3a30cc0a8414b8a8a0582089c26f0b7a16b2046cac50959004600882670966226c41e882704da132c39a8027821e20f441382850026227430a83dd07ca15941d7887f0d4e0872008c2670022136c01385f109960a8c282402784ce004441788450a7a21ac1b888b10626009c043c4df009d00462798113011a155413380870722052c0088c2b03a202c417880f300820a8c28b8294810f0ccc1f580130542021c11488ef041203cc35a82851ace071c41d408787d614e41b882a319de16446a0839f0c461fc407988470d161a1c4188889040208142f0834d02ce147c08b80870d7635ea0a5c4f307220b4c6258571007230ac0e883ef0bb102361338845105e132c142853d06e20c4c458808d110e0f7c13b408d905e0a1426588b1062613cc13f808d029509fe29e8371061209de31184251125099e60b826684d310c46808b3884cf0d242a7819118a2088447f825502021d54116848b04ce128c113426786e2132c107822684770f9c1ef823a821714f408541138226132c261882a84cb0b3c16b8122811b0234384406f8522)))) (q (q (ReplayFast.packedGroup 6 0x1e840be889a81631adc2498740815b0fb40d440ab8a8e13845fa8425107501f620d81f5006a0b4c014807d0c8e02ca054cbb30975021e04380ad0e51021e054808700021cb41418281015502b60548087050e0a14055c7211a0a1c9a054c0870c7a02a41c8863b0bea0b44055873d0a9a159c22c85d88157155c09140a982461cc429d8087000a014c05580870ace12ac39b800500a602a41b4836d0e5e105c21e873f0846151405a40a9810e159c2558737093e001405480528157130c39c40a9841e1cfa043c0a90e6a048c087837109561cdc043849f07ba1ce426e86030bce10c439984250e7d02a60918b4100a5021e672812280ab021c456405380a20154029408780a203fa02acc17009b1cec008804d10ad01460088857000221a40438055115a301460880d901d2088c028868107de039406f864e80a30144609873a80a30004028405580aa0004434408784c61cea041c0cf0105020600881c280db128c2f1406380d2044a02ec0110a910166262814e80af0474161405190d2098c028405580222e92029c0ff115901460088856809b098c12f88690002210a01dc44f09ae0d0c01781df060208a405d401783fe132400b403789721a0a018c1cd0a1a05e42894027814623a43098030801b09bc08c4005804e015c0088005000221044c58026800b1a3c00688db004e12a424f8005007600dc0438ca9052900de2b58011031602a42db4005801a236c013803708b612bc00283dd08860dd41bd8509009a00040d1819b0f4a088c07d802a809b0144026814080a3006400387bf03490136149829b005500ee01680278fba003425484af000a236c451804d00e6014440887e30fda1fe401382cb016217cc2fb85cd0b8e00ea028c00d095e236c25487dd1146013402888a9110e0b2c26284e308920bcc44980b102ae014c06185f680a70c5427e8d1b0161014600684af11b621e2026c00d095e22c201dc4c5029e37141b483dd088500c6247850c804f20443fc83150fc5003608383fb0019003e119806e801b009c002800d087e105400788db006202ac360813a8063009c00786e6805f0adc235402d8002015a013c4cf11b6001421f8415001e1064356802708d200b401d855b027608f40b8402d920e04ea013c005087e236c20a84cf0d5a003c228844f08be013c13a400f800a236c267800f004e00b423580ab0a6614ac01881a7190900b62678027005e2f44289837b07b1009e26784a9004e28345e88054804f009c2808bc900da00b42998243095e009c284813e804f12bc0078005088604bc1228027191204fa013c005001e110c097824511b610040ac8d6b095e133c632846f0a6601bc0aa82b3016e21ec013400f899e003c25482c100b1003e00288db099e014423580ab08a200c4029808105b500160078429009a001402e82f90cb6052202ec8db001e013400281bd0846018c0ad805c80c7018c267850f001e013400284290c82319c65081bd00dd018e2678bce800b15443d6844f020612a446d84cf00c6167c2e4800480c700f422782db1992156c615863701750136214842b099e0294026837b0b260152026c1bd085210ac052807311b6133c026829d0af207dc21c850e801f236c0de80dd001e3564037400f91b6003c0de80dd00e6133c2d080630fd202b2031c0630036001c00c84a902061eb40a381a505b6045401540dd80e6022403380dd000e006400081a5043a1a120afc0011b2d056e17c805682a31bec2854149899e02b6286850f087212a425780ac828f019434e865d0e261b840b786fe80bb1bbc02e88b0828711442374141855601ba09fc2b300dd04ce0c381bf039e2cc2098c1170247018400080a6821f043c0008651014d0446008885a821f194403041078ace041c053c011068a029a083c5670203000403040ff802208da07ec84109261bda079ca0d027101060f5804081df33c45e888f481bf026407f40d587860ee423f40d3862a0b7201dc19f0d5a0c2c01d8d8a8197130c2a38425085d020e0bd808281930044423825f10b50106111804081870524375400b80161d6a05fc25b1bb61f1a05dc01b02820c02041c3e3010502c62628706814f21642088844811b06840cc8022810f0044225407b833e01be008844c80db133c036846f18523224287406d98622f4428740618022074a02ec8a9114605b43d44057802200aa027c3651906142a025c39105a20b642ec4049878e0f345ef4047831a03e40fc8ca0808303e40f78ca0804f05ac0a288228043023c63740138afa01e2008c7af0026004422780568027004463e83530336044409f40118022008402084d7002610641fd810f01fa1c640f4869b18ca02dc221815f03ba08a413980608027011c00880210082135c024804f0952010401083fb00220d2410f80470092043c26b804f004e064c24f805d0a0a02ec009804b0daa0f940ce80c90269013e08783fb089e072c0d9846880970db426480210082087c1a480bb0ada127c0138659010e3502013c027045601b2024c10f07f6113c2a9821f019a1b440468199026a242c1d940478022008402084d707f6043c07e813302a10106008802109ae0e340108d4f00de12d2010c0d3009e01cc0248011008e135c020810f020e013c0698767034210ec010834318121554441866b01860b7c0fd86b08093) (q (ReplayFast.packedGroup 6 0x3414011849302ae004402c8151034206642278d05006a124c1be83b501761d1c24f8037016e0b2c03b4037814a00dc43f80cb01d102ee22784650176305203bc31501c62dfc18e836101ad01660ab8d05006a008c24984d70162243c6c282c902a2127c05b805903fe076c0f082b100ee09c464240b7820e03fc08b80cb0155016624f831500b216fc2e385d30c0613fc05980b71c960502058c4c10162008c1fa416b862a00d20acc0591bd60562056c0ad01f905a608384df0155059606f856902c503666b280d882c701f4036805d0cc203f20b0c38b01460e0a0adc4a300a5056626186d8825b154446140838a7a020c560402380f604b4003401b8046006a004c0230011020e0118082815b008c05640b1804602c20abc02311450556011861a82a7008c0f140bf804602fa04dc023013505460118168829f008c0ba414b8046080a01fc023007d052601186b6828f008c18941418046054a09fc0230e8104ee01186ee8267008c370413180461afa097c0230cb90486011871a8233008c38f41178046269208ac02311e5044e0118954821f008c4f141078046292a07fc023147103f601187a081f7008c3f140f58046200a077c023102903a601189b281cb008c44d40df804622c206ec0230d090366011891681a3008c49440c980461a7205bc023154d02d60118a1a8167008c55e40ab8046293a052c02314f10286011898e8103008c40c407d804621e203ac023118101b6011882e80c7008c3e3405d8046211202dc02310d501460118858809b008c3e7403b8046221a01bc02314e900d645480238022008a017c41b140100b61fb8c80804f04241e781b0804701d401681ab005a19b42ab806f004e0204011805b00a5008e01681ab004e155c040853f00ea157430b85ed0c2214e40778073004602ac27182ef097a091c40e85890f25008e267800d089e040c254802f0b6230ac0e88023030a113c31c86570aa2126406888f9079204d2013c557005a01bc1208027001900c60188861000200d460b800c806300dc01880dd04c6304c04340379076097406e4035912600d406c8001107500d600881c5112500ae111802a8053001c01484cf00fa0b4c01a80eb016500c60188037112500c606c8031107500de60b8087009a00c601d819f09ae356406f803b006e00c4028801f152501460188b4100a100c601d819f1ab2089401d801100020174031803110f9018e264886e80bb127c251876b111900c629d88950ad200c42c886310076017403680631452266c6d489d880c714ec1b682cb08ea358c0ff806b035d017601b889280770004008803b006e22540188893104a014442788610996151c1468263010e032443e853b0e16137c447403b806e2d044494037800200440e24031806221841418798806300043cc8287107500ae622806080130004008800910d5009e1fd80b680370044000886b003612c200fc07b0a95006e00482a100dd002600288590012134c44982a111620a3444d84250062187460283088013152c1508b41002200ac43580090a762d0403980110056026c45188b11152216438e882e8013133c00d801100562d0402e88870022088c1c784cf0af21e945a08073000a018c07681d50a460e54004803702660ca400f401b813e0284072400d809a021a003c07b068632a400284d7000e02d400d85350a5e14cc11482310e8e00bc006804b174e158c207401b804e05cc654807b0686001c26b803b00360d6405288e90d0615e200dc07b068632a40138007007605cc1088367065e03ba003c067000e006c04a87af012502d603d8c6301dd00c6451889b116202d40a54027802232a403d84d7004e040c3b385310a6614ac228804f07b603a4094402780f6001426b80f50f7e00ec01881b901f61efc0d08ca900f6135c0908027073900c603d80f50f7e00ec26b803100f61efc01d81a1068632a400284d7012603ee13780370af103d60d0807b068632a410381cd01f214d429785330e8e024c15a83db09d609ec06280e998c601ba049c0f90a6614bc1d98093073901ee2578ca900f603a2077cca900dd03a62578ca917c601ba06fc12701be03d40cb40e582a2143206fc2d10285010e267846b000a2f4402180ee80830e2c02040c9880603b467e40b78676339400280c9085610a405b813b027212941e580df0d8a0e0437287e51bbe15c206fc4010fca041205bc2af056607bc05b8c7510250326002833b19ca0bb421f84430aee0acc34d8dd9021222041ab8e69102e04ec61480c881bb004442740d98022098442740d7857a0b1424e40d18aa2361a064cbd108e102b612b88448157004438240a786ae0352041c9550f8e01c44604029892e00a2036c4d7033e07ca023c223008d0136053811701a201341b8806d0106097c098854d0ac6127c59d883f015a20dc26480aa815b03f4055c0ab108d01b6041825f0f22029c09881171082034402680ad0bca162c03680c881a32d0409840c9967620fa053c08304be04c46a7883c8107029c6a780a703220344008885101922134041884e81a3029c06e80110f26140c425885106d6004406480d919ca0f740c8884d01a2035c42740dd9a9e029e08b80a681b3004441940cf8322048a061c1911812048a00fc39d003e09ea01ec02302421dc2004c009007a145c0a240b590d6) (ReplayFast.packedGroup 6 0x3c659805c8007001400480030676048a004c005000600542bb8031006a133c26a80590016006c29d8017003a002408080a0803b0a0405a401780b2005c140805a802f0054267853b006a15ac26a80b10b22187c31885ef003a005c0088036802f0e2429d80af027a005a00ec015099e015200bc31501a616bc660400b801608cc0c98005002a133c02c82850a7a000c2bb8031006a15ac26a80b10c16161c2ed858b02460fec022843f06d2108c1f4810702d2017c08740098ad6002c1fd80b3014a02ac21f874d084600c42e983e8800b005c0028009001600440288233017e00c400c801d01ca1ddc2b6838907be13b200ec2330159006603684c70069005e029801100121a3406f803509be130c06f80170a8e014200bc009046602fc29e8c490e15002602e800100ba002400b809b0296085400c401b801600ea00cc157044600d40a3813f007e13a4563861f176617bc3c280de802f017411186570176022a004c0bb00ba088c004817f0206113c31280988013002402e400b8322002c2cf8c4b00320df40a88017019e0fdc45981e70aee00c416c82d1003611ac00e8035063e031c5cb83ef062a04ca00dc0210016033c0f382d105b200c41fb8c09002e06442cf8c4b003205441be801b033204d40868109028a00a40ae8b69173a10245cb401b8042002c06781e705b2302400b81910b3e312c00c815106fa009c000801b0349009e0a5821516ed0086032800b019e079c22f82d105b200640c8839102b6055c2a885d8803b002c06788b30aee0fdc00b846b018e193200bc1910016005c4598122802f0644005801708ca008200bc5770322006400e801708e100760c8800b189601f200bc4590066127c016801d0322006400b8121096215440254017859206440058027006215b42cf8c4b003205442648017107a14f4143802b19de07fc31040178322002c01380310ada10742cf8c4b003205441be802f00ba188429e8287002d00be2b680bf010600ba019c191001600c420e8577093e167c625801902a203ec0778471059202040ac8034803b00c420e85770322002c2cf8c4b00320544008806b003a03ec02680ef01ea132423882c905b20cac03f82b10b7e020414580a8803b06442bb801908e206440058027083a15dc00c8c4b07220b646ad807f013a017415881b70a7a0a1c1388657003900be0b585ea805b002c0c8806f004f03740ea40198016033c018856d003201ec0c880731896009c23282c90b3e1c5c06040278016079c06740198016064400c802183ce048a00cc19100320fdc091401985b2133c2e4800b1896167c0c881230032117c02180210aa20c6401381770859009e005859f099e172400c839117be312c00883d507a2009c0338089012a173c0af80928043002c625859f099e172416c81910246006422f8043026e002c2cf84cf0b920b6466381911896048c00c8109005a1ae401081c109e21a0a016c03100e6133c2e4856d0592025c291808d018100a60248be108590066267810311ea013c22980c7075e39a45f0810d0859002e0c881230032002c0c886e501b600b416482d1005200bc046811900ca04cc090803500620db40ac402f87220644005801918121b94016802908ce119407680850b6200bc506808f0122195c2778157007e056c01c402f8032002c016846508ce03b41c8819118121b9416880290b6202141fb865702ae056c0a98acd16520c1c17a8b2519062c7a00cc0190053002c65540198032039c06740198322006403080ed00dd00660c8801902460fdc09c81910032048c00580c3191a0fdc0c8802902a200b4164800119121da40b24029888a0f4c05c81388033030c008802f021a02f42968191006a002c008802f005a0b44075812b01da0fdc01480bd072200cc00c822f066a00f432b83cf017e356c09d815700620c7c034807500e2018c085808080eb044c055853d00ed01c618a807116422b2c17a8b1c80d3064403a80d102160452019c56b005a0b440c8839900ce04cc0978031062a00cc06484d7013900ce05d853d046900be05e80c50c5618a46f2809f01ee0b6413c8533114a11f2014c0bd002201a40c484d501ce033435380f10c520fbc0148033106a00ba060c15502c500e60a98b2c803b0524065400b872215dc1d583a7001600741d681430a66114c00880250c26053200ec00b017a0eac2bb8039003a11a4299861307dd0076005841d0022006c00e8693000203b411e8128803b002c20e8039017a0e9c1d5841b082a06441c8812700f61aac6c0837d0962041416f80dd004d002e0c883a7075e002c1d5857708d211bc20a83910962154447e812d07aa030417882e10695006e00e822f17da061c33e814480170eac3d6857708de1074234807b074e006c0cd800b00de34d409c401b80361a4a065c157019600d2015c0d901fd00565e1807300560e3401882bf00760164011814f0002054400a828501ca037c29d856d07be1094311401582261a440508015107900ae02d801100a20974015805c819700fc0b340bb8f4a04c205bc00100b901de271854502ce16bc3854015884a0b2c00a4059804601b201bc0ab02d2043c3d18116804732cc02e800f0062163c6828493004600dc2a8805902ad00de6828023092600dc2398059807e13a41be815108e612c40ad8ba0806f))) (q (q (ReplayFast.packedGroup 3 0x445728adb048e2b7c5a0816080130b9417e800915c62b6c06a824701462b7a004c24b04922bec57c80a301a9001e001855f044600040088047000e2b6402b811100120b9457781e5090a035457b83630146004c57a400980060004008804715d2088c57880a715de0024429847915ee1404070835b07f20e0a004c4ab0005001e17e82eb023a2d540538b56800b047c0434003800a02dc004814700060a1c07e4003802214f400385910c62001400182af01be0144145854719f600d2001c00500a632a40014005800a000a004c0230005001e00c8009001608cc003400b8012017400f80188013014c2618034800b) (ReplayFast.packedGroup 2 0x1e111823f00020044232800f02520964043876f000200440048849044608fc12c8087000e049408d82a9054a2b7402080788013088c11f846500020044023800f02520964043876f00ae0024003812515ca002c2318dc08017021c09280010022011c12c8057044604a4005400f87fa000a005c0030002)) (q (ReplayFast.packedGroup 1 0x3460b80028003000c3288223047e066c0cf80110002001c0058005001206fc07c400b800630441118011182e0092004c08f01e5001600382590009) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23222 : (runProg 6 (evenMask 217) (s23222,get4 s23222 0) p23222).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h93 h94 h100 h107 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23222 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z5039,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1186,Z5633,Z1186,Z1186⟩,Z2281,Z3830⟩,⟨⟨Z296,(R (R Z5152 u20 20) u84 84),Z296,Z296⟩,⟨(R u62 Z1515 62),(R Z5821 u109 109),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2643,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨Z492,Z5275,Z492,Z492⟩,⟨(R u36 Z1833 36),Z6859,(R u36 Z1833 36),(R u36 Z1833 36)⟩,Z2910,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨Z779,Z5410,Z779,Z779⟩,⟨(R Z2079 u100 100),Z7808,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R Z3233 u64 64),Z4887⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5062 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1265 121),(R Z5713 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2396 u109 109),Z3874⟩,⟨⟨(R u71 Z331 71),(R (R Z5184 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1606,(R Z5847 u117 117),Z1606,Z1606⟩,Z2671,(R Z4252 u127 127)⟩,⟨⟨(R u28 Z558 28),(R Z5308 u117 117),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1923 u109 109) u117 117),Z7023,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u57 Z2943 57),(R (R Z4733 u20 20) u84 84)⟩,⟨⟨(R u114 Z909 114),(R Z5460 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z2161 u46 46),Z7848,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3469,(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5084 u20 20) u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5745,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R (R Z2504 u80 80) u128 128),Z3988⟩,⟨⟨(R u65 Z421 65),Z5206,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1701 65),Z6081,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2772,(R Z4311 u127 127)⟩,⟨⟨(R u93 Z628 93),(R Z5348 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1972,Z7123,Z1972,Z1972⟩,(R u57 Z3020 57),(R Z4776 u109 109)⟩,⟨⟨Z1076,(R (R Z5487 u109 109) u127 127),Z1076,Z1076⟩,(R u107 Z2222 107),Z3672,Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1398 28),Z5771,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u114 Z2598 114),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z476,Z5244,Z476,Z476⟩,⟨(R u107 Z1808 107),Z6756,(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2830,Z4548⟩,⟨⟨(R Z703 u94 94),Z5379,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u71 Z2019 71),Z7258,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3118 u122 122) u128 128),(R Z4830 u109 109)⟩,⟨⟨(R Z1128 u94 94),Z5605,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2254,Z3759,(R Z4990 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5048,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1217,(R Z5637 u127 127),Z1217,Z1217⟩,Z2310,Z3837⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 Z1520 62),(R Z5830 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2649,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨(R u107 Z523 107),(R (R Z5288 u109 109) u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u36 Z1837 36),Z6867,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2923,Z4665⟩,⟨⟨(R u65 Z845 65),(R (R Z5414 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2089 57),Z7816,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3325,(R (R Z4900 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5068 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5727 u109 109),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u107 Z2432 107),Z3878⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1623 28),(R Z5851 u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u114 Z2693 114),Z4274⟩,⟨⟨(R u28 Z566 28),(R Z5312 u127 127),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1949 u46 46),Z7032,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2948 57),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),(R Z5465 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2177,Z3534,Z4924⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5089 u20 20) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z1347 28),(R (R Z5749 u117 117) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u57 Z2518 57),(R Z4020 u109 109)⟩,⟨⟨Z440,Z5212,Z440,Z440⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,(R u62 Z2786 62),(R Z4366 u127 127)⟩,⟨⟨Z657,Z5363,Z657,Z657⟩,⟨Z1976,Z7158,Z1976,Z1976⟩,(R u57 Z3033 57),Z4788⟩,⟨⟨Z1100,(R Z5493 u127 127),Z1100,Z1100⟩,(R u107 Z2230 107),Z3707,(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5124 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z1406 28),Z5780,(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R (R u114 Z2607 114) u122 122),(R (R Z4128 u20 20) u84 84)⟩,⟨⟨Z480,(R Z5260 u109 109),Z480,Z480⟩,⟨(R u36 Z1821 36),(R Z6780 u80 80),(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2872 u117 117) u127 127),Z4563⟩,⟨⟨(R u7 Z719 7),(R Z5392 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2030,Z7390,Z2030,Z2030⟩,(R u62 (R u57 Z3125 57) 62),(R Z4851 u109 109)⟩,⟨⟨(R u7 Z1149 7),Z5610,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2258,Z3763,(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5052 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1228,(R Z5646 u127 127),Z1228,Z1228⟩,(R Z2319 u46 46),Z3859⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5169 u20 20) u84 84) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1580 93),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2659,(R Z4222 u109 109)⟩,⟨⟨(R u107 Z535 107),Z5293,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1871,Z6893,Z1871,Z1871⟩,(R Z2929 u128 128),(R Z4715 u117 117)⟩,⟨⟨(R u65 Z853 65),Z5432,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7828,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3353,(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5731 u109 109) u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2475 u46 46) u64 64),Z3882⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5865 u117 117) u127 127),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R (R Z2717 u84 84) u100 100),Z4287⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5320,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1954,(R Z7071 u80 80),Z1954,Z1954⟩,(R u121 Z2961 121),(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5470,(R Z964 u84 84),(R Z964 u84 84)⟩,(R Z2186 u122 122),Z3570,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5095 u20 20) u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1388 u92 92),(R Z5761 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u121 (R u114 Z2541 114) 121),(R Z4046 u127 127)⟩,⟨⟨Z456,Z5219,Z456,Z456⟩,⟨(R u114 Z1746 114),(R Z6733 u80 80),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u126 Z2812 126),(R Z4524 u109 109)⟩,⟨⟨(R Z675 u46 46),(R Z5369 u117 117),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u7 Z1995 7),(R Z7193 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4798 u127 127)⟩,⟨⟨Z1108,(R (R Z5505 u117 117) u127 127),Z1108,Z1108⟩,(R u107 Z2236 107),Z3713,Z4980⟩⟩,⟨⟨⟨Z267,(R (R Z5141 u20 20) u84 84),Z267,Z267⟩,⟨(R u93 Z1484 93),(R Z5784 u117 117),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R u114 Z2612 114) u122 122),(R (R Z4140 u20 20) u84 84)⟩,⟨⟨Z484,Z5265,Z484,Z484⟩,⟨(R u36 Z1825 36),(R Z6788 u80 80),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4633 u109 109) u117 117)⟩,⟨⟨(R u71 Z745 71),(R (R Z5396 u109 109) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z2047 36),Z7604,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u62 Z3190 62),(R Z4858 u127 127)⟩,⟨⟨(R u71 Z1165 71),Z5615,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u36 Z2262 36),Z3803,(R Z5029 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5056 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1233 u84 84),(R Z5651 u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,(R u126 Z2390 126),Z3863⟩,⟨⟨(R u71 Z327 71),(R (R Z5175 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1585,(R Z5843 u117 117),Z1585,Z1585⟩,Z2663,Z4242⟩,⟨⟨(R u28 Z549 28),(R Z5297 u127 127),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1898,Z6927,Z1898,Z1898⟩,(R u57 Z2936 57),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u114 Z897 114),Z5454,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7844,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3443,(R (R (R Z4913 u20 20) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5078 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1302 28),Z5736,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2482,Z3974⟩,⟨⟨(R u71 Z367 71),(R Z5200 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1694 65),(R (R Z5870 u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2741,Z4303⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5342,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1959,(R Z7077 u80 80),Z1959,Z1959⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4764 u20 20) u84 84) u117 117)⟩,⟨⟨(R u93 Z1051 93),(R Z5483 u109 109),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u107 Z2217 107),Z3645,Z4937⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z5100 u20 20) u84 84),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1392 u92 92),(R Z5766 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u114 Z2589 114),Z4095⟩,⟨⟨Z469,(R Z5239 u109 109),Z469,Z469⟩,⟨(R u114 Z1758 114),(R Z6749 u80 80),(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u126 Z2818 126),(R Z4540 u117 117)⟩,⟨⟨Z687,(R Z5374 u109 109),Z687,Z687⟩,⟨(R u71 Z2012 71),(R Z7198 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u28 Z3081 28),Z4810⟩,⟨⟨(R Z1123 u94 94),(R Z5600 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u107 Z2240 107),Z3738,Z4986⟩⟩,⟨⟨⟨Z291,(R (R Z5146 u20 20) u84 84),Z291,Z291⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5788 u127 127),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2632,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z488,Z5270,Z488,Z488⟩,⟨(R u36 Z1829 36),Z6809,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R Z2899 u64 64),(R Z4638 u109 109)⟩,⟨⟨(R u71 Z751 71),Z5401,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2072,Z7798,Z2072,Z2072⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z4879 u109 109) u117 117)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5628 u109 109) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2274 107),Z3823,(R Z5034 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5040,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1197,(R Z5634 u117 117),Z1197,Z1197⟩,Z2284,Z3831⟩,⟨⟨Z297,(R (R (R Z5153 u20 20) u84 84) u117 117),Z297,Z297⟩,⟨(R u62 Z1516 62),(R (R Z5822 u109 109) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2644,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R Z515 u43 43),(R Z5276 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u36 Z1834 36),Z6861,(R u36 Z1834 36),(R u36 Z1834 36)⟩,Z2914,(R (R Z4647 u109 109) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z5411 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2081 u100 100),Z7810,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R Z3234 u64 64),(R Z4888 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5063 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5715,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,Z2401,Z3875⟩,⟨⟨(R u71 Z332 71),(R (R Z5185 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1611 28),(R Z5848 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u36 Z2672 36),Z4254⟩,⟨⟨(R u28 Z560 28),(R (R Z5309 u117 117) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1924,Z7025,Z1924,Z1924⟩,(R u57 Z2945 57),(R Z4747 u117 117)⟩,⟨⟨(R u114 Z910 114),Z5461,(R u114 Z910 114),(R u114 Z910 114)⟩,(R Z2162 u46 46),Z3471,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5085 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5746 u127 127),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R (R Z2505 u80 80) u128 128),Z3990⟩,⟨⟨(R u65 Z422 65),(R Z5207 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1703 65),Z6513,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2774 62),Z4318⟩,⟨⟨(R u93 Z631 93),Z5349,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1973,Z7145,Z1973,Z1973⟩,(R u57 Z3022 57),Z4777⟩,⟨⟨Z1077,(R Z5490 u117 117),Z1077,Z1077⟩,(R u107 Z2223 107),Z3674,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5120 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z1400 28),Z5772,(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R u114 Z2599 114),(R (R Z4125 u20 20) u84 84)⟩,⟨⟨Z477,Z5245,Z477,Z477⟩,⟨(R Z1814 u100 100),Z6757,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2836,(R Z4550 u127 127)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5380,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u71 Z2021 71),Z7263,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),Z4831⟩,⟨⟨(R u7 Z1139 7),Z5606,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2255,Z3760,Z5010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5049,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1222,(R Z5643 u117 117),Z1222,Z1222⟩,Z2313,Z3840⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5165 u20 20) u84 84) u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1553,(R (R Z5831 u109 109) u127 127),Z1553,Z1553⟩,Z2652,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨Z525,(R Z5289 u109 109),Z525,Z525⟩,⟨(R u36 Z1838 36),Z6874,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R Z2925 u128 128),Z4667⟩,⟨⟨(R u65 Z847 65),Z5415,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2091 57),Z7823,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3335,(R Z4902 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),(R (R Z5728 u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2434 107),Z3879⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5852 u127 127),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R u114 Z2694 114),(R Z4283 u109 109)⟩,⟨⟨Z574,Z5314,Z574,Z574⟩,⟨(R Z1950 u46 46),Z7035,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2955 121),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z954,Z5466,Z954,Z954⟩,Z2180,Z3564,Z4926⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5091 u20 20) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z1349 28),Z5750,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u57 Z2524 57),Z4022⟩,⟨⟨Z450,(R Z5214 u109 109),Z450,Z450⟩,⟨(R u36 Z1723 36),Z6725,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u62 Z2787 62),(R Z4438 u109 109)⟩,⟨⟨Z658,(R Z5365 u109 109),Z658,Z658⟩,⟨Z1977,Z7163,Z1977,Z1977⟩,(R u121 Z3046 121),Z4789⟩,⟨⟨Z1102,(R Z5499 u117 117),Z1102,Z1102⟩,(R u107 Z2233 107),Z3708,Z4953⟩⟩,⟨⟨⟨Z247,(R (R Z5125 u20 20) u84 84),Z247,Z247⟩,⟨(R u28 Z1407 28),Z5781,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R (R u114 Z2608 114) u122 122),(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z481,Z5261,Z481,Z481⟩,⟨(R u36 Z1822 36),(R Z6784 u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2873 u117 117) u127 127),(R Z4575 u117 117)⟩,⟨⟨(R u7 Z720 7),(R (R Z5393 u109 109) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z2041 36),Z7557,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u62 (R u57 Z3129 57) 62),Z4852⟩,⟨⟨(R u71 Z1158 71),Z5612,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u36 Z2259 36),Z3787,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5053 u117 117) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1229 u84 84),(R Z5647 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2320 u46 46),Z3860⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5170 u20 20) u84 84) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u93 Z1581 93),(R Z5835 u109 109),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2660,(R Z4224 u109 109)⟩,⟨⟨(R u107 Z538 107),(R Z5294 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1873,Z6894,Z1873,Z1873⟩,(R Z2930 u128 128),(R Z4716 u117 117)⟩,⟨⟨Z859,Z5433,Z859,Z859⟩,⟨(R u121 Z2117 121),Z7833,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382,(R (R Z4906 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5073 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1288,Z5733,Z1288,Z1288⟩,(R (R Z2477 u46 46) u64 64),Z3883⟩,⟨⟨(R u71 Z363 71),Z5195,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5866,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,Z2720,Z4288⟩,⟨⟨(R Z594 u80 80),Z5324,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1955,(R Z7073 u80 80),Z1955,Z1955⟩,(R u121 Z2962 121),(R (R (R Z4760 u20 20) u84 84) u109 109)⟩,⟨⟨(R Z966 u84 84),Z5471,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z2187 u122 122),Z3606,Z4934⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5097 u20 20) u84 84),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1389 u92 92),(R Z5763 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u121 (R u114 Z2542 114) 121),Z4058⟩,⟨⟨Z459,(R Z5221 u127 127),Z459,Z459⟩,⟨(R u114 Z1755 114),Z6740,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u126 Z2813 126),Z4526⟩,⟨⟨(R Z677 u46 46),Z5370,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u7 Z1997 7),(R Z7194 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3059 121),(R Z4805 u109 109)⟩,⟨⟨Z1114,(R Z5507 u127 127),Z1114,Z1114⟩,(R u107 Z2237 107),Z3733,Z4981⟩⟩,⟨⟨⟨Z287,(R (R Z5143 u20 20) u84 84),Z287,Z287⟩,⟨(R u93 Z1487 93),(R (R Z5785 u117 117) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2613,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z485,Z5266,Z485,Z485⟩,⟨(R u36 Z1826 36),(R Z6789 u80 80),(R u36 Z1826 36),(R u36 Z1826 36)⟩,Z2878,(R (R Z4634 u109 109) u117 117)⟩,⟨⟨(R u71 Z746 71),Z5398,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2059,Z7625,Z2059,Z2059⟩,(R u62 Z3192 62),(R Z4864 u117 117)⟩,⟨⟨(R u71 Z1167 71),(R Z5616 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2269 107),Z3805,(R Z5031 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5057 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1234 u84 84),(R Z5652 u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,(R u126 Z2391 126),Z3866⟩,⟨⟨(R u71 Z328 71),(R (R Z5176 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1590 93),Z5844,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2664,Z4244⟩,⟨⟨(R u28 Z552 28),(R Z5303 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1920 u117 117),Z6987,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u57 Z2938 57),Z4724⟩,⟨⟨(R u114 Z899 114),(R Z5456 u109 109),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z2157 u46 46),Z7845,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3446,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5080 u20 20) u84 84) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1313,(R Z5737 u127 127),Z1313,Z1313⟩,Z2491,(R (R Z3978 u20 20) u84 84)⟩,⟨⟨(R u71 Z370 71),Z5201,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1695 65),(R (R Z5871 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2743,Z4304⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R Z5344 u109 109),(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1961,(R Z7081 u80 80),Z1961,Z1961⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4765 u20 20) u84 84)⟩,⟨⟨(R u93 Z1054 93),(R (R Z5484 u109 109) u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u107 Z2219 107),Z3656,Z4939⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1393,(R (R Z5767 u109 109) u127 127),Z1393,Z1393⟩,(R u114 Z2590 114),(R Z4107 u117 117)⟩,⟨⟨Z470,Z5240,Z470,Z470⟩,⟨(R Z1760 u100 100),Z6751,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2825,Z4541⟩,⟨⟨Z696,Z5375,Z696,Z696⟩,⟨(R u71 Z2013 71),Z7218,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u28 Z3091 28),(R Z4812 u127 127)⟩,⟨⟨(R Z1124 u94 94),Z5601,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u107 Z2241 107),Z3739,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z293,(R (R (R Z5147 u20 20) u84 84) u127 127),Z293,Z293⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5818 u109 109),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2634,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z489,Z5272,Z489,Z489⟩,⟨(R u36 Z1830 36),Z6811,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2900 u64 64),(R Z4639 u109 109)⟩,⟨⟨Z771,(R Z5402 u127 127),Z771,Z771⟩,⟨Z2076,Z7799,Z2076,Z2076⟩,Z3228,(R Z4880 u109 109)⟩,⟨⟨(R u71 Z1174 71),(R Z5629 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u107 Z2275 107),Z3826,(R (R Z5035 u109 109) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5041 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1198,Z5635,Z1198,Z1198⟩,Z2287,Z3833⟩,⟨⟨Z298,(R (R Z5154 u20 20) u84 84),Z298,Z298⟩,⟨(R u62 Z1518 62),(R (R Z5828 u109 109) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2645,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R Z518 u43 43),(R Z5285 u109 109),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u36 Z1835 36),Z6864,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2916,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5412 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2082 u100 100),Z7811,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R Z3235 u64 64),(R Z4894 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5065 u20 20) u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1270 121),(R Z5716 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2404,Z3876⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z1612 28),(R (R Z5849 u117 117) u127 127),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u36 Z2674 36),Z4262⟩,⟨⟨(R u28 Z563 28),Z5310,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1945 u46 46),Z7029,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2946 57),(R Z4750 u127 127)⟩,⟨⟨(R Z911 u84 84),Z5462,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2171,Z3505,Z4921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5086 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5747 u117 117),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R (R Z2506 u80 80) u128 128),Z3998⟩,⟨⟨(R u65 Z424 65),Z5209,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),Z6515,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u62 Z2780 62),(R Z4338 u109 109)⟩,⟨⟨(R Z647 u109 109),Z5350,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1974,Z7147,Z1974,Z1974⟩,(R u57 Z3029 57),(R Z4780 u117 117)⟩,⟨⟨Z1078,Z5491,Z1078,Z1078⟩,(R u107 Z2225 107),Z3675,Z4949⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5122 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z1401 28),(R Z5773 u127 127),(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u114 Z2602 114),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨Z478,(R Z5246 u127 127),Z478,Z478⟩,⟨(R u36 Z1819 36),Z6759,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2840,(R Z4552 u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z5381 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2022 71),Z7264,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),Z4835⟩,⟨⟨(R u7 Z1143 7),(R Z5607 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u36 Z2256 36),Z3761,(R Z5013 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5050 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1223,Z5644,Z1223,Z1223⟩,(R Z2316 u46 46),Z3854⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5167 u20 20) u84 84) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1560,(R (R Z5832 u109 109) u117 117),Z1560,Z1560⟩,Z2655,Z4210⟩,⟨⟨(R u107 Z526 107),(R Z5290 u109 109),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u36 Z1840 36),Z6876,(R u36 Z1840 36),(R u36 Z1840 36)⟩,(R Z2926 u128 128),(R Z4711 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5416 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2093 57),Z7824,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3337,(R Z4903 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5070 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),(R Z5729 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2451 u109 109) u127 127),Z3880⟩,⟨⟨(R u7 Z342 7),(R (R Z5190 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5863 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2697,(R Z4284 u109 109)⟩,⟨⟨Z576,Z5316,Z576,Z576⟩,⟨Z1951,Z7036,Z1951,Z1951⟩,(R u121 Z2956 121),(R (R Z4755 u20 20) u84 84)⟩,⟨⟨Z958,Z5468,Z958,Z958⟩,(R Z2183 u122 122),Z3566,(R Z4929 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5092 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1381,(R Z5751 u127 127),Z1381,Z1381⟩,(R u57 Z2525 57),(R Z4033 u117 117)⟩,⟨⟨Z452,Z5215,Z452,Z452⟩,⟨Z1743,Z6729,Z1743,Z1743⟩,(R u62 Z2792 62),Z4462⟩,⟨⟨Z663,Z5366,Z663,Z663⟩,⟨(R u7 Z1987 7),Z7166,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 (R u107 Z3047 107) 121),Z4792⟩,⟨⟨Z1103,(R Z5502 u127 127),Z1103,Z1103⟩,(R u107 Z2234 107),Z3710,(R Z4962 u117 117)⟩⟩,⟨⟨⟨Z263,(R (R (R Z5126 u20 20) u84 84) u127 127),Z263,Z263⟩,⟨(R u28 Z1410 28),(R Z5782 u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R u114 Z2610 114) u122 122),(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z482,Z5263,Z482,Z482⟩,⟨(R u36 Z1823 36),(R Z6785 u80 80),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2875 u117 117) u127 127),Z4579⟩,⟨⟨(R u7 Z723 7),(R Z5394 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z2042 36),Z7598,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4855 u117 117)⟩,⟨⟨(R u71 Z1161 71),(R Z5613 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u36 Z2260 36),Z3789,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5054,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1230 u84 84),(R Z5648 u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,(R u126 Z2386 126),Z3861⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z5171 u20 20) u84 84) u109 109) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1582 93),(R (R Z5836 u109 109) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2661,Z4226⟩,⟨⟨Z540,Z5295,Z540,Z540⟩,⟨Z1879,Z6924,Z1879,Z1879⟩,(R u57 Z2933 57),(R (R Z4718 u117 117) u127 127)⟩,⟨⟨Z864,Z5436,Z864,Z864⟩,⟨(R u121 Z2119 121),Z7834,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384,(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5075 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z1291 28),(R Z5734 u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2478 u46 46) u64 64),Z3884⟩,⟨⟨(R u71 Z364 71),Z5197,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1689 65),(R Z5868 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2731,(R Z4299 u117 117)⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R Z5326 u127 127),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1956,(R Z7074 u80 80),Z1956,Z1956⟩,(R u121 Z2963 121),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5472 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,(R Z2188 u122 122),Z3620,Z4935⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5098 u20 20) u84 84) u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1390 u92 92),(R (R Z5764 u109 109) u117 117),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u121 Z2547 121),Z4082⟩,⟨⟨Z460,Z5236,Z460,Z460⟩,⟨Z1756,Z6741,Z1756,Z1756⟩,(R u126 (R u114 Z2815 114) 126),Z4528⟩,⟨⟨Z683,Z5371,Z683,Z683⟩,⟨(R u71 Z2007 71),(R Z7195 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u107 Z3060 107) 121),Z4806⟩,⟨⟨Z1118,(R Z5508 u127 127),Z1118,Z1118⟩,(R u107 Z2238 107),Z3735,(R Z4983 u109 109)⟩⟩,⟨⟨⟨Z289,(R (R (R Z5144 u20 20) u84 84) u117 117),Z289,Z289⟩,⟨(R u93 Z1490 93),Z5786,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2614,(R (R (R Z4158 u20 20) u84 84) u109 109)⟩,⟨⟨Z486,(R Z5267 u127 127),Z486,Z486⟩,⟨(R u36 Z1827 36),(R Z6790 u80 80),(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2882,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z5399 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2064,Z7679,Z2064,Z2064⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64),Z4866⟩,⟨⟨(R u71 Z1169 71),(R Z5625 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2271 107),Z3806,(R (R Z5032 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5058 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1235,Z5710,Z1235,Z1235⟩,(R u126 Z2393 126),Z3868⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1591 93),Z5845,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2665,Z4248⟩,⟨⟨(R u28 Z554 28),Z5304,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1921 u109 109) u117 117),Z7016,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u57 Z2939 57),(R Z4727 u127 127)⟩,⟨⟨Z907,Z5457,Z907,Z907⟩,⟨(R Z2159 u46 46),Z7846,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3452,(R (R (R Z4917 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5081 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R Z5743 u117 117),Z1322,Z1322⟩,(R Z2501 u128 128),(R (R Z3980 u20 20) u84 84)⟩,⟨⟨(R u65 Z415 65),(R Z5204 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),(R Z5872 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2744,Z4306⟩,⟨⟨Z599,Z5345,Z599,Z599⟩,⟨Z1963,Z7120,Z1963,Z1963⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u93 Z1060 93),(R Z5485 u109 109),(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R u107 Z2220 107),Z3658,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5116 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1395 28),Z5769,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R u114 Z2592 114),Z4116⟩,⟨⟨Z472,Z5242,Z472,Z472⟩,⟨(R Z1791 u43 43),Z6753,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2826,Z4542⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5377,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u71 Z2016 71),Z7220,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z3092 u64 64),Z4827⟩,⟨⟨(R Z1126 u94 94),Z5603,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2242,Z3756,Z4988⟩⟩,⟨⟨⟨Z294,(R (R (R Z5149 u20 20) u84 84) u109 109),Z294,Z294⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5819 u109 109) u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2635,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨Z490,(R Z5273 u117 117),Z490,Z490⟩,⟨(R u36 Z1831 36),Z6856,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2902 u64 64),(R Z4642 u109 109)⟩,⟨⟨Z774,(R Z5408 u117 117),Z774,Z774⟩,⟨(R Z2077 u100 100),Z7801,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3231,(R Z4881 u109 109)⟩,⟨⟨(R u71 Z1175 71),(R Z5630 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2278 107),Z3827,Z5037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5047 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1212,Z5636,Z1212,Z1212⟩,(R Z2294 u100 100),Z3835⟩,⟨⟨(R u7 Z317 7),(R (R Z5155 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 Z1519 62),(R Z5829 u109 109),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2647,(R (R (R Z4185 u20 20) u84 84) u127 127)⟩,⟨⟨Z522,(R Z5287 u109 109),Z522,Z522⟩,⟨(R u36 Z1836 36),Z6865,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2920,(R Z4659 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5413 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2083,Z7813,Z2083,Z2083⟩,Z3323,(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5066 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1271 121),(R Z5725 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2411,Z3877⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1617 28),Z5850,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u36 Z2683 36),Z4272⟩,⟨⟨(R u28 Z565 28),(R Z5311 u127 127),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1948 u46 46),Z7030,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2947 57),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z935,(R Z5463 u127 127),Z935,Z935⟩,Z2175,Z3531,Z4922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z1346 28),(R Z5748 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2507,Z4010⟩,⟨⟨(R u65 Z431 65),Z5211,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1706,Z6529,Z1706,Z1706⟩,(R u62 Z2781 62),Z4362⟩,⟨⟨Z652,(R Z5351 u127 127),Z652,Z652⟩,⟨Z1975,Z7153,Z1975,Z1975⟩,(R u57 Z3031 57),(R Z4783 u127 127)⟩,⟨⟨Z1098,Z5492,Z1098,Z1098⟩,(R u107 Z2228 107),Z3677,Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z1404 28),(R Z5779 u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u114 Z2605 114),(R (R Z4127 u20 20) u84 84)⟩,⟨⟨Z479,Z5258,Z479,Z479⟩,⟨(R u36 Z1820 36),Z6760,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2857,(R Z4559 u109 109)⟩,⟨⟨(R u7 Z714 7),(R Z5390 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2023 71),Z7285,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3121 u92 92) u122 122),(R Z4837 u127 127)⟩,⟨⟨(R u7 Z1146 7),(R Z5609 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u36 Z2257 36),Z3762,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5051 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1224,Z5645,Z1224,Z1224⟩,(R Z2318 u46 46),Z3858⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1574 u29 29),(R (R Z5833 u109 109) u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2658,Z4212⟩,⟨⟨(R u107 Z529 107),(R (R Z5291 u109 109) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u36 Z1844 36),Z6879,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R Z2928 u128 128),(R Z4713 u117 117)⟩,⟨⟨(R u65 Z851 65),(R Z5417 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2102 57),Z7825,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3351,(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5071 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5730 u109 109),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2463,Z3881⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5864 u117 117),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,(R u114 Z2703 114),Z4286⟩,⟨⟨Z587,Z5317,Z587,Z587⟩,⟨Z1952,(R Z7038 u80 80),Z1952,Z1952⟩,(R u121 Z2957 121),(R (R Z4757 u20 20) u84 84)⟩,⟨⟨Z961,(R Z5469 u117 117),Z961,Z961⟩,(R Z2185 u122 122),Z3568,Z4930⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5094 u20 20) u84 84) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1384,(R Z5752 u127 127),Z1384,Z1384⟩,(R u121 (R u114 Z2535 114) 121),Z4038⟩,⟨⟨Z453,(R Z5218 u117 117),Z453,Z453⟩,⟨(R u114 Z1744 114),Z6731,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u126 (R u114 Z2809 114) 126),(R Z4522 u109 109)⟩,⟨⟨Z669,Z5368,Z669,Z669⟩,⟨(R u7 Z1992 7),Z7171,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3048 121),Z4796⟩,⟨⟨Z1105,(R Z5503 u117 117),Z1105,Z1105⟩,(R u107 Z2235 107),Z3712,Z4964⟩⟩,⟨⟨⟨Z266,(R (R (R Z5140 u20 20) u84 84) u109 109),Z266,Z266⟩,⟨(R u28 Z1413 28),(R Z5783 u117 117),(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R (R u114 Z2611 114) u122 122),(R (R Z4138 u20 20) u84 84)⟩,⟨⟨Z483,(R Z5264 u117 117),Z483,Z483⟩,⟨(R u36 Z1824 36),(R Z6786 u80 80),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R Z2876 u127 127),(R Z4587 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5395 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2044,Z7603,Z2044,Z2044⟩,(R u62 Z3181 62),Z4857⟩,⟨⟨(R u71 Z1163 71),Z5614,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2261,Z3801,(R Z5020 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5055 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1231 u84 84),(R (R Z5649 u117 117) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u126 Z2388 126),Z3862⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1584,(R (R Z5837 u109 109) u127 127),Z1584,Z1584⟩,Z2662,Z4228⟩,⟨⟨Z546,Z5296,Z546,Z546⟩,⟨Z1885,Z6925,Z1885,Z1885⟩,(R u57 Z2935 57),(R (R Z4719 u117 117) u127 127)⟩,⟨⟨Z895,(R Z5442 u127 127),Z895,Z895⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7835,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3422,(R (R Z4910 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5077 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1300 28),Z5735,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R Z2480 u46 46) u64 64),Z3885⟩,⟨⟨(R u71 Z366 71),Z5198,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1692 65),(R Z5869 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2740,(R Z4300 u117 117)⟩,⟨⟨(R Z596 u92 92),Z5341,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1957,(R Z7075 u80 80),Z1957,Z1957⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z5481 u109 109),Z1023,Z1023⟩,(R u107 Z2216 107),Z3642,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z5099 u20 20) u84 84),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1391 u92 92),(R Z5765 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u121 Z2548 121),(R Z4091 u109 109)⟩,⟨⟨Z467,Z5237,Z467,Z467⟩,⟨(R u114 Z1757 114),Z6743,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u126 (R u114 Z2816 114) 126),(R Z4538 u117 117)⟩,⟨⟨Z685,(R Z5372 u127 127),Z685,Z685⟩,⟨(R u71 Z2010 71),(R Z7197 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3071,(R Z4809 u117 117)⟩,⟨⟨Z1121,Z5598,Z1121,Z1121⟩,(R u107 Z2239 107),Z3737,Z4984⟩⟩,⟨⟨⟨Z290,(R (R Z5145 u20 20) u84 84),Z290,Z290⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5787 u127 127),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2625,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z487,(R Z5269 u109 109),Z487,Z487⟩,⟨(R u36 Z1828 36),(R Z6792 u80 80),(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2894,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u71 Z749 71),Z5400,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2070,Z7725,Z2070,Z2070⟩,(R u126 Z3207 126),(R Z4876 u109 109)⟩,⟨⟨(R u71 Z1171 71),(R Z5627 u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2272 107),Z3808,(R Z5033 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5060 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1239 57),Z5712,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2394 126),Z3873⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1604 u127 127),(R Z5846 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2666,(R Z4250 u127 127)⟩,⟨⟨(R u28 Z556 28),(R Z5307 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1922 u109 109) u117 117),Z7020,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u57 Z2940 57),(R Z4732 u127 127)⟩,⟨⟨(R u114 Z908 114),Z5459,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z2160,Z7847,Z2160,Z2160⟩,Z3458,(R (R Z4918 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5083 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5744,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R (R Z2503 u80 80) u128 128),Z3986⟩,⟨⟨(R u65 Z418 65),Z5205,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),Z6057,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2745,Z4308⟩,⟨⟨(R Z620 u29 29),Z5347,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1971,Z7121,Z1971,Z1971⟩,(R u57 Z3019 57),(R (R (R Z4767 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z1072 u117 117),(R Z5486 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u107 Z2221 107),Z3671,Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5117 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1397 28),(R Z5770 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u114 Z2596 114),(R Z4119 u127 127)⟩,⟨⟨Z473,(R Z5243 u117 117),Z473,Z473⟩,⟨(R u107 Z1805 107),Z6755,(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2827,Z4544⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5378 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u71 Z2018 71),Z7225,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3105,Z4828⟩,⟨⟨(R Z1127 u94 94),(R Z5604 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u36 Z2253 36),Z3758,Z4989⟩⟩,⟨⟨⟨Z295,(R (R Z5150 u20 20) u84 84),Z295,Z295⟩,⟨(R u62 Z1513 62),(R Z5820 u109 109),(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2642,(R (R Z4178 u20 20) u84 84)⟩,⟨⟨Z491,Z5274,Z491,Z491⟩,⟨(R u36 Z1832 36),Z6858,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R Z2904 u64 64),(R Z4644 u109 109)⟩,⟨⟨Z777,Z5409,Z777,Z777⟩,⟨(R Z2078 u100 100),Z7803,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R Z3232 u64 64),(R Z4885 u117 117)⟩,⟨⟨Z1182,(R (R Z5631 u109 109) u127 127),Z1182,Z1182⟩,Z2280,Z3829,(R Z5038 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23222 ok23222)
