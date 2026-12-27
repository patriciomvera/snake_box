import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s31800 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 8486457122796149047324) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 136354743648356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 136905372803303)) (node (node (lf 1155211) (lf 1116987274916986924) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 9150638995239772962856) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 8855491117547673960538) (lf 6107603027) (lf 6107603027)) (lf 132506789224625)) (node (node (lf 10403094675) (lf 1053965467167572064) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 1116992771199516724) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867454554264) (lf 5534689831825006821388) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3260687)) (node (node (lf 972865490711117960) (lf 8265096191712208519192) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12819284142) (lf 8634031089679745056822) (lf 12819284142) (lf 12819284142)) (node (lf 15369789635) (lf 7453340374375221149722) (lf 15369789635) (lf 15369789635)) (lf 3244363))) (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 100616656707747) (lf 8634112140179386712092) (lf 100616656707747) (lf 100616656707747)) (node (lf 112713566560397) (lf 8486484170782192386124) (lf 112713566560397) (lf 112713566560397)) (lf 1630361895557480490)) (node (node (lf 112711552966797) (lf 12214919222) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 9150404810258172526636) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200349672429731860) (lf 9150639028225121796196) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 8121147495)) (node (node (lf 117108525703317) (lf 702645108243398680) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691307031) (lf 16643981364) (lf 3691307031) (lf 3691307031)) (node (lf 122060489179290) (lf 693631310845132812) (lf 122060489179290) (lf 122060489179290)) (lf 3440925)) (node (node (lf 18143888236557) (lf 9150611964845915668504) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 9150666024534118629430) (lf 14161600707) (lf 14161600707)) (node (lf 15571132642) (lf 8781650066171335786528) (lf 15571132642) (lf 15571132642)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 837755301926486044) (lf 9463472261) (lf 9463472261)) (node (lf 3288670247) (lf 1026913080728518696) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 8265123246295321624660) (lf 6375989319) (lf 6375989319)) (lf 7584210991)) (node (node (lf 1433745) (lf 14228217940) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8043735273822407524396) (lf 3154468903) (lf 3154468903)) (node (lf 16577667271) (lf 5682272789415183171592) (lf 16577667271) (lf 16577667271)) (lf 3113052)) (node (node (lf 100615582834835) (lf 774702702281457688) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120623145) (lf 1008926169741606964) (lf 8120623145) (lf 8120623145)) (node (lf 6510338079) (lf 6272586620770541846548) (lf 6510338079) (lf 6510338079)) (lf 3244331)) (node (node (lf 2214846491) (lf 819740897712701468) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276964839618) (lf 8855464078357723643962) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407277777095) (lf 8781415882289246978086) (lf 131407277777095) (lf 131407277777095)) (lf 3457381))) (node (node (node (lf 9739988966106397196292) (lf 92368305291304) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 97318121824393) (lf 136350717116456) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396644407632502292496) (lf 8855473099850629562452) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1974385)) (node (node (lf 5436219409) (lf 1026937272333533268) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 9150593961442522431532) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 8191102041038283653128) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 2214797321) (lf 8264961083723387158552) (lf 2214797321) (lf 2214797321)) (node (lf 105015911211163) (lf 1080990361923141684) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600452128) (lf 7674728321559367811092) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3506491)) (node (node (lf 87046200935750735069642768) (lf 8855274910680699322396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 128657088397396) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870067985174806694) (lf 8191210149419573297200) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)))) (node (node (node (node (lf 548871) (lf 3391869) (lf 548871) (lf 548871)) (node (lf 55528894308389) (lf 8265123215508996046876) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 131957099724906) (lf 1679437) (lf 1679437)) (lf 132506789388457)) (node (node (lf 1155085) (lf 1138740) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 918828887084269612) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916691) (lf 8634103170363527299168) (lf 14295916691) (lf 14295916691)) (lf 974931)) (node (node (lf 14161240211) (lf 1117015861950873696) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 1026922976333217844) (lf 3691421747) (lf 3691421747)) (node (lf 51133398212635) (lf 6124985642184786214924) (lf 51133398212635) (lf 51133398212635)) (lf 3211543)) (node (node (lf 85232590831888008332066826) (lf 9150539907251877609496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228259873) (lf 8634058111277509328950) (lf 4228259873) (lf 4228259873)) (node (lf 15504007331) (lf 8781559990880253329434) (lf 15504007331) (lf 15504007331)) (lf 3490125))) (node (node (node (lf 1204363) (lf 756688309341978648) (lf 1204363) (lf 1204363)) (node (lf 100617059360931) (lf 9150638988642703196188) (lf 100617059360931) (lf 100617059360931)) (node (lf 936861435992506508) (lf 8634085144969901506636) (lf 936861435992506508) (lf 936861435992506508)) (lf 131407411765419)) (node (node (lf 253969) (lf 1008906381149601846) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 119858310889516) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 117112149942421) (lf 9150666050922397696102) (lf 117112149942421) (lf 117112149942421)) (lf 2040055)) (node (node (lf 7822122132367603810436) (lf 8486204919017992585240) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322647) (lf 1026932871938015284) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869909) (lf 720652908609404940) (lf 6241869909) (lf 6241869909)) (lf 3178785)) (node (node (lf 10478164982626875817996) (lf 9150666008041444212760) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1613893) (lf 136351925076026) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 972870983906312228) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 13221601413) (lf 954848892238331932) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 1116985074618105896) (lf 7046766631) (lf 7046766631)) (node (lf 14027448519) (lf 8855419056655101018196) (lf 14027448519) (lf 14027448519)) (lf 110620845065368920025317422)) (node (node (lf 1433735) (lf 15436144742) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 8634031084182186917932) (lf 7449468967) (lf 7449468967)) (node (lf 14967005335) (lf 7453160220494521352200) (lf 14967005335) (lf 14967005335)) (lf 210014640652350)) (node (node (lf 819738705199775878) (lf 819738698689445912) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8120606761) (lf 1080983764853276724) (lf 8120606761) (lf 8120606761)) (node (lf 123710025195727) (lf 6272613642368306118676) (lf 123710025195727) (lf 123710025195727)) (lf 3522861)) (node (node (lf 2080595991) (lf 981870486713958428) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276964839556) (lf 116561923440716) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131407143526599) (lf 7674737338654227218470) (lf 131407143526599) (lf 131407143526599)) (lf 3228009))) (node (node (node (lf 92919001325701) (lf 1053934681110429736) (lf 92919001325701) (lf 92919001325701)) (node (lf 96768366002312) (lf 8412670153098246389800) (lf 96768366002312) (lf 96768366002312)) (node (lf 123709085573325) (lf 9150666041026793046100) (lf 123709085573325) (lf 123709085573325)) (lf 62129454063665)) (node (node (lf 14026940557) (lf 1117009264881107028) (lf 14026940557) (lf 14026940557)) (node (lf 7583703085) (lf 9150620983040286703660) (lf 7583703085) (lf 7583703085)) (node (lf 66526963769369) (lf 7305676339897124077576) (lf 66526963769369) (lf 66526963769369)) (lf 3211529)) (node (node (lf 88520954929301) (lf 119856968712216) (lf 88520954929301) (lf 88520954929301)) (node (lf 12550750362) (lf 1117024657037197364) (lf 12550750362) (lf 12550750362)) (node (lf 123710025113761) (lf 8191327227616722354196) (lf 123710025113761) (lf 123710025113761)) (lf 3522881)) (node (node (lf 123705863905425) (lf 125354795368476) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291233317385855918090) (lf 125358956118106) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642343) (lf 8781650082664010203198) (lf 66528037642343) (lf 66528037642343)) (lf 3457393)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 8412724189696705167388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (lf 1117024664621465768)) (node (node (lf 81000833945388945089052676) (lf 123154362794036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 1026915279751774252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698569923) (lf 8855473106447699329120) (lf 14698569923) (lf 14698569923)) (lf 679987)) (node (node (lf 46731190542357) (lf 1080990363735162982) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 13690830900) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287955625000986) (lf 7231790286609372577804) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326231)) (node (node (lf 120409073885339) (lf 8855419023669752184856) (lf 120409073885339) (lf 120409073885339)) (node (lf 4765294659) (lf 9150593966940080570422) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 8560036935707285307424) (lf 1876069) (lf 1876069)) (lf 3293521))) (node (node (node (lf 1597587) (lf 83572212269080) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 8264916056523206393896) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 8855464088253328293964) (lf 1695823) (lf 1695823)) (lf 130857655943338)) (node (node (lf 385035) (lf 1116992772475125814) (lf 385035) (lf 385035)) (node (lf 96768634470540) (lf 131952938975276) (lf 96768634470540) (lf 96768634470540)) (node (lf 117112082825364) (lf 5682227753418909384712) (lf 117112082825364) (lf 117112082825364)) (lf 2023607)) (node (node (lf 954848893111279748) (lf 92369177608216) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 135252682399894) (lf 1117004865827602484) (lf 135252682399894) (lf 135252682399894)) (node (lf 6510321741) (lf 909804095509135372) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 88521223397517) (lf 8412471988117571960860) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940561512599404548) (lf 8855392020763685584954) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 65428391780423) (lf 999895880608120868) (lf 65428391780423) (lf 65428391780423)) (lf 3342687))) (node (node (node (lf 319495) (lf 1026906486007955484) (lf 319495) (lf 319495)) (node (lf 57727649128485) (lf 112161460944936) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966972619) (lf 8634085149367948017748) (lf 14966972619) (lf 14966972619)) (lf 132507192058031)) (node (node (lf 1187857) (lf 16643981319) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 8412697176895033917484) (lf 12819243183) (lf 12819243183)) (node (lf 16577716375) (lf 6125012661583527231496) (lf 16577716375) (lf 16577716375)) (lf 2040033)) (node (node (lf 2214797335) (lf 981868287690702872) (lf 2214797335) (lf 2214797335)) (node (lf 991257) (lf 1053965465221333044) (lf 991257) (lf 991257)) (node (lf 1843297) (lf 7969714097152671875092) (lf 1843297) (lf 1843297)) (lf 3326257)) (node (node (lf 6375596055) (lf 1053928081825628188) (lf 6375596055) (lf 6375596055)) (node (lf 1468229558381068294) (lf 126457528238156) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 135805726941351) (lf 7305703380186586021930) (lf 135805726941351) (lf 135805726941351)) (lf 3391851))) (node (node (node (lf 756683911430455428) (lf 11543863340) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 8634058103580927934504) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353681) (lf 8855446081551400173658) (lf 132506252353681) (lf 132506252353681)) (lf 1657386792259289136)) (node (node (lf 11879587985) (lf 1035947770391609434) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 918834384642424884) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564368537) (lf 7453277314084833198088) (lf 14564368537) (lf 14564368537)) (lf 3326217)) (node (node (lf 119307280507017) (lf 128653061865496) (lf 119307280507017) (lf 119307280507017)) (node (lf 516155) (lf 125356540198966) (lf 516155) (lf 516155)) (node (lf 15101206689) (lf 6272613645666841002010) (lf 15101206689) (lf 15101206689)) (lf 3162439)) (node (node (lf 123156108116112) (lf 8043699236229295472668) (lf 123156108116112) (lf 123156108116112)) (node (lf 129206509478091) (lf 125359358771296) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500738601) (lf 8781560015069509140550) (lf 66527500738601) (lf 66527500738601)) (lf 3424627)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 9150593952646429409308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249052438445024641036) (lf 8855392030659290234956) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 61030076604459)) (node (node (lf 112711552868493) (lf 131950455947316) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 1116987273641361452) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 9150666047623862812768) (lf 46734814781461) (lf 46734814781461)) (lf 1859795)) (node (node (lf 86321931657363) (lf 1117021359777448042) (lf 86321931657363) (lf 86321931657363)) (node (lf 1387137825643986964) (lf 15301640244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 7969660049559096819724) (lf 122610245001371) (lf 122610245001371)) (lf 3277083)) (node (node (lf 981886983818403978) (lf 8634085116382599184408) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 13624713411) (lf 8634112154473037873206) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 8781505950983259668512) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473749))) (node (node (node (lf 2483101701) (lf 1116976279800709144) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 918826688061014056) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 9150621000632472748108) (lf 7449747535) (lf 7449747535)) (lf 62129856929895)) (node (node (lf 647215) (lf 1053944576715079738) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 8265060173910305767468) (lf 3288719403) (lf 3288719403)) (node (lf 14564352151) (lf 5534689829625983565832) (lf 14564352151) (lf 14564352151)) (lf 1693419988264484952)) (node (node (lf 10256524826167014998022) (lf 8264898033328603856920) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8120623157) (lf 1035944469373550644) (lf 8120623157) (lf 8120623157)) (node (lf 6241755165) (lf 8781415867995595816972) (lf 6241755165) (lf 6241755165)) (lf 3309863)) (node (node (lf 87971467575444) (lf 7527046286976412385308) (lf 87971467575444) (lf 87971467575444)) (node (lf 125908377247941) (lf 8486511182484352008250) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777123) (lf 972891874627551268) (lf 131407277777123) (lf 131407277777123)) (lf 3514795))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 1368199) (lf 1368199)) (node (lf 3288670217) (lf 125355600674856) (lf 3288670217) (lf 3288670217)) (node (lf 16040845519) (lf 8634103163766457532500) (lf 16040845519) (lf 16040845519)) (lf 8855513644349823500462)) (node (node (lf 3288473609) (lf 1026932874555457612) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 8412724198492798189612) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060246) (lf 720650709586149384) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3195139)) (node (node (lf 5972893719) (lf 1053925882802372632) (lf 5972893719) (lf 5972893719)) (node (lf 1414164371814629418) (lf 1053967664244621364) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 792714901499183124) (lf 53332689952801) (lf 53332689952801)) (lf 3359035)) (node (node (lf 53328528777241) (lf 9150404801462079504412) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 119860995244116) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266394278) (lf 7674737340853250474026) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539307))) (node (node (node (lf 106507) (lf 1026915282369413164) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 9150593959243499175976) (lf 58827831877675) (lf 58827831877675)) (node (lf 8855446076609906966672) (lf 9150612001129799385178) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16175194289)) (node (node (lf 1204243) (lf 1026943869403299936) (lf 1204243) (lf 1204243)) (node (lf 132503030833297) (lf 1026920777309929524) (lf 132503030833297) (lf 132503030833297)) (node (lf 136904298930389) (lf 8191246156226359771144) (lf 136904298930389) (lf 136904298930389)) (lf 3293453)) (node (node (lf 7969714099905612644488) (lf 8412634115505134338072) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015911309487) (lf 8265060179407863906358) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 7305658335394219212826) (lf 7181475939) (lf 7181475939)) (lf 3293511)) (node (node (lf 2885984291) (lf 9150503880653881835548) (lf 2885984291) (lf 2885984291)) (node (lf 120410416439491) (lf 136354475212896) (lf 120410416439491) (lf 120410416439491)) (lf 13282196226605860028456) (lf 3408249))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 124256223805603) (lf 8634031075386093895708) (lf 124256223805603) (lf 124256223805603)) (node (lf 8634058124478226456714) (lf 128658296356966) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132506789404841)) (node (node (lf 1269899) (lf 100064618266676) (lf 1269899) (lf 1269899)) (node (lf 96218878664867) (lf 9150666016837537234984) (lf 96218878664867) (lf 96218878664867)) (node (lf 1745107) (lf 9150639022727563657306) (lf 1745107) (lf 1745107)) (lf 16174948529)) (node (node (lf 14161191059) (lf 1053965467436007520) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 12482723892) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1794139) (lf 5682263784414951669772) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 1269787) (lf 8412670144302153367576) (lf 1269787) (lf 1269787)) (node (lf 105015844192430) (lf 9150539923744552026166) (lf 105015844192430) (lf 105015844192430)) (node (lf 15369789603) (lf 7969849208440028119066) (lf 15369789603) (lf 15369789603)) (lf 3293515))) (node (node (node (lf 1204359) (lf 1105931) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 8855473069064303984668) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724033677) (lf 8634058123372137234508) (lf 114912724033677) (lf 114912724033677)) (lf 13355938164155175485482)) (node (node (lf 6346382602072256233604) (lf 12214951990) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 9150422824656682041388) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544200348022960848916) (lf 9150666049822886068324) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 974951)) (node (node (lf 117108257235077) (lf 7822122132363240767512) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 954875276826345524) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 6272586616372495335436) (lf 120410617757850) (lf 120410617757850)) (lf 3473693)) (node (node (lf 15944730714125) (lf 8634112137980363456536) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 116560715481146) (lf 15235342531) (lf 15235342531)) (node (lf 127558718603460) (lf 855777391849848868) (lf 127558718603460) (lf 127558718603460)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 10470088732) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 1035920280117477416) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 8412697198885266473044) (lf 7449731143) (lf 7449731143)) (lf 7449960551)) (node (node (lf 1695889) (lf 15033491552) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 8265096202707324796972) (lf 4228243499) (lf 4228243499)) (node (lf 14564253847) (lf 5903633718300100444168) (lf 14564253847) (lf 14564253847)) (lf 7986864223)) (node (node (lf 10268893331) (lf 8264916047727113371672) (lf 10268893331) (lf 10268893331)) (node (lf 434217) (lf 1026940568519524404) (lf 434217) (lf 434217)) (node (lf 6376087583) (lf 7010456383720266088468) (lf 6376087583) (lf 6376087583)) (lf 3309867)) (node (node (lf 2214846487) (lf 10469408796) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 9150611983537613340730) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777063) (lf 7305703377987562766374) (lf 131407277777063) (lf 131407277777063)) (lf 3539301))) (node (node (node (lf 9740061023700435124228) (lf 837761898996252712) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104984289447) (lf 8412634124301227360296) (lf 128104984289447) (lf 128104984289447)) (node (lf 12396716465226540220432) (lf 9150621005030519259220) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856913489)) (node (node (lf 9731940489) (lf 1035944471588290644) (lf 9731940489) (lf 9731940489)) (node (lf 3288703017) (lf 8634103141776224976940) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769429) (lf 8781397851398063046664) (lf 66526963769429) (lf 66526963769429)) (lf 3482023)) (node (node (lf 48930482233353) (lf 9150404799263056248856) (lf 48930482233353) (lf 48930482233353)) (node (lf 12752216234) (lf 1117019159478976564) (lf 12752216234) (lf 12752216234)) (node (lf 12986944727638820388896) (lf 7674755343157132083220) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522875)) (node (node (lf 88521223381137) (lf 112160655638556) (lf 88521223381137) (lf 88521223381137)) (node (lf 58829979607107) (lf 131955623329876) (lf 58829979607107) (lf 58829979607107)) (node (lf 1908841) (lf 8781650074967428808752) (lf 1908841) (lf 1908841)) (lf 3375473)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 8412697168098940895260) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 136355146301546) (lf 44535388921925) (lf 44535388921925)) (lf 136904835899561)) (node (node (lf 42333143932933) (lf 112155286732807) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167038635) (lf 954857684640104492) (lf 129205167038635) (lf 129205167038635)) (node (lf 1794259) (lf 8855464099248444571744) (lf 1794259) (lf 1794259)) (lf 974899)) (node (node (lf 945840594210685075) (lf 1053967666459263076) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3959857203) (lf 1053944574500094004) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 6272559594774731063308) (lf 52232909840411) (lf 52232909840411)) (lf 3227927)) (node (node (lf 85232590957989897410068490) (lf 8265123213309972791320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 401441) (lf 9150566945342316298294) (lf 401441) (lf 401441)) (node (lf 15772442819) (lf 8781650062872800903194) (lf 15772442819) (lf 15772442819)) (lf 3178833))) (node (node (node (lf 1335435) (lf 756688302966505483) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 9150666010240467468316) (lf 127005875298467) (lf 127005875298467)) (node (lf 114362968260748) (lf 8855446073854818779212) (lf 114362968260748) (lf 114362968260748)) (lf 129207851638955)) (node (node (lf 385041) (lf 1008906381418037302) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 9150666053121420951658) (lf 119311307415701) (lf 119311307415701)) (lf 16712130743)) (node (node (lf 954848893111279762) (lf 8633778871607937433624) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 135801968320663) (lf 1035940071326974004) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869901) (lf 6272613637970259607564) (lf 6241869901) (lf 6241869901)) (lf 3178789)) (node (node (lf 10478164980977407000588) (lf 756690502795198492) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042021443) (lf 8265096210403906191418) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616135) (lf 855780690384781348) (lf 61029942616135) (lf 61029942616135)) (lf 3539291))) (node (node (node (lf 13221666949) (lf 981870490002604060) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 100066832859176) (lf 57727112241161) (lf 57727112241161)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (lf 132507192090855)) (node (node (lf 1695879) (lf 15435874315) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 8855392013067104190508) (lf 7449600047) (lf 7449600047)) (node (lf 14161600663) (lf 7969669054559328321544) (lf 14161600663) (lf 14161600663)) (lf 210014640521278)) (node (node (lf 1253401) (lf 10200973336) (lf 1253401) (lf 1253401)) (node (lf 8120606745) (lf 1117012562409111604) (lf 8120606745) (lf 8120606745)) (node (lf 15101321423) (lf 6493974571253223391252) (lf 15101321423) (lf 15101321423)) (lf 3178801)) (node (node (lf 4228112411) (lf 1008892084880834588) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 119860458373196) (lf 1630279) (lf 1630279)) (node (lf 131407143526567) (lf 8781541983078813581350) (lf 131407143526567) (lf 131407143526567)) (lf 3309929))) (node (node (node (lf 92919001391241) (lf 1116985075893731368) (lf 92919001391241) (lf 92919001391241)) (node (lf 127555161366694) (lf 8634031081983163662376) (lf 127555161366694) (lf 127555161366694)) (node (lf 132505178595533) (lf 8412724223781565628506) (lf 132505178595533) (lf 132505178595533)) (lf 1657386792662138960)) (node (node (lf 10805715081) (lf 1117009265149542484) (lf 10805715081) (lf 10805715081)) (node (lf 7583703081) (lf 9150638997438796218412) (lf 7583703081) (lf 7583703081)) (node (lf 1549304248956297240) (lf 7453250292487068925960) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3227913)) (node (node (lf 119307280507029) (lf 123155503644696) (lf 119307280507029) (lf 119307280507029)) (node (lf 104466155389082) (lf 9150422830154240180278) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272273) (lf 8781695095570539806740) (lf 15101272273) (lf 15101272273)) (lf 3547567)) (node (node (lf 88521156264080) (lf 128653330300956) (lf 88521156264080) (lf 88521156264080)) (node (lf 99740291233317385788735498) (lf 128657491050586) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243881) (lf 8191291225207982391364) (lf 62129454243881) (lf 62129454243881)) (lf 3482023)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 8486511165991677591580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458639373) (lf 8412670172889455689804) (lf 51132458639373) (lf 51132458639373)) (lf 1117024664621449384)) (node (node (lf 81000834017446539126980612) (lf 125353386082356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 1035922479140732972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698569875) (lf 9150621011627589025888) (lf 14698569875) (lf 14698569875)) (lf 1666396739890462770)) (node (node (lf 46732801155093) (lf 1117019160754192486) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187621) (lf 14227767348) (lf 3557187621) (lf 3557187621)) (node (lf 12765570287955624935450) (lf 7305577262904345001996) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162395)) (node (node (lf 120409073868947) (lf 9150566928849641881624) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033730115) (lf 8634103147273783115830) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 8191147090228696973344) (lf 57731139018789) (lf 57731139018789)) (lf 3342673))) (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (node (lf 8486322024707362447494) (lf 8412490009113151242280) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 5436465227) (lf 9150611993433217990732) (lf 5436465227) (lf 5436465227)) (lf 129207784521898)) (node (node (lf 385031) (lf 981886982677020730) (lf 385031) (lf 385031)) (node (lf 11611226252) (lf 136350985551916) (lf 11611226252) (lf 11611226252)) (node (lf 118761551593620) (lf 5903588682303826657288) (lf 118761551593620) (lf 118761551593620)) (lf 2039929)) (node (node (lf 1237015) (lf 7527028270378879615000) (lf 1237015) (lf 1237015)) (node (lf 135252212498582) (lf 981901273039798324) (lf 135252212498582) (lf 135252212498582)) (node (lf 6510321693) (lf 7305658327697637818380) (lf 6510321693) (lf 6510321693)) (lf 3211559)) (node (node (lf 86322065875085) (lf 8855193845887406506012) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 8634058113476532584506) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1071953475719790628) (lf 61029808136231) (lf 61029808136231)) (lf 3375457))) (node (node (node (lf 581639) (lf 1053928083772227612) (lf 581639) (lf 581639)) (node (lf 2751766537) (lf 116559507521576) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 8855446078252865290324) (lf 16040714443) (lf 16040714443)) (lf 131407411994831)) (node (node (lf 3288473613) (lf 16644104312) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 8486484153190006341676) (lf 16040468655) (lf 16040468655)) (node (lf 16577519767) (lf 6272586614173472079880) (lf 16577519767) (lf 16577519767)) (lf 1974497)) (node (node (lf 48930482233367) (lf 1008889885857579032) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 1080987063388209204) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 8191075026037589147668) (lf 53332690051153) (lf 53332690051153)) (lf 3391797)) (node (node (lf 6375858207) (lf 1080949679992504348) (lf 6375858207) (lf 6375858207)) (node (lf 1468229558850871302) (lf 128656551526476) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 131407143297191) (lf 8781442906086034505770) (lf 131407143297191) (lf 131407143297191)) (lf 3441003))) (node (node (node (lf 756688309476966532) (lf 981879286095626284) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 127555161366664) (lf 9150566937645734903848) (lf 127555161366664) (lf 127555161366664)) (node (lf 1080987069898670284) (lf 9150593986731289870426) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16175194345)) (node (node (lf 14027071633) (lf 1053962168901124186) (lf 14027071633) (lf 14027071633)) (node (lf 132503030849705) (lf 954863182198259764) (lf 132503030849705) (lf 132503030849705)) (node (lf 16711950553) (lf 7674638242969750470664) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 119307817394325) (lf 131951596797976) (lf 119307817394325) (lf 119307817394325)) (node (lf 516151) (lf 126456051843126) (lf 516151) (lf 516151)) (node (lf 1013431976446263456) (lf 7010483408616565243930) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211591)) (node (node (lf 123156108083344) (lf 8265060165114212745244) (lf 123156108083344) (lf 123156108083344)) (node (lf 120410282221763) (lf 126458870415456) (lf 120410282221763) (lf 120410282221763)) (node (lf 13282160193960349040680) (lf 8781650089261079969866) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3506547)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 8486529180390187106332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249052440094493409292) (lf 9150539935839179931724) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1630363545429098570)) (node (node (lf 95118293049477) (lf 136348502523956) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 8264961094718503436332) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 8634112179761805312100) (lf 48933972254741) (lf 48933972254741)) (lf 16510632146)) (node (node (lf 117108257235091) (lf 1117024658043895920) (lf 117108257235091) (lf 117108257235091)) (node (lf 1499191) (lf 15435874356) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 8191020978444014092300) (lf 120410684874907) (lf 120410684874907)) (lf 3326235)) (node (node (lf 981886983751221386) (lf 9150593950447406153752) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161584323) (lf 9150620988537844842550) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 7674728328156437577760) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3490133))) (node (node (node (lf 4630585349) (lf 85770967089180) (lf 4630585349) (lf 4630585349)) (node (lf 2751782949) (lf 954855485616848936) (lf 2751782949) (lf 2751782949)) (node (lf 5302214727) (lf 8855491109851092566092) (lf 5302214727) (lf 5302214727)) (lf 7584211051)) (node (node (lf 81605370723245044590002182) (lf 1080966174479351866) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 8633995055385167888428) (lf 3288719399) (lf 3288719399)) (node (lf 14967054535) (lf 5682263782215928414216) (lf 14967054535) (lf 14967054535)) (lf 16712130793)) (node (node (lf 10256632912558071889926) (lf 8412471985918548705304) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 450601) (lf 1053958868151468084) (lf 450601) (lf 450601)) (node (lf 1826911) (lf 7010555458514021908492) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 87971467575436) (lf 7822194192156302082076) (lf 87971467575436) (lf 87971467575436)) (node (lf 117111747289221) (lf 8634085135074296856634) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643271) (lf 999917870841004068) (lf 128108608643271) (lf 128108608643271)) (lf 3375461))) (node (node (node (lf 1630343) (lf 1116978478823964700) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 126455112319016) (lf 7046832169) (lf 7046832169)) (node (lf 8781650092566125297862) (lf 8855464092651374805076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1080995317913600174)) (node (node (lf 5435957257) (lf 1035940073810214988) (lf 5435957257) (lf 5435957257)) (node (lf 12819226791) (lf 8486511174787770613804) (lf 12819226791) (lf 12819226791)) (node (lf 1108004269683425430) (lf 6125039683181291503624) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3227907)) (node (node (lf 2214797333) (lf 1080947480969248792) (lf 2214797333) (lf 2214797333)) (node (lf 1414164371814629402) (lf 1080989262411497524) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332287299617) (lf 8781397857995132813332) (lf 53332287299617) (lf 53332287299617)) (lf 3391803)) (node (node (lf 6509830173) (lf 8264979100320919928860) (lf 6509830173) (lf 6509830173)) (node (lf 15503843527) (lf 123159530176596) (lf 15503843527) (lf 15503843527)) (node (lf 8781695141208057757862) (lf 8781541985277836836906) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3162479))) (node (node (node (lf 221195) (lf 1035922481624170540) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 9150611973642008690728) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898670224) (lf 8634112174264247173210) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507191877809)) (node (node (lf 1543675923) (lf 1026943869671735392) (lf 1543675923) (lf 1543675923)) (node (lf 132503030800529) (lf 1035927976698888244) (lf 132503030800529) (lf 132503030800529)) (node (lf 123709622493337) (lf 8781541966586139164680) (lf 123709622493337) (lf 123709622493337)) (lf 3162383)) (node (node (lf 972865490711134356) (lf 8486421091800106762264) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015844192430) (lf 9150503894947532996662) (lf 105015844192430) (lf 105015844192430)) (node (lf 7181492323) (lf 7010528444612839030810) (lf 7181492323) (lf 7181492323)) (lf 3342663)) (node (node (lf 2886000675) (lf 8043735265026314502172) (lf 2886000675) (lf 2886000675)) (node (lf 129207314800843) (lf 126459138850916) (lf 129207314800843) (lf 129207314800843)) (lf 132506789404901) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 8855392004271011168284) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058123378647646346) (lf 131956831289446) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 136904835915945)) (node (node (lf 1400971) (lf 102263909990452) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 819749693805723692) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698586323) (lf 9150666044325327929434) (lf 14698586323) (lf 14698586323)) (lf 1085498367650955440)) (node (node (lf 10403111059) (lf 1080987064931844192) (lf 10403111059) (lf 10403111059)) (node (lf 1080961229026295952) (lf 954865381221548084) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52233044189259) (lf 5903624713299868942348) (lf 52233044189259) (lf 52233044189259)) (lf 3326223)) (node (node (lf 50031738724379) (lf 8634031073187070640152) (lf 50031738724379) (lf 50031738724379)) (node (lf 516145) (lf 8265123229802647207990) (lf 516145) (lf 516145)) (node (lf 15772475619) (lf 8191210137324945391642) (lf 15772475619) (lf 15772475619)) (lf 3342667))) (node (node (node (lf 1335431) (lf 702645113813434392) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 9150620974244193681436) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362968260804) (lf 9150566957436944203852) (lf 114362968260804) (lf 114362968260804)) (lf 131407411962059)) (node (node (lf 7526974222789667537028) (lf 954863185621057590) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 112161729380396) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12544200349672429617172) (lf 8855491124144743727206) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 974903)) (node (node (lf 117108525670533) (lf 8043483061248158040088) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 981896874993221684) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 7010456379322219577356) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490077)) (node (node (lf 18143888187405) (lf 8855491081263790243864) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 128655343566906) (lf 14161633475) (lf 14161633475)) (node (lf 15369781444) (lf 891806189405683748) (lf 15369781444) (lf 15369781444)) (lf 3440987))) (node (node (node (lf 13221568645) (lf 10470121500) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 1053934678895394856) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449862223) (lf 8486484175180238897236) (lf 7449862223) (lf 7449862223)) (lf 7449960527)) (node (node (lf 1433739) (lf 15033171979) (lf 1433739) (lf 1433739)) (node (lf 7449468971) (lf 8412670155297269645356) (lf 7449468971) (lf 7449468971)) (node (lf 16577667223) (lf 6272568599774962565128) (lf 16577667223) (lf 16577667223)) (lf 7449862207)) (node (node (lf 12282175639) (lf 8633850929201975492632) (lf 12282175639) (lf 12282175639)) (node (lf 434201) (lf 1035947767908483124) (lf 434201) (lf 434201)) (node (lf 12913153249393756454942) (lf 8559982885914686996500) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391789)) (node (node (lf 4228128799) (lf 918820090991247388) (lf 4228128799) (lf 4228128799)) (node (lf 1026932878448541828) (lf 9150639005135377612858) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 8191210143922015158310) (lf 135805324288199) (lf 135805324288199)) (lf 3424615))) (node (node (node (lf 9740061028098481635332) (lf 1026913083346157608) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 8043735271623384268840) (lf 128104447402121) (lf 128104447402121)) (node (lf 101553901350691461298487312) (lf 8855491114249139077204) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 62129856913457)) (node (node (lf 10805715085) (lf 1053958870097805396) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 9150611975841031946284) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287332377) (lf 6494019600652427411464) (lf 53332287332377) (lf 53332287332377)) (lf 3514795)) (node (node (lf 5972959257) (lf 112160387203096) (lf 5972959257) (lf 5972959257)) (node (lf 12752216218) (lf 1080992560946430004) (lf 12752216218) (lf 12752216218)) (node (lf 123710025179345) (lf 7969930269934786052116) (lf 123710025179345) (lf 123710025179345)) (lf 3350935)) (node (node (lf 123705863938201) (lf 116558702215196) (lf 123705863938201) (lf 123705863938201)) (node (lf 99739700883462732043010058) (lf 136353669906516) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454243941) (lf 8191246185913173721150) (lf 62129454243941) (lf 62129454243941)) (lf 3408241)))) (node (node (node (node (lf 286731) (lf 3441021) (lf 286731) (lf 286731)) (node (lf 55528894275589) (lf 8634058096983858167836) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921869) (lf 136355548954736) (lf 44535388921869) (lf 44535388921869)) (lf 1117024664621465828)) (node (node (lf 42334217805837) (lf 116557292929076) (lf 42334217805837) (lf 42334217805837)) (node (lf 102816082649251) (lf 981879282806980652) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728707) (lf 9150612004428334268512) (lf 1728707) (lf 1728707)) (lf 811091)) (node (node (lf 1220629) (lf 1117018061242564708) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 1080966172666970164) (lf 3557187619) (lf 3557187619)) (node (lf 50033349713947) (lf 6493920523659648335884) (lf 50033349713947) (lf 50033349713947)) (lf 3277079)) (node (node (lf 102814874558611) (lf 8412697165899917639704) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926021586976) (lf 8634085132875273601078) (lf 175926021586976) (lf 175926021586976)) (node (lf 15772442787) (lf 972865486348124192) (lf 15772442787) (lf 15772442787)) (lf 3211601))) (node (node (node (lf 1597579) (lf 756688309610414104) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 94569274638376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713499443340) (lf 9150593979034708475980) (lf 112713499443340) (lf 112713499443340)) (lf 130857656139978)) (node (node (lf 647185) (lf 1080963973643681799) (lf 647185) (lf 647185)) (node (lf 96768634470540) (lf 125355869110316) (lf 96768634470540) (lf 96768634470540)) (node (lf 118761551708356) (lf 5460866824533992112136) (lf 118761551708356) (lf 118761551708356)) (lf 2023655)) (node (node (lf 954846693886673028) (lf 8855139800492854706200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 104465886920854) (lf 1053954470104891444) (lf 104465886920854) (lf 104465886920854)) (node (lf 6241869853) (lf 7010483400919983849484) (lf 6241869853) (lf 6241869853)) (lf 3195173)) (node (node (lf 10478164982626875768844) (lf 8043537106642709839900) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 55531042086981) (lf 8412670162993851039802) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 909823886718533668) (lf 61029942616103) (lf 61029942616103)) (lf 3277151))) (node (node (node (lf 73735) (lf 1008892087498440732) (lf 73735) (lf 73735)) (node (lf 3288670245) (lf 9150404808059149271080) (lf 3288670245) (lf 3288670245)) (node (lf 16040730831) (lf 8412724220483030745172) (lf 16040730831) (lf 16040730831)) (lf 132507192090831)) (node (node (lf 1695919) (lf 15436177510) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 9150539918246993887276) (lf 11879702699) (lf 11879702699)) (node (lf 16577716423) (lf 8191029983444245594120) (lf 16577716423) (lf 16577716423)) (lf 210014103650366)) (node (node (lf 1677910037) (lf 918817891967991832) (lf 1677910037) (lf 1677910037)) (node (lf 335897) (lf 1026943867054456884) (lf 335897) (lf 335897)) (node (lf 14967070927) (lf 7010483405318030360596) (lf 14967070927) (lf 14967070927)) (lf 3211569)) (node (node (lf 6375596059) (lf 1026906483658752028) (lf 6375596059) (lf 6375596059)) (node (lf 1468216364241534982) (lf 123158993305676) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 127008828350631) (lf 8781559997477323096102) (lf 127008828350631) (lf 127008828350631)) (lf 3342697))) (node (node (node (lf 6198790635083801870468) (lf 94561490010119) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044931881915957384) (lf 8265123222106065813544) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 123709085556881) (lf 8486511200076538052698) (lf 123709085556881) (lf 123709085556881)) (lf 1657386792662138928)) (node (node (lf 11879456905) (lf 1008926172627337306) (lf 11879456905) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 9150666019036560490540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15101272277) (lf 8191120055436793167880) (lf 15101272277) (lf 15101272277)) (lf 3260681)) (node (node (lf 88520954929289) (lf 125354526933016) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 936831191234150422) (lf 123709622460577) (lf 123709622460577)) (lf 3195205)) (node (node (lf 1008894837687255184) (lf 136349911810076) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 113813212455107) (lf 131956025983066) (lf 113813212455107) (lf 113813212455107)) (node (lf 66528037642341) (lf 8560226106682844512324) (lf 66528037642341) (lf 66528037642341)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 8634085118581622439964) (lf 1368103) (lf 1368103)) (node (lf 12249052440094493458500) (lf 8486457149184428113996) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1925227)) (node (node (lf 95118293082253) (lf 125353654517812) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695816810634) (lf 1053936877918650412) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1744981) (lf 8855491120846208843872) (lf 1744981) (lf 1744981)) (lf 2023651)) (node (node (lf 46731190509573) (lf 1080992562758418538) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187605) (lf 14630469684) (lf 3557187605) (lf 3557187605)) (node (lf 12765561280206010400794) (lf 7453151215494289850380) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3195163)) (node (node (lf 837755303000948874) (lf 8412724187497681911832) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 5033746499) (lf 8855464076158700388406) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339076) (lf 8560081971703559094304) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3375445))) (node (node (node (lf 7158066364012550996100) (lf 10201686040) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 9150359772062875484200) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 8634112166567665778764) (lf 5436465223) (lf 5436465223)) (lf 1071985919098699946)) (node (node (lf 385055) (lf 1008908580441292858) (lf 385055) (lf 385055)) (node (lf 11812577420) (lf 7822338316140471222316) (lf 11812577420) (lf 11812577420)) (node (lf 14967054547) (lf 7453115184498247565320) (lf 14967054547) (lf 14967054547)) (lf 8121147481)) (node (node (lf 30238650343447) (lf 7822176175558769311768) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974220062870) (lf 1008922871206674484) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820749) (lf 7010528436916257636364) (lf 6241820749) (lf 6241820749)) (lf 3227943)) (node (node (lf 88521223348365) (lf 9150341751067296202780) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 8855419042361449857082) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1071961172301299748) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408225))) (node (node (node (lf 1122439) (lf 1053928084040663068) (lf 1122439) (lf 1122439)) (node (lf 7046766629) (lf 119858042454056) (lf 7046766629) (lf 7046766629)) (node (lf 14966972615) (lf 9150593983432754987092) (lf 14966972615) (lf 14966972615)) (lf 1080995317913796814)) (node (node (lf 5435957261) (lf 16643981323) (lf 5435957261) (lf 5435957261)) (node (lf 11745452199) (lf 8855419034664868462636) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568621060294) (lf 7305604282303086018568) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 16644964576)) (node (node (lf 1677910025) (lf 1026904284635496472) (lf 1677910025) (lf 1677910025)) (node (lf 34638576050203) (lf 1117015860944044084) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 8560009907512451268628) (lf 53332690018385) (lf 53332690018385)) (lf 3424565)) (node (node (lf 1318945) (lf 1116978477548339228) (lf 1318945) (lf 1318945)) (node (lf 12027736546106338197510) (lf 131955086458956) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805189808295) (lf 8781505956480817807402) (lf 135805189808295) (lf 135805189808295)) (lf 3457387))) (node (node (node (lf 756688309946753158) (lf 1008900883591462956) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1400875) (lf 8486511172588747358248) (lf 1400875) (lf 1400875)) (node (lf 1008921229322190992) (lf 8634103167064992415834) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507192074449)) (node (node (lf 14027202705) (lf 1080983766665396314) (lf 14027202705) (lf 14027202705)) (node (lf 97318390276241) (lf 981884780365135924) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272217) (lf 8781505937789120135176) (lf 15101272217) (lf 15101272217)) (lf 3195149)) (node (node (lf 119307817394313) (lf 136349643374616) (lf 119307817394313) (lf 119307817394313)) (node (lf 516127) (lf 131953610063926) (lf 516127) (lf 516127)) (node (lf 1859683) (lf 765696601867190298) (lf 1859683) (lf 1859683)) (lf 3227975)) (node (node (lf 1335331) (lf 8486421093999130017820) (lf 1335331) (lf 1335331)) (node (lf 129206375243971) (lf 128657893703776) (lf 129206375243971) (lf 129206375243971)) (lf 13282196222757368004648) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952419553286) (lf 8855464061865049227292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 8265123241897275113548) (lf 114912724082885) (lf 114912724082885)) (lf 1630363545429098538)) (node (node (lf 112710479093893) (lf 136348770959412) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131685) (lf 8633895976193365557292) (lf 26941055131685) (lf 26941055131685)) (node (lf 51132995510293) (lf 9150621013826612281444) (lf 51132995510293) (lf 51132995510293)) (lf 2023543)) (node (node (lf 117108525670547) (lf 1117024658312331376) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309031) (lf 15704342580) (lf 4228309031) (lf 4228309031)) (node (lf 122060489244874) (lf 8559955859918876213260) (lf 122060489244874) (lf 122060489244874)) (lf 3375389)) (node (node (lf 1286173) (lf 8486529178191163850776) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 8855491097756464660534) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 7969876233336327274528) (lf 128108474425541) (lf 128108474425541)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 85771235524636) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 981877083783725096) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989323) (lf 9150639015030982262860) (lf 6375989323) (lf 6375989323)) (lf 62129856929839)) (node (node (lf 1187979) (lf 1116994971498381370) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 8855355984270085161004) (lf 4228259887) (lf 4228259887)) (node (lf 16577716441) (lf 5903624711100845686792) (lf 16577716441) (lf 16577716441)) (lf 16712016089)) (node (node (lf 10256632915856673923078) (lf 8855193843688383250456) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 450585) (lf 1080980466318344244) (lf 450585) (lf 450585)) (node (lf 6510338139) (lf 5903633724897170210836) (lf 6510338139) (lf 6510338139)) (lf 3162411)) (node (node (lf 86321998758028) (lf 8043555121041219354652) (lf 86321998758028) (lf 86321998758028)) (node (lf 125907840311429) (lf 8855446063959214129210) (lf 125907840311429) (lf 125907840311429)) (node (lf 128108608643239) (lf 1071975465952673828) (lf 128108608643239) (lf 128108608643239)) (lf 3391845))) (node (node (node (lf 1122313) (lf 774711504212951080) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 128654135607336) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 9150611997831264501844) (lf 1712209) (lf 1712209)) (lf 1080995317645164718)) (node (node (lf 3288604689) (lf 1080976070084001868) (lf 3288604689) (lf 3288604689)) (node (lf 16040452263) (lf 8634085127377715462188) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568620961942) (lf 8560009900915381501960) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3252619)) (node (node (lf 1677893641) (lf 1116976278525083672) (lf 1677893641) (lf 1677893641)) (node (lf 1414164371814563866) (lf 1117018059967332404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12986944728738600517712) (lf 8781505944386189901844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3440955)) (node (node (lf 2214797329) (lf 8412553052910864777244) (lf 2214797329) (lf 2214797329)) (node (lf 1035941177349128326) (lf 125358553464916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076843046387410583718) (lf 8781559999676346351658) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3285391))) (node (node (node (lf 352267) (lf 1053936880133685292) (lf 352267) (lf 352267)) (node (lf 90068884478223274941366282) (lf 8855473075661373751336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898653840) (lf 8855473103149164445786) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 16175145169)) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 1053942375476805684) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 136903762026649) (lf 7674755336560062316552) (lf 136903762026649) (lf 136903762026649)) (lf 3211535)) (node (node (lf 972861642219094152) (lf 8855355973274968883224) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819316918) (lf 8265096208204882935862) (lf 12819316918) (lf 12819316918)) (node (lf 15504023779) (lf 8781415875692177211418) (lf 15504023779) (lf 15504023779)) (lf 3162443)) (node (node (lf 11476983971) (lf 8265096193911231774748) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 128658162139236) (lf 129207314768067) (lf 129207314768067)) (lf 136904835916005) (lf 3449251))))) (node (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 9150539909450900865052) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478159274122) (lf 136354877866086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 136905372803301)) (node (node (lf 1663115) (lf 1105972) (lf 1663115) (lf 1663115)) (node (lf 129204361732267) (lf 11543150636) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916739) (lf 8486529217773582450784) (lf 14295916739) (lf 14295916739)) (lf 974947)) (node (node (lf 14161207443) (lf 1080987065200279648) (lf 14161207443) (lf 14161207443)) (node (lf 1080961228892078224) (lf 1008908577555300404) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 52233044189211) (lf 666609713080860684) (lf 52233044189211) (lf 52233044189211)) (lf 3162391)) (node (node (lf 50031738740763) (lf 8855392002071987912728) (lf 50031738740763) (lf 50031738740763)) (node (lf 516129) (lf 8486484158687564480566) (lf 516129) (lf 516129)) (node (lf 15504007363) (lf 8781505947684724785178) (lf 15504007363) (lf 15504007363)) (lf 3457357))) (node (node (node (lf 1597575) (lf 702645114081869848) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 8855491083462813499420) (lf 127005875314855) (lf 127005875314855)) (node (lf 936861435992506508) (lf 8486511192379956658252) (lf 936861435992506508) (lf 936861435992506508)) (lf 131407411962027)) (node (node (lf 7527046280383705464964) (lf 981884783653765174) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351104630041640972) (lf 116559775957036) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311307530437) (lf 9150639029324633423974) (lf 119311307530437) (lf 119311307530437)) (lf 16712130791)) (node (node (lf 702645114753925252) (lf 8412417942723020161048) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135802505322663) (lf 1008918473160097844) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321755) (lf 8781343810401557757964) (lf 6510321755) (lf 6510321755)) (lf 3522845)) (node (node (lf 10478164982626875818004) (lf 9150638986443679940632) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 131953878499386) (lf 15235375299) (lf 15235375299)) (node (lf 15571132612) (lf 909820588183601188) (lf 15571132612) (lf 15571132612)) (lf 3473755))) (node (node (node (lf 10000375941) (lf 954848891969896476) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 1080956277062271016) (lf 2751782921) (lf 2751782921)) (node (lf 14027448523) (lf 8634058127770183745620) (lf 14027448523) (lf 14027448523)) (lf 7449960495)) (node (node (lf 1695883) (lf 15033524320) (lf 1695883) (lf 1695883)) (node (lf 4228243495) (lf 8486457131592242069548) (lf 4228243495) (lf 4228243495)) (node (lf 14967005383) (lf 7231799291609604079624) (lf 14967005383) (lf 14967005383)) (lf 210014640652382)) (node (node (lf 12282159251) (lf 9150359763266782461976) (lf 12282159251) (lf 12282159251)) (node (lf 991285) (lf 1053962166686400564) (lf 991285) (lf 991285)) (node (lf 15101321435) (lf 720657306655916052) (lf 15101321435) (lf 15101321435)) (lf 3457325)) (node (node (lf 6375612447) (lf 954848888547082268) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276495052932) (lf 9150666026733141884986) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608413863) (lf 7453376409769309945894) (lf 128108608413863) (lf 128108608413863)) (lf 3457383))) (node (node (node (lf 9740061028098951421958) (lf 1035920282600914984) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 128104984289417) (lf 8265096200508301541416) (lf 128104984289417) (lf 128104984289417)) (node (lf 12396716473473078771728) (lf 9150639019429028773972) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 62129856716849)) (node (node (lf 11879456909) (lf 1080980467862077524) (lf 11879456909) (lf 11879456909)) (node (lf 3288702993) (lf 8855473077860397006892) (lf 3288702993) (lf 3288702993)) (node (lf 66526426865689) (lf 7010528434717234380808) (lf 66526426865689) (lf 66526426865689)) (lf 3178761)) (node (node (lf 5972893705) (lf 116558433779736) (lf 5972893705) (lf 5972893705)) (node (lf 104466155389082) (lf 1117021358502264884) (lf 104466155389082) (lf 104466155389082)) (node (lf 123710025179297) (lf 8191291198819703324692) (lf 123710025179297) (lf 123710025179297)) (lf 3408193)) (node (node (lf 123705863938193) (lf 123155772080156) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291179273090748661770) (lf 123159932829786) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500755045) (lf 8781560010671462629438) (lf 66527500755045) (lf 66527500755045)) (lf 3441009)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 88253503491431971867082756) (lf 9150566931048665137180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 42336231399437) (lf 8043735291414593568844) (lf 42336231399437) (lf 42336231399437)) (lf 1080992019110461608)) (node (node (lf 80999653353768227677749252) (lf 116557561364532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129205167022243) (lf 1008900880973856812) (lf 129205167022243) (lf 129205167022243)) (node (lf 1728659) (lf 8634112177562782056544) (lf 1728659) (lf 1728659)) (lf 811059)) (node (node (lf 29139004497941) (lf 1053968765970890854) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187603) (lf 1116994970222805044) (lf 3557187603) (lf 3557187603)) (node (lf 12765570287955625001034) (lf 7010429357724455305228) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293463)) (node (node (lf 120407060603027) (lf 8634058094784834912280) (lf 120407060603027) (lf 120407060603027)) (node (lf 1597507) (lf 8855446061760190873654) (lf 1597507) (lf 1597507)) (node (lf 8634112179769926238370) (lf 6494001599448057430048) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3244369))) (node (node (node (lf 1335443) (lf 83571943833624) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 7822194198753371848744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114362968211596) (lf 8634103159368411021388) (lf 114362968211596) (lf 114362968211596)) (lf 130857656139946)) (node (node (lf 253963) (lf 1116992772206690358) (lf 253963) (lf 253963)) (node (lf 11812577450) (lf 126455380754476) (lf 11812577450) (lf 11812577450)) (node (lf 118761551708308) (lf 5534653800828964536328) (lf 118761551708308) (lf 118761551708308)) (lf 16577781943)) (node (node (lf 954848892909928580) (lf 9150287705672744402968) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135252682399910) (lf 1080976068271767604) (lf 135252682399910) (lf 135252682399910)) (node (lf 6510321749) (lf 855760899175383052) (lf 6510321749) (lf 6510321749)) (lf 3227941)) (node (node (lf 88521223397525) (lf 8264898035527627112476) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042021381) (lf 8634031091878768312378) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 972874282441244708) (lf 57731273252903) (lf 57731273252903)) (lf 3318163))) (node (node (node (lf 188423) (lf 1008892087766876188) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 102265856147496) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893198023) (lf 8486511196778003169364) (lf 13893198023) (lf 13893198023)) (lf 132507192058063)) (node (node (lf 927837190414745734) (lf 15704612970) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11879702695) (lf 8265123224305089069100) (lf 11879702695) (lf 11879702695)) (node (lf 14966907031) (lf 5903651732698609958920) (lf 14966907031) (lf 14966907031)) (lf 2040049)) (node (node (lf 18143619768329) (lf 954846689523826712) (lf 18143619768329) (lf 18143619768329)) (node (lf 991273) (lf 1035951066443415604) (lf 991273) (lf 991273)) (node (lf 123160269373646) (lf 7674566191972782178324) (lf 123160269373646) (lf 123160269373646)) (lf 3309873)) (node (node (lf 4228112407) (lf 1035913683047710748) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 125358016593996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941383) (lf 7010555475006696325162) (lf 135805726941383) (lf 135805726941383)) (lf 3359083))) (node (node (node (lf 684626317392527492) (lf 94567060111404) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 127554691580040) (lf 8486484150990983086120) (lf 127554691580040) (lf 127554691580040)) (node (lf 132505178579089) (lf 8634085152666482901082) (lf 132505178579089) (lf 132505178579089)) (lf 1657386792661942320)) (node (node (lf 14026940553) (lf 1026940571136852058) (lf 14026940553) (lf 14026940553)) (node (lf 97318524526761) (lf 12214255668) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711885013) (lf 8781415865796572561416) (lf 16711885013) (lf 16711885013)) (lf 3293449)) (node (node (lf 119307817394327) (lf 126454038577176) (lf 119307817394327) (lf 119307817394327)) (node (lf 4228341815) (lf 119858981978166) (lf 4228341815) (lf 4228341815)) (node (lf 15101272225) (lf 720660605190799386) (lf 15101272225) (lf 15101272225)) (lf 3227973)) (node (node (lf 123156108116120) (lf 7822338307344378200092) (lf 123156108116120) (lf 123156108116120)) (node (lf 120410416455883) (lf 136354072559706) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454227497) (lf 8191327254005001420868) (lf 62129454227497) (lf 62129454227497)) (lf 3391859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 8855446047466539712540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249052440094493458444) (lf 8634031101774372962380) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 61030076801099)) (node (node (lf 112710479126669) (lf 128651921014836) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913990596238000266) (lf 1080958476085526572) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 51132995625029) (lf 9150639026026098540640) (lf 51132995625029) (lf 51132995625029)) (lf 2023635)) (node (node (lf 46732801187861) (lf 1117021359509012586) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557072917) (lf 15033172020) (lf 3557072917) (lf 3557072917)) (node (lf 122610245066907) (lf 7674512144379207122956) (lf 122610245066907) (lf 122610245066907)) (lf 3244315)) (node (node (lf 981870491076804746) (lf 8486511163792654336024) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13356277955) (lf 9150611981338590085174) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339044) (lf 8191210140623480274976) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3424597))) (node (node (node (lf 1089541) (lf 954846693215076376) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 11274715176) (lf 1384489) (lf 1384489)) (node (lf 6376005711) (lf 8855473095452583051340) (lf 6376005711) (lf 6376005711)) (lf 1957999)) (node (node (lf 647199) (lf 1026922978950807610) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 8043699245025388494892) (lf 1433647) (lf 1433647)) (node (lf 14564352199) (lf 8190984947447971807240) (lf 14564352199) (lf 14564352199)) (lf 8121032793)) (node (node (lf 84022336846697872777953286) (lf 8043537104443686584344) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 450613) (lf 1026937269984591924) (lf 450613) (lf 450613)) (node (lf 6241820701) (lf 7305676342096147333132) (lf 6241820701) (lf 6241820701)) (lf 3260711)) (node (node (lf 720662262378037388) (lf 774704901304713244) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125908377182403) (lf 8412724206189379584058) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 972888576092618788) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145))) (node (node (node (lf 1237127) (lf 1080949681804935196) (lf 1237127) (lf 1237127)) (node (lf 57727112224777) (lf 123156577386536) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714439) (lf 8486529211176512684116) (lf 16040714439) (lf 16040714439)) (lf 1080995317913796782)) (node (node (lf 2214731785) (lf 16644137080) (lf 2214731785) (lf 2214731785)) (node (lf 12819226795) (lf 9150566939844758159404) (lf 12819226795) (lf 12819226795)) (node (lf 999917878626533526) (lf 7453178234893030866952) (lf 999917878626533526) (lf 999917878626533526)) (lf 3187075)) (node (node (lf 48929945346057) (lf 1035911484024455192) (lf 48929945346057) (lf 48929945346057)) (node (lf 32439015923739) (lf 1035953265466703924) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018337) (lf 8781370836397368541204) (lf 53332690018337) (lf 53332690018337)) (lf 3522869)) (node (node (lf 2214830105) (lf 8855256896282189807644) (lf 2214830105) (lf 2214830105)) (node (lf 127007486173379) (lf 136353133035596) (lf 127007486173379) (lf 127007486173379)) (node (lf 9076870068535266394310) (lf 7453376411968333201450) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506539))) (node (node (node (lf 1138699) (lf 1008900883859898412) (lf 1138699) (lf 1138699)) (node (lf 58827026571307) (lf 8634085125178692206632) (lf 58827026571307) (lf 58827026571307)) (node (lf 1080978823360118928) (lf 8855464095949909688410) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507192074417)) (node (node (lf 7674638256168252833928) (lf 1117012563684425818) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132503030833321) (lf 1008906378532012084) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711884953) (lf 7453376393276635529224) (lf 16711884953) (lf 16711884953)) (lf 3244301)) (node (node (lf 720660063086346376) (lf 8043699234030272217112) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228341815) (lf 136351656640566) (lf 4228341815) (lf 4228341815)) (node (lf 6913040483) (lf 792718200034066458) (lf 6913040483) (lf 6913040483)) (lf 3260743)) (node (node (lf 2617548835) (lf 8855355975473992138780) (lf 2617548835) (lf 2617548835)) (node (lf 129207314784459) (lf 131956428636256) (lf 129207314784459) (lf 129207314784459)) (lf 13282196226605860044840) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 9150611967044938924060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 8412697194487219961932) (lf 114912724082829) (lf 114912724082829)) (lf 1630363545428901930)) (node (node (lf 112711552835717) (lf 837769595577647158) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 8855256905078282829868) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200349672429731908) (lf 8855491123045232099428) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 991351)) (node (node (lf 86321931657349) (lf 6198808653873847435288) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309015) (lf 16107044916) (lf 4228309015) (lf 4228309015)) (node (lf 122060489244826) (lf 8781316788803793485836) (lf 122060489244826) (lf 122060489244826)) (lf 3391773)) (node (node (lf 18143888236565) (lf 8855464059666025971736) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 9150639002936354357302) (lf 13624729795) (lf 13624729795)) (node (lf 127558718603460) (lf 8191237162221244547104) (lf 127558718603460) (lf 127558718603460)) (lf 3277145))) (node (node (node (lf 4630814725) (lf 819740903416971292) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 1008898681950601256) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449731147) (lf 9150666036628746534988) (lf 7449731147) (lf 7449731147)) (lf 7584211047)) (node (node (lf 1187975) (lf 14228185172) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 9150503889449974857772) (lf 7449485359) (lf 7449485359)) (node (lf 14967054487) (lf 7969660047360073564168) (lf 14967054487) (lf 14967054487)) (lf 136905708339416)) (node (node (lf 10256632915856606773254) (lf 9150341748868272947224) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 991287) (lf 1117009263874179124) (lf 991287) (lf 991287)) (node (lf 53332690034719) (lf 693635708891643924) (lf 53332690034719) (lf 53332690034719)) (lf 3195179)) (node (node (lf 87971467526284) (lf 9150359765465805717532) (lf 87971467526284) (lf 87971467526284)) (node (lf 125908377182341) (lf 8486529196882861523002) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726957799) (lf 7305676356389798494246) (lf 135805726957799) (lf 135805726957799)) (lf 3424613))) (node (node (node (lf 79790579942186610048679940) (lf 92368036855848) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046766601) (lf 131952670539816) (lf 7046766601) (lf 7046766601)) (node (lf 62128917192781) (lf 8634112170965712289876) (lf 62128917192781) (lf 62128917192781)) (lf 1076488969238724782)) (node (node (lf 5436088337) (lf 1008922873824018516) (lf 5436088337) (lf 5436088337)) (node (lf 16040583343) (lf 8855446056262632734764) (lf 16040583343) (lf 16040583343)) (node (lf 1108007568218308758) (lf 7453232278088559411208) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3318163)) (node (node (lf 5972893717) (lf 100065759117336) (lf 5972893717) (lf 5972893717)) (node (lf 1414162721943142426) (lf 1053968763756265524) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12986944728738600517664) (lf 7453367392674450538516) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473723)) (node (node (lf 6509830169) (lf 8633913981795782049820) (lf 6509830169) (lf 6509830169)) (node (lf 1663051) (lf 126458065109076) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 8781587021274110623786) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309935))) (node (node (node (lf 614411) (lf 1080958477897957420) (lf 614411) (lf 614411)) (node (lf 90068884532267570048622602) (lf 9150620980841263448104) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (lf 16175145137)) (node (node (lf 10134659219) (lf 1035951068926492768) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026328744) (lf 1080963973643681844) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 136904298930329) (lf 8191264170624869285896) (lf 136904298930329) (lf 136904298930329)) (lf 3244303)) (node (node (lf 972865490711134344) (lf 8043735262827291246616) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819316910) (lf 8486457137089800208438) (lf 12819316910) (lf 12819316910)) (node (lf 15772459235) (lf 8781442897289941483546) (lf 15772459235) (lf 15772459235)) (lf 3195211)) (node (node (lf 15235080355) (lf 8412670146501176623132) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 131956697071716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 128108608659625) (lf 3473785))))))
set_option maxRecDepth 524288 in
private def p31800 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2040534e0380b2380a116c059045910060438400880b021c202423580b208d2118c059046108be02c822e846701641194299810a0a62148c08505210a4e0428292852b021414a4e0f810a383a14bc085052d0f7602d83dc8293015c0a4407580aa01d2052c0810149028e04080a29bf7020c6fd41978106065a0cac08303293c9e0228e389bef01646fb4f2585be3afa746c05702d23a32791c58b00691d1e3f587469e4315fc3194f1f80ae05b40a44f1d804600c41ee4f1b8ada11ea78cc56703d938461218e109e2f153c76fc48b0a45384606c8ede8f0b0c8439c47138eca1e1237dc8030e25078606e807f1c22156c0f086fa9e2b020c784407180aa01c2789c10100693c46546834715ad1ca639482809e1f0b6432f450d8a1a14243f6470181d601ba05dc701017538462198e109e1b03d4785c449019d3c2607a8ee78896033a37bc0171dce1bda370c6e101253c1e13380709e0b199c2314f0380fa3aea780c7710dcd3b8e1ca8ee29d2f3a5c05d4e7d858239f277fc0f51df53bf63b9877f900a1dfa77dc085059a033a201c08708053be602680bb0df6200c3738063000a39fa74ec2f9019d1dd605d8e9d02711bfe05d86fb0dfe200c3fa86e70eea018400383cc9def0c941c14407810e101a77ace2f08cd3bce02c82cf019d3bc619187389ddf0c8c75d4eed8866013475543cf809a0f3a774cee901753bae3c584629dd31bfc37580628e0b1c1405d4ee78fea1b6a772c04d029e04e2771c61907d51b7602686dc9dc31bec05d4e7f9cfe086276fc1550e711fbe40587ef0d253b7634083049db7013411e803900bd3b660a780d704860aec39c4ea7809a00ec0304e8b8ab2119a39cc04d1d4e1ebc39c8217002200147454ea7809a1bbc3878ea69d2f3a5c10e47438f5e1d0a3b7c7f50edd1dee3b2877a9daf19dc18246e18dc202ea37ec6fd017509ee1aa827a9dab0b441bf4ed380fa09ea3adc81910161d6a37cc7430f5e1be236fc6df0f253b46768810f0226280a768c985022e24aa767c2cf04593b3636087f910162022372c6e50f353b2e40c87a390161e8a764c6370bb11fee3fe87fa8e071c0c05d4ec7844e0cba762c34717893b0e188837706b53b060b680729d7f1134067473f88b2153a394c0bb0e521cfa39ec8030e793af60fd85b3043d1cd63fa87348dd71fd43754ebb809e02ec74e813e9c23038405d4759902e1d623a6c73f0e9a0bb23a5c74b05d91fb634986c11c221fb275cc8150d953ade73588158d82384440a4ead9bfa1eea74dc8050e7d3a5e74d87348e63014475646e18df6200c37946df81761b8438246d78e621ce436b86df0dce1de474b4eb58dfe02ea36ec0bb0df61bfc36b86dd0dce1dd474bce9700c53ace1c880bb079e1bfc758c7f50ee93abe39c87af0ef13ab60fd82189d570e541ea4ea982aa39ea385c04f01b209640aa80bb0df61bfc36b86dd0dce1c2c753c05f000604da37ac6f50e9b20143a64ea5810e3a8e22380ce9d433a7405d4e999d3202ea74fc7f50e153a763858e9b8fea1bfa74cc7010b8a04da3a7c6df0e9d3a5e00383ce8e0f200c3834e95809e00e406b814f1cf7017c05d8e7b0dcd1c663ee87189d0f3a1c3984e93839204da037c05500dd3a46401873080db01540364715900a1c523b8c8030ee13a3e05d87150e53201437e41e18dae1ca40f0419981060662746c0ff02911c3638687dd0e6d3a2e09b805f1d131c1c743c8030dcd38fe0438e3e9d0b1b7c39c4e8385b60cca740c8190fa3202c3e84e7f8e7202ec36f87029cfb07ec10b474b81761d2c73dc8030df501ce02a80729cf320743f4c66d0dc71b8c3f44e778d3e1b243fbc7f70d7139d629e855c9c470114711419b8106066a739c1ff0d351b9637288009ce314cc0ec855e9cdf05141994e6b8d3e1b2a3a9c80b0ea5158636085611cd62022736c6a50d9539ae40587b49cd3120c2788121095d1fc63f886928e431c843cbc7fd0f2d1e863d088170e39399e3d487b90ec139963ca8e63902e1e82730c0f105f91d563fe87549cbf025c0f381ba9cbb080416c82929cb70b5c1484e5985aa0a4a72bc3b9084939561fb842488fb1b1c3358815102e1f8a239c473018611f2729c01d00620f0a728c4cf098e042a715c39f1c55393e043844f073e101a726c2ed1c971cc4401874a9c93016c35683dc9c8f1ddc2e2c7dd0e1916ee1ee85bb0b8a1a6a722c0c7019600d2721c59b1c831b043df87fd1019135e35684d700b6113c1ee4e3f88a2101a71bc05501e638da71ec459019d38ee34a869909b1119635386be873b10cc232439b87360e7434d4e3981d6015471bc17500dd38d62b48e33889611ea718c0f1060538be3b888030f1538b6169865c9c57021c22783fe89bb137434b84d69c33021c1cc8e189c531124713c05b072e0f72712c44908f5388e02a80ef00e138862b48e1f8896153a70ec05508920f7270dc05501de01ba70cc41d088e0ffa70bc4c9096a05ea70ac52b07c2143c709c6c10f42384640b88069c1f07f41484e0d87c2187a705c7f90f7b202c3de4e098d821d1c3f5880e9c0f1a5c11383329c0b14ac1f085149c07174c6fb4e018a4e14426ffc103021206e23fbc7f71bfb205c40a4dfb8212065a6fcc487091200d26f2c2e90ce137166f48de50b6637126fbc1fd05aa08d26fac2e90549) (ReplayFast.packedGroup 6 0x3e8e21a8fa307a5356e15d82bf1ab5173e30c85ce8deb174c11a403d807a1bd2004c43f0c320b1406a840d01221bcc39e876b07ce0fa400480151f5a061c14050438f6e2032820c08505ae033a81fc62f1c9d03ee07d80fd1a051dd60278774a07b07e41508ed2a077161c81cc6af0d3540de06180c10cb540d604c82b0a0670ae40fc829d04f940c622185ab07a91bd620682a301261bd4176502f819a030c816c22f003e01c2806c44f20193a860e18ea1027940ae1b08e5aa0531874813c36d204b09d41b150238f52207c3d387d50c76186c183c6870d8d0bfe18380c105fd408613c863b1ba9407e05081bea03b37f4363501b8aee165a80cc7b7103d405e1b98e6c8263122c28f412b82620074095471f8e3e1ed280ac3a9093d404e3ea8feaa0230b5c1c0500f890a12b2806c39f07b9402e2f190098b2a1efc3e943c9a00a12921e0c3c100420f22338c7f30dc619c2803c04908420e641e150058f362032801c485095d400624284b09fff0ee4258461f900e1f3c30f4ffd828a3fee35884de9ff31ac41984ff78fe63fd63ea86209fe71a642d04ff1890612ba7f7c3b90b493fb6358814506613fae31d861e9fd315fc3164fe786e20d727f2c72510193f8e01a85830b3d3f86358814509e213627efc1910a3d3f762c180349fb714f42894fd98f2e12827ebc2d706fd3f563b6878c9fa704942584fd18b06160401a4fcf8f9e201a7e6c4e30942127c08683a9037e10bc0ea845d0ac53a761788e9c9f6714a47d94fcb83ce033a7e4c11703553f1e1af87590e393f16145862e9f8715fc2d04fc1900e0c2c3ac835e9d9b3b3435c4fbf85160d8a7dec30b06bd3eee03f807d1f693ee63fd87d29f6f076c0d44471889611c40674fb58af218827d9c4810a293ec616b836107053ebe02887791d623a1475a800d04313eb603f843f0f713eae04080e5019d3ea602480a49ec703cc7b14fa7872a3e961ea8fa39e02018a7d0c0f31dcd3e7e02787f51c8e04fa7cec03b01b209740314f9b8b0a18b27cccf0100c13e5e02080a49f2b041478f4f938a9a3e46245851c9f1f04140ca4f8d8b0a196a7c5c6630b5619227c4c31f026d3de607680451ef13e1e24585470a393c8e0a484bf03011d3635b85f68b9f0a740fc874c8b93163479143a38b92173c34d43a187460e8434d4f858ef60f32394c07d05860d543944f839d360a027c0ce8704313dfe1cd83c29efb11241ee4f7b890612b27bcc26700e13dde0fb8edb1d0e085a7bac45707b93d0e7a1821a9dbb03d476e4f739d223daa7b8c6f10f26119a67ec67b19f93dbe00d80709d7b0b040fd807d00a23ad438187350e863af27b6c2d30cee0c027b5c31d1cf93da602b80ce9ecf1b4c1824f65819a11d27b1c56903e13d861b4837e9ebf0b447844f5d8cba196c7adc5850c653d662ad84609eaf03b40374f5587220f327a9c7b90dce019a792c0571e493d462d483dc9e9f0e6c1e34f4d803a01ba7a5c219002a0f527a4c4591e5d3d1e18d821c9e8b0aec2d686650c9138f616f8e3c9e873abc1e94f418b0a177279fc70d04393cf61908e929e770c2c1ac4f398cc2183a79bc44908e93cd63ac88069e671ee438286e70ef6018c00383cc9c9b0aec2d686651c9a0862798c2190e761dec1e84eeb8f723baa797c2df0cb91be618d837a811f1be40474ebd842e3af41404f2d88ae389a795c7690d813ca616f8f0d88ae033a3a6c2b90e9a09f2783c2df06fd3b9639a878e9dc739042cc4ee18e0e3a4a76cc0e300e13af618d8eab86a60dea74bc397078d3a5637580629d173a2402f4e7f80be3a24749481785be0e02397c20f0e5e1d02409c14b00cd2046358832e8dc33abc1ea407980f21b82407c0511cfd202e0288e968b77016c2dd46d780a61b5a404c1c31d29135e26b84d884f701f413d4805886e3a2a401c07f1dc51ff60298ebc8feb10f475547f180b63c1a3f5c05b1e191f860e18ee48fbf070c76c43cf886a0f3a031c04d00c5017e026805e80cb01340324061809a0182033c04d00cd085e0288216812701e4049427d80fa09f20c4c07b0311062e03d818a87a3014c1e8408f80f2023a1f3c07f07cd0f3602983cc87ab014c1ea43d380a60f4a10dc0510435087e028821e8433014410c421d80a2087209fc04f027d04e602781388277013c09d413d809e04f209bc04f026d0f9603f83e487d301fc1f4409180f20242140c07d05010fae03f83ea84ff01f413f47dd8ffa1fc23e2c7fd0f891efe3fe87be8fb7202c404474590161d1238fc80b0e3d005e3fa80168f931fd43e4472f8fea1cba3dcc8031dc11df640187da8ed7200c3be47698ed61da23b1c76b0ec51d5e3b587568e931dac3a447278ed61c9a3dbc7b90f6d1ea63dc87a88f371ee43cd47898f721e22392c7b90e491f563f587d48f8f1fac3e347878fd61e1a3e0c7eb0f811f3e40b87ce8ecb1d943f047cd8eca1f323d8c7650f611e4e3b287928f5f1ebc3ef47cb8f5e1f2a3d6c7dd0f591e7e3ee879e8db3201436c476d900a1db2396c8050e591b0640986c0901b2044360480990121b02403c8070d811fce40786c08db7203436046938fe61a4a00bc6db002d1b6636c80169cfb014473e4e9381fa013c7494ecf80b23b3a72ec0851cb939660428e589cb7021472d4e2581de389271ac0f31c690ffe04383fe814f)) (q (ReplayFast.packedGroup 6 0x7f472c511b858e0c744055119a0da1a6c3158298a22f03ac03a511582c2035c02f5113807e164c1d8511188a214642a74f678b160fd4316465781e23d9c0f946558caa033432b510f85160aba886c6950d32098c739910b859e08ba884c0490145441e022806ea1ab03b486a510586121fb2864c5b32191440e2948481093d433e0fb90cea087410c2b151018a32065a87fc1c301ba1dd287ec1d1027143ee20e8e1920060f0a87cc59f0d3212c287bc483096143d619187dea1e715f42cf50f18c7e16d2877c05b00ae1a6434a84dea1db18fc1b9905aa1d707ec407473185821cc27bbc23d1eed41c63589070a1d3004c1ea50cf8472433a873c19106c943963bb8eb10b8a3ad40058138a1c715f42d050e18d321a5426d46138c2618442be85a48bbf15dc2ca45db8bbe1a542ed50df9a0a436e0e18d009fff003c1ea4def8e0e04da6c8c4831ffd3366050842e999f0e541f24cbb839237ba659c12f02ed230e4618cbd195a068465d48c3918632cc0d18cce918706940cf8cb0917f082c2cd47b39b22138486d814b09de336c45088c319b222fc86e87b31bfa405a86ec52f0abd3e9600a80051f49436e6c884f71065436645f81171085364602d80571b22137286bc6a9203b016c02b848309b53e362ee8f8d0bbd3646065805b00ae153c354848b09b534f60a88cb89987330c0a68cbc82bb05840ae81551a79363e10f870d027d337680e87b299b7016402b86ab0665336646181df106520be02c8055105e364466e482f80b201544178cdb047e3362417c24b04ba363a414c829069a0d1442f4829905e0d0c414421383ee1dcc3bc872d1d0a1f2c109821b067217d286ac26700e9434e00f822ca1a31bb43bb83cd000e0182867c2bb101d1e160aa87848daf1b5c10c50cd86ca0a62865c1f721930b2410c50c788c23a5674a878ea18b011403950c38ede1e026cace4507b936466ca82431b2124be497834712413bde16d8ef6a183030c060865ea17f108485ec39907fd145e28b819aa17739cc11650b98a16062a07ec1c901fa04fa85bc04f03a21c0a85ac48d074e1a6a859c5191c5542c6160821ea15f073c09f50ad87de3e4a453c8a70c9142ae1a68345149142a62298625074e1002853c7f30faa186a852d0a5214e249c08989fea14f043c08b8982a14b25544e68111166d428e02c822f0056033a850c5110f4206a284fc6a10d714276241909b8d621a6a84cc5790b29425e0a286b1212b122c28e900d09bd408e29e90230d1a1a2430d90939d021b1a811c53d20463a3224cc68d0932166220dc7f30f0e106a848c6b109a93e06217856b09593d6e31d85792012186a746c5270a7a143a6f4c6390af6186a6d5c0a10561366604380851eb5361e170866c8fcf1efc3f34d85922617ac4354d839f02018a6c0c087010a1a543194d7b8aee1fb26bbc087010614826bad0430abd35ce6fe86c88d271a4c69dc79b093d34be3ed87f91a571a7c35c4d23821a06f2476c4ed1fe1229e3d787029147351c0d08d06912b1b0439381aa911f0a8414e8d3a90cb34bc14f8daa90b7216c102820b10c9216e43082071129212e2bc85969093021469188490342068c6a448499a4602040428d0b033e34aa420c5e30b4120f62728481094116e604380830b7120de41e88411062045c41b48418222043c447483d904e20f40898848907f020404280831a4235d414f8d768b7312142914311a122228c746884100520524062837b062220fa1adc5b90d350c46425885b062214b484188f68623216c188808701061b043b1835b030a3b7c47b484b818e031405e8087010a13dc36886cf2106153c0f88f5d0c6223b4453884b109e215c42a853d0c7637a2453c185114d23b60438085010635ec6c08d831b0a35cc6c385570c32240a453c8ed11ea23cc31d81db1b3120fe05e88b10da2420c0f8883f114d42461b88840a11f1fcc371866aa11b09e41af861d21171f543af4d718fd21fca6a0c7f30f821652691c081010a020c6918d71034a35027d3c43b1f4d42262be869a9a5b3f3c30e4d25902a1b22455cd2d1a4920fe041883f115606140ed8d72a0ef120429e8e149a5b41dc6a681a31a59228e19f88a29a4b34946b9508788f610aa842c53d0a21420e04380831dbd4206458833711393a36040808320ea3a340de50758102020c0dd48418102020c83a884121023a340dd5081a0ea210483fc081010606f2442c337110941f6040808302d605bc0db507b8dc61fca83ccfd90db5350e802849e9a4b350c0d28d24a0ef067c0d08d0ea0eb067444f8087018a0dec06380bd010641d445e86d103e222d478b81db06e6365c290853d116541d619f889ea0e70b540fe822ea0e3051424184ad09b2136c22a8e26a0df190c3ed881920b50d66403875906b141b6100869aa0d71a6c1008368a0d31e8c3da855ea0cf01f415c8702a0cb10ec1ca83d51dfa0faa831c43f20c30e542d983d4a0bf16cc1e94def81fa1dd26cfc131080d055e0ab813c9b3b36742aa855b1b3d36766f785591b3941761b08194a0b71a8c364505981e2033a82bc681089211da82ac5ed1809414e2f485e717fd411602b9044a0a3122c7ef504f8af21662826d041019e020c1b4504b881a102c68850498cda1b8c3ff4f999f320f32823cd1902ae3402822c05b09b93eb607980e51a2d) (ReplayFast.packedGroup 6 0x24048a988f8977709d45dd8fc122de2ef25ddcfc1177537a61a38c8c9b3b454c6454d65809e3a823acc26d0eb1355e27086be8eb335941f788e11aae1d626b4c34718b9359e1a38c669acb1d641f7808711ca02fc6abc47b0d060ad26a9cfb9213d29a6534834918b935468a987f32026316a5dcc4e322a63002472c557111b03d415a47598eb210bc28d83f3111a239434a8d4f17721b526a7c2b51a9b19fc2d04bb98d2a1aec2d04ba38ff21ae24ebc34113ad239683688a585320b3415a488d91ca0f1a421cfc117891d6621783f3010e064c1b082890eb2210c1de803500ae0164446832d066e2292421c27507be2e8a3acc289032610bc1d4818307e6021c5dc83bd0eb200d405f81f1110e210c86c8d4c97732ee421783ef07e6021c1e380190aae0ad417c91749a9b1c840ed8d530aaa353a5dcc51b0d3615d45dc827507be3fdc5f04bb98a361a6c1448193085e0fbc1f9808717720ef487780349773146c34d808707be0f1c00c804b0aae0ad407882f905ea15d413a8d9b17722ec2390c1171a961c842524d4b83b6069a5dccbb922a62ffc89b89e90c76076c6ab4bb997fa27ac52e811703b608246a34bb18fe61f543108b1c9757224c8a9889697472f844efd15317b9276e19f89c0929307f416a829891cf045c0ed8d4b070a3532472c01d032923860608299005e0652426c8e518ce0ce45c04759820204ba1bbcb67067e2bf2136c51b03060fbc1f98275010e0f7c0448421083e027c04c885304da0ddc2ab8f8f129216942ba86950afa446416a833513b6213447388e11f921c8c38e87d50eb2188c7de8643177121364268c5093b72c1c5a88b4f15ee190c761908b0c45252647188e1112a239e7e089da91c72d348a98b5091c33f045d5484d942a36745dd4557850a033a1bbc891109a225446f426d810e214c044851b030609d41ef826d0aae3e3c47085a70b4a1a542be911905aa0cd41bb88e311ca181c5d1830b06be1d843928fb70eb70d1c5034377960a2cec59c8af30d46190c1bb8ec30eb61b22470c18304ea0f7c41488e322a627fc4708bac91cb201c7e087cf1fd62ec2471cbaf140623861858fc71f6d214e16b905d0046033a414cb3722a62cea2abc18304ea021c1ef8193051204bc01a88e5108e454c47085a70b4a15f447181f110523edc47387230faa37a2136c08904da169434a857d0aae3e3c84a48259aa235942ac8d688aaf169c2d288530402060c0438193025e00d402a805703e2155c41486d50d7a22540bd814d104920a602b80550c1205dc41448538aea060c13a83df1fee359a428c95d067e2522136c08904da060c13a83df10a222547e089df22a62772428c18304ea021c1ef8285019e214c44a885122a715e47fb4fe7868e287a6f5c3471451367608b830b1f8e06aa429c853112b045c44a4d9b85b2196a136c51b030609d41ef826d0326220a6b3c9d103b63f9a2abc4e10aae15542ad8d9d0936354a2abcd671bd6155c6cd4fe7a2a62742441c8070eb21f3c44d86210d1e15e41af8b0884db0aac0448183010e09b47f38883006a41b48bac6a90da93f9e0c18275010e0f7c34286cf0bc6220c01a906d05121a748b988070fb61d643e787f911361ae4310857916b9226e7f38b0a910720ec0ed915290bf226c19f888284db0aac0f882d9010e196c32f867304da00d4356906c905f0d3c522426d80aa016441d826d03b620bc42f517389c62c828b8cb6916ce45be7e78fea9acf126c6b385571a9d43c627184e512b9428629690a0a18f036c863472983961ca2868c6a321e1223e06d90d08f0b091c3c24865911e21927d1c0db1f4541c627890709f3f07447cf4f8b88863e2a726c2451c99384615d8e10907b14a441e50238c76408a85cc1cd217142ae1a890aaa0bf110c82f50558bce415282bc0f520ad45b616890589f13073c7c44fdb8a4e3f6a13dc2c304f5201606f8804900710ec40147fd858a1ff23fac0530fe944862199120a2d705d488b51698bca406a37ac2dd0de91fc607687f0a21b16f488650d789de435a76cc0411db139763138e5c9c1f0b547075001814a01248005167a2aa45840535165880610042429163873212c28b0c01f0042457e14980cd080145762d986d6a2b71a3428a5159832214828abc19106d140060108047200210128aac0c101860a4c0198400a2a71b0439381a8a2a3082c1535125832244928a7c2cf04651bfe37f8001001e3e628a6c0ff003a00c47f883c6a2970c848584fa59f4a086a8a4c0d90dad45061c8803b048e0c848a086e70ee23a441ea80b90439451e19088a0a28b0e441e8514388a60b6431486588daf3e9436b514182aa0192858c1f70476085a665c1fb216127c629489f0997f0eb482749f18a6e14d44f8414d82ba332c0a68cbea27f25fc2968922997305740ac815f197144d607a80f10ae50e8635884550d360e841ee85cd226944f631f863b180544ee357857d0bad44e61a38351129544de58c8bdd022e27a289ac6b1099e0cca899c5e50bda301a829cc0120a62fea898c59b225f1f9c33645178212145a896c0b9016e085c895c70d027944a62d7821b0e6e1cec2e2877b027a02dc1e9512783ee0b1c10b4f9781c63e5a892c4850a3d448e34d839b0b1200d23fbc69f0fee1b1a890c39308160f9288fc369070544762e08f749cb3))) (q (q (ReplayFast.packedGroup 6 0xf7c732842f01120aac04f803511c6225c7dc8d5122de454c50e8c77022e1e82471c8e3141a31946288c47140614f40ed85611b42199c6c94a0d941a285444a8183231528368d78a0ca00b076c0d64a0da00a28323d0c1db0f3a1e840d65005822e076c7f281ac9ccb1b441ef83a9200a225c7dc8d5122de454c50e8c77022e3992802c8e317c20ea48d18a15200a31ba8dbc79b094546d62bb85e51a81289e6408a271ccb1e742408e650945424e8b7909318a546ce30585a6a36317f48795005822e120480284a291c7238c4148b47235f384c3ce5093a2de3f246308c490d46188c29e9092a35b2fb43ce87a70faa188c60251ab8fca19aa8d4c57b1fed469e5a88b6516762d1c5af853d0f3a3b2c8d2c6a30c7e1b1a8d1c80d0f521e745f5519ba33631928cec26d233946868d0859ea33b101c01883a7074a0a140cb919ca3431aec34d519f8d4e175a8cec69b06ca1aac1c0519b8c7e317a513ca27022e31928ccc63b0c8630128bcc63b0c8632427e4c63b0c8631821a0c26d068245e23cec4811d191c8601a871d891e1a6a1a0c45307da11ac06180cb0da61c74155842f0d9e0a14727827507be1e741a08fc90e4219fc2d085751fed465e26f84d502861402390c3a922a635a46f4918b03060414390917f89c21372390c7211416277e24089df1f653f2617b86cf15010d060f882ab085e0bdc367828504ea0d0433f85a10d321a541428fc886833cd41d4882922fe0d946fd8105109a137c8508340a2ff2d1c5a88b670902138c74689df9cca127a3cec2ab085e0ea417b82e10d9e0a241428e4f04ea021c1ef8035032e0ef48c9867f150245fc1c089df0d620db43ce85db0bae0c948cac69909bd1e768a9858f0d3611fc6f491531772127c3ce8769071a076c7f3519384ea464658e915316311c763678289050a393c04383df0da6460c217809f006a1c742d286990d2a3f228c7c34717c93f2679a8fc8947f28fc1a78b549f930d9408284de8e3b0224142871d23153cd61c0884d891e051c7fd471d84ea060c4268f351ace37ac7e4871d1cc63ecc8c6c3471905462e1b283812312040c07f8ffaa313051c8c3c48f0215460e21082b4a2f309b48c18407073245e28c2c3471801371629e8dc4a30709b42038027056a021c1428099019d460629e81db1ae945fe14482852199365e5a389d116a2365c57e517d81c23baa540c343068e2a028bdc34f135545e61558683085d0d064ea89ab068227028bbc67d085d45d633e859ea143454c3588b43169a2be46cbc53d03b60dcc6cb509f869e28fa79ad153213e31344ff8f351885427e84f8fc91fcd427e38e8e631f663fd61a38c789e6b3edc3d08fda914b15e47fa87a6909b22944149153168627344268b4c914b2cec5a389d116a2213624081db0a7a4282136c3ef04da0284452905122f6060c0c7851b1e6a427c89b8949014209d404383df056a0b348ba8efb05323f2c2369135003e407c21784e1025a04341d4816b06fe0cb41e4884ca13f028484f82b4977f454c30f8bc10c722efa84fc3ef014241448bd851b114a45da79ac3f307de0284828917b0a36060c4529179226e028413a808707be0ad416691751df60a647e5846d226a007c100901f085e138408683a920da1a741e38f350b42178c8be84a5213d45f63ca879b1bfa200435c8b69161e18ec1b886c8a2f706ec15a913701e23bea8bcc8a520a2146c8bc482f905e2d9a8bcc0a1056a45de36a9175859a0a64354906c9e6b3cd444d5137804a032414c48af868e0cdc4574f2b9e560e32452c0a107de021c82888a494d70d0c5355119823e07ca452d0d911492f0e1a38bc2a1b3009474e82b484db09b409847dd8fba188a84fd16f1679422e3698c50978f0d1c5e346238af6190c31147f78c7617b43fb5013a2de2c7a44bd153112e187a6a7c5a50842353a1acc37106b139de89e8c089a770a64064803486b30c2c1ac4ba396ca2d643ed85ed17452eee31d8e769763454c8b78ca2961b0d1c60548e5866e2e5a44bc63b16b5220e40e86c890a72d743acc33f15f109b613a83df030609b436986d110a61d64441916f0306225a44cc34718d1225e13a83471f822f1a441c34704ea210a3acc3df04ea220c58e916f04ea1d62429c85307de1b4c36883f304ea021c1ef88970aae11b404c88e5085e0ea415a913511322c1e8a9916f12370d1c651489989c23024406879b1132316463388f98bda34ba44cc4e1094a13d4768489784ea225c8b783471235225e1a3891690a71b4c1f783f304ea021c1ef88530aae11b404c842f11ca0ea441482b5226a2ec440684e10d1a34ea429c89722de2262410cfc1175d0be604c82f88fbb1f743e9475996d22c341b8869f06ba1d8c41086c90c862d842be85a10bfe0d3c523435f8c7e416a136c18307de021c1ef826d0eb223e47c788e11292214c1af8b0717753f1e1a38c5497770d1c19b832d17212c1e3678bba86bf0f7c13a8b0716a21b047fb87630d1e0d7a750c6cf177923e61f783f304ea021c1ef88f911ca24044488ea10d9e0d1c4844ea1a2de2412472c2890326239401a83bd085d23e61f78275010e0f7c75088f90aae0be47dc82f919123f1c64a42f985f20ad27e3c2b501ea0bd42178a77075208242f78e429f73454c3f9901319153a8613a83df11c52ef61a38c9691f3) (ReplayFast.packedGroup 6 0x22bc42f42ab83260a242ab803501320eec446842e84db238c5b2416984da393c15580a10692220c0cd81bd037626a40b9816909b9277636d8ff70f2e15d48d349a9825a0ad400f82cd0531220e01780310532207e06684068faf1acc36a46cb869e28ea279c34314e10d26155826d0692225c1a386cb04ea0f7c3eb8d5109e62e8c63447d78d960d241448285004e09d41ef881f110613cc4ee8ba10fae3fac1a289a8974345bc642481f8d960a14727827507be226c24087d71fd62e9c3688d9d22a614f43ce87a50f521e8c3cb881f0f6a2c2480b84e109ca2e545d0899e974f454c65145158d221452365c6cb068e0d224eec08703ca407c4ee811f023215ac01a839919b1277604389dd0ae5220e36a84f38512028401386d109e633642238407074a0e9c8d04027804e220a365c34905120a141ef8beb174e319c3688c510a7a1f6c40388191cc63a347ed8689030643341b686ca974f02841ef91af174e1b444038e631f66060c0dd81e517570d144d34ba78902028472783df192e1b6c40387971cc63ecc0c181bd021a1aa425184a10752138466c84d5088e4672534c48d0069225e13682ab06920a241428275112e29a45d383470d9e0f7c5d5915318b92eae1ef87d71f6a1b3c1ef8bab175b1b4c6464bab890214f43ce87a50f461e5c3da8bb916112e9e144889704ea0d1c36783df160b454c63c4a6984da0aac367834914d2359c72786d316092c2e0c18fb2960b1b3c05083df160a1d745de4b0589021b3c1ef8c970a7a3a343d287a90f461e5c40f87b5202e2e7c5828b098abe12840ea810d203d2c1627084e51742269a534c6cf231a0d224eec44708da033a3ebc4810142021c1ef87d30fae1e5c3d48fb3030606f408684a3075233642238407004e2772515c6a506e61b22511cb3f14370cfc57949e1867e2bd24eec1bb01e6033a452cb5d114a2d524ebc2270bb526ce0f1812c86930a2413a83df0692404c44bc0a10da620841da84f31107032c2034821814233648bb84470b3e1f761d3840689e7021c1da83bd080e00d4061818d037a06ec08c81f28693028413a83df10520d242799153112e1b3c5ae875d0ec31b4c5a6475f86a225523aec4810f3a1e943d187970f6a3f32279c3df04ea0d242408bab050a028404386db100e1e5c7318fb30f3a060c5a881bd037604347e584a3088e0ea466c435d86a225621a4cb4722a62d0a155c26d05561eac4a48e4f04ea0f7c1ae8349104213cc4ee88830eba45bc50289e109020c2c3ee8a230afa1e842ff85e1145626cc35789d68ebb45bc2f18a1b178e06147de875d0ebe1d843fd87d50f523ecc28a8c6908fe34ac31184e118c21ab426a4a1b8f422e9c0c28fbd0ebe1d843ea87a91f66188c63049dda2a645bc62d8a1d16122f02279c7ab1c9e09d41ef84f322de0d1c64244f391361e848b78bb5189231f48d6830b0fba31c423f84f29137454c8b78c7690430aac1ae889b13d609d41ef882089e713cc4d8c6a909a920865d281851f7a1d843d48fb31041226e13682ab06ba09d41acc35917650d263d589491c9e09d41ef889b160a454c5858349175a27fc0c28fbd0ebe1f543118c570bb6180c3008a688693226c58283df04ea454c58587ab1292393c2408baf13ba0c2c3ee8a1b0bb6180c30089b10692287a3eec57b0d461f725d7c3df04ea454c58486cf17852c2e3678ff4960b09d41ef8b0516162ebc50181851f7a1d843d48fdb21152c2e58282750d9e37ac1ef8ec5161306147d98e671f792c16367918c8f57114c16c834086bb0aac136827507be0d745828b33138e2cec0c288071fee398c8ad435d84da0aac1ae889b04ea0f7c58e87ab1386201c7318fb3030a2c0a44dc89b019a101c57cc3a70732169244dc2990402353a441c7a70532033420383a70732167a3d5d16f16911e9e10085a086bb252413a83df1052220c8a98b09168627340c28fb30f4e1eac3ea87630c460d747618b5706da2be444cc6af065d220e5858b4713a2220c0c287ab0ec6226a441cb0b168e27440c28fb286830a64019840685570d04155827507be46fc4418899068e2e8e8b78c66910746fc1a0826d05562e8c1a388829743051426e4a8389c62fd2441c2851fb209d41ef888322de302a441ce4f07be32ac642888319520d0c19b8a83237a2e82441c6a30c86188c8e087d506da220a8e0c6230fae1ea45108fb2a37f0f7c13a83412027404c58e51bd8bfe44ea8ddc105032d46e634884a0a34f128c1d485a4a3470cfc57b519d891a101a5d1c2ab068209b4727827507be2e8c583d16f160d424e2f6866c960f2c1c4714ba3961a20a45b3869f17461384273833f09ba25640a28afc9b433fdc6d086da9fb3114c32d4e6589c213526d0c68d1fb123e647c8c749b2746bc64148a5914a1e72513d1531fcd28360c18d4a91c7454c5ad43eda16a101a155c34104da393c13a83df233a032c06183ed088e114c36882ab0f42238c84987a1141a45bc5fb4a0da2de46b2471ce4f0f421b441ef91a717c2393c3d086d107be238c21783a9141a28546378c95191e045c240863f09461e546fe8e6320b63ecc1b68a2183060d92506ca2717d614f43ce84810f4a1ea43cb881f0946469408b8a2091c7393c21085a50b4e1a6434a86bd09a91e862fe857d233d0aae36881f105120a147278275010e)) (q (ReplayFast.packedGroup 6 0x359e3608d518e4e1da40ed836906c6060c1b68fb7071a022417082b09a9f1c946a581111ffa253269dc347139532a61a38b1c98d30b841c64b7b8b2a382c69544d58d5e135463484de948b0cdc5bd4a27867e2bc2495ca270d9e24ac13a8c2917c20f7c52283472352318a522d1a9167124ae4958a45181532267fd909118d305142804a458d06289c495834717662d9c1a78a450c120bdc4eec2731f2e0ad2495ca270d0627744954c51868e27e24eec27517660f7c61489dd068e46a451249dd822e3fdc34689dc97fb060c098492b944e09d41ef86d323523fdc495857517f924ae406879b1fee1a345b18b4f09c640544954c298afa2ff62fd85a0978f124c0c9851e9783022415a4ba796b246a45ab4a2784ea1a0c5e183df178231a42458bc1050a09d43418bc317660f7c5139153174e138426a90910d520e041b281830da62f1c1d686c1101a1c9c3c4841517fa28a42718a1497fb045c0d3855b17792f1e61e84e318512e9e8a98c510d52135427b8ed1178e2f4a513c48b178209d43418bc317660f7c51384e109aa1aa435686d3174e32842718c88974f46a41a38c9c944f289c35484d509ee42946d08bfc944f2e9c7fb880d0d1a1e6c2508117144d31a6634915319470d1c3678c6698d331648d48c571fee187c2ba86371ad21806300919e98a3454c6f58117068e30f45e3c3ad07912f165e285e31a5d2f1630f8ff722a618dc2ba857b16ae1ab42eb4bc3873e113c2004bc187be464a5dfcb5d22a62d9a521ca43148a190c82d4bb38322147c1b48493074a0a2420086d30186391404d81bd223206ea5d8c34717052e961a18a7893b30cdc4ec4ba3866e2e2a524ca4917430cec5804b07832e0da2289c1830a2527ae1a38c7293d305a41b481690d06393c0cb8031080e0d8c0668f3491cb0d0c4da47ab93aa46045a5468382d20da428d87ab00ae016c06483631ff60e0220fc41f0d060ac244dc579110739042cb485f9122155a3d5c169010e0fbc2abce9d055d13162bc90a686b33a7481a80ce84db1b4c13643418182030c1a0426d8aae076413688831782009c727827507be120c2788ba303de0804141837f20da427426283590f56454c472484383b6075c4ca47aba2a62eca1acc55703b2220c13684f11782049c87b842104ea0f7c1ac919086ef1ab42f04359856a0bdc540426d8aae07644a48bc1004e09d404383df11361eac13686971bf20a0c368837f065e2c1c605834706ed09b63d5889b0aae0764727827507be1b44583826d068e0d644218bc5030a28a23d5c89b0aae07643d589491c9e09d41ef89e90d2e1a642f0885e93d3226c2ab81d911062f0404383df095a0e6469d86d504ea41b4353885e91370f7c13a86cf23222c348a9918490bf27a444d885e93d32e944f58beb030a217a44dcbbf22a6226c0c289e883b3155c5e08027051207640508a0b09f233642238407074e16942ab81d9004e2f0414480a1141613e40438df91f0213bc47186d49417021c6fc84ad095e0e644d4c11d0069238e0508289010e009c5e08df9050a393c5d084f919b2111c23780ce89f3021c1cc84ab006a06340de41d98aae076427c88e292573fdc36d85750d0e1fec2cf85e30d71238e1448087004e2f046fc83b9095a0a1447148f98bda2c7a0ecc4f90512021c2ab8027178237e472782751742138427884ef09da24ac1b2836d07be07648a98a0b1762226c7dc916f0a7a267c73590191ce107660ec88f913512f0601083bb013e2ee62038447085d23e647c836506da2ee24d4cc95135232225dcc53d1d6d07665148c83192e269c29e81d91ae92e8e0438035024e458a5d0c087095a13741dd8399229a00d2495c557050a0a2427c8a1d11c6009c04384ad073224ac01a48e3804e393c278892b11c5287601083bb013e101c235842e91c7049c471492b9c9e462a471c08709620e648c58034915f0e041b244fb83b624aa27cc2890aae009c0438ba11bf2155c5d08289004e021c5d18557004e0a245d08baf11c6287413a83df09f622bc27c8b06915f287445786d4975f021c25684af07323c4a471cbb9032e15bc08084ae89f722bc50e85571c9e09d41ef86d504da2ebc27d88e291f323e464049a9935234ba5d7c4ad083a15ca136c26d22e22d644d48d2f09c20cfc8488afc943b155c5d083610512009c13a86d3175e28745dcc1f1176b065c0618031080d287636986cf143a2ed40808196976b0f7c8a98ba10306009c7278087095e12c42708399006a04145d98de91fce0d1c63c8fdb0a7a076c8344bb3939a428426f4baf8512021c5d1c3b90962040401a83a70b49287636986cf1742287425684b1020213c40934a1d9742060c013808707be0e6401a8101020a12bc2708ba314392e9e1a38ca097472ef44f581db068e320c7ed853d20d128767fc8d969417282c50e902314212e8600e8196935317b460548af8aae065c08084ef095d155e13a808707be12141f983ef0a3e060c2ab9137115e02840c7888d1a760804141906d21b20ad406780f101ea407c66c84ab226a1b543538fef10bf217c8c8488d87763f4a42fc88d10bd22be242851f0aae0fbc4709137115e040477d9183096123961a388e491c70d1c5d548af890a147c2ab8194911b3f045df485f9f822e922abc3ef07e6021c1b082ab21ae016402b832d0693) (ReplayFast.packedGroup 6 0x6ec4d981bc80f3022c142807904ee0d1c36981170d9e14dc5428c96912b46e418c43098d62051426c4277850a022c03c853707be274444a8a8922a609d429b86c10e4e1b6c3aa81170d9e09dc105831906122dda44ac53707de021c1ef8a8922a609d429b86c10e4e1b6c3df81170d9e0da413b83630306082c1bc8895209e02241d4842f08de234c0674a89822e14dc36986cf191a2a16360872717fa352a4e8c28501160d1c03cc0791639214e3678b6680f301e442949bf86da0d8a4aac64316c5214e36986cf10a521be17d82f3019d214e29b83df10a6454c26286c1101a09d43b487270f6e0da40c1886f16022a645aa8373022921be437895506e62bda4aac4e303b61b1486e486f8e5e14dc08a91a290db396419746838c862d3a03cc6cf0da614dc1f783df0d06454c26286c104ea1da4393836906c6060c1b6807916aa045454c407984ea0d8c1bc836d058a1b4c29b840900f22c5c08ac1db1f6e0a7c1c6407986da14dc437886d151e41343228eb71f6e352c0688541022a01e2341c53716ba1fcc3ea8351069e18044aa8a4116ae105e0a28413844e1ac4199408b8826455c04584170d06022c20984170a722c8c1a38af0882f455c29a8537138a455c29b8535068e2742045c41322ae022c20b8683938e0d1c3678a06882f022c20b8ca31675105e0458413050a0f7c20b8c29136e1b043f987270faa180460a808d0da60da43418c4e936f222c563441781160a144df8a8507be2a2440687890d821d24548820b098a226c31b85e315e2023420b82a908ba26da578c6cf18352a463678c5c95131b3c5664a858d9e2cfa4dfc347162526de17086848117104c8ab8285011626dc4df86cf1bd526fe142841322ae022c4db83df137e30a43678347147f222c51249bf850a104c8ab808b136e0d1c4df83df13a228343678a1e93a31b3c4fc49bf8d9e26fa4dbc3df136e274451f8c291116273a51fc9d107be27144e68a0d875a203436d91530f121efc20c82a1197d022e0458b1d068e280e3678c0a9377180457448df9872222e3f9875b8faa1802045c08b08260a143ad484788fe060c28f475b868e1d6c3608727022e1b4c3678369030622540468d4b18591d6e3608727022e09de36986cf06d22834570408b88260a1404582770d821b3c39386d316622a641b48b55011a1a0a13bcbc304ee1b0440687270f120f7c1b481830a361b4c3ad808d083206ac1d4849b1a5e20a62f185a68eb72c9c19f8d4f15e109de5e186c10e4e09da397c33f150918062bd86430c3509de1b481830a361b4c5478d4b067e04445428ffd1281022e045828507be20343c486cf16ba2cc454c83ad011a1062045c413050a0f7c5e1860106a61d6c13b83ad0af2203436d84c50f121efc1628419197e1654046808b03f240f42f8872e84ef1d6c1ef8bc30c0201f45448277098a19143608727111619843698369164e060c27181db1aea410c2a08fb701aa3baa3adcb291522023436087270da60da45a6868383063eda300c683147d104e14283df04ea237c3ad86011052211c5899051140626ec4f789ff04163ed43e987d90f7e1d248278413054d211e29c8bc89053180436785350a5e20a43698c2c90530a14300916722c2237c29a852f0a6e0d1c4e28ba7164d180614288df0eb618044148b1319460d1c72c827517860f7c36788469053180414288df0eb609d44148bb31cb209d45e183df175920a61ef828504ea237c3ad860110512ece5648c17176631625d6d15318262b1404691a90c3e1b0462b86370e92176c1538603040a294a572c7bf197d28a61058cbe8c030a1446f875b22ce396413a8bc307be1b3c3008ae5108e28a461e8ca1032206f41d6851f021a203423f91b6908f454c7fb861f143e15d42bd86370322211c64e4ba7832206f40dd81e502592b96300828511be1d6c72c8275068e2f0c1ef8ae516b341444e84ae58c3e3fdc8a986370aea27345d38191108f178434b851e8c030a145ac86cf11be45840ce812f0eb609d45e183df0c02211c5758c3d17663282423c84704ea0f7c36791531759211e0ed855107be09d48a98117033a459c8aa81f10d9e3414572808d186518065df884722a6187c7fb8ba70c6e15d43004bb38416023470482a696b30a1446f875b068e0f7c5e182750d06211c51fd1530ec1237e017803122bd1a0e1a38683108f2a545ac8b2d075a0234406878908311d6e8b08af90802391410082f88d070d1c2718bc485f30f0c2d242858d061b3c142836903221b4c17c88470a661d6a423cfc716690be629785370d9e28fa142cbb307de1a0c043828520a20be462888df0a66211c0674d3b80ae137a46fcc5117660be4369828507de021c46f80ce98a31a0c297853718a2414436786d31431314634185370a5e41443698d3a93e727cc62889ef0a6227f2628c5330a7230424f9c5350a5e14dc4f94bb397661a0c3678c511b3a281c29c8c1a9b3b36741a389c69b3b14e41a38b2298a31b3c29a853718a22712341c6cf0d050bc6178838094370d1c50d475b8eb6271a5c8c337172128fe3698d3b143124ae84888e48d071b4c341892b1ad228fc6cbc347174923961c083628d0724ac3418bb31b2e2392178c0c1019a0bc420082b100420292472cd691b3a23944ea4d9d9ad20d1c8bd4d979256359a6b4c2f7055d)))) (q (q (q (ReplayFast.packedGroup 6 0xaac1ac836306f2276a448c6d31122217e15585568c3f023c03c912504da0d1c1f780870c3e20ec2ab461f87de1b4c0438d6710bd023e03c86d3090a147c0c19125011e2e9c30f89d993b227e42988a1893b314e42998c2c8c3f121430f8b9113b2188e40687250db61efc6a5810d021e12bc25883a90c460c5c827462389e2268230fc8070f9e1b0424283df0c4609d430f8bad1aa228963008a24975b1804649461f890a187a311c8070f9e454c3118ff7193a15d481c4ba7868e023a178c6af2245023e03c86d3224a0f7c5d2808f177e2d544ea82751acd023e03c9125011e1b4c5d2875907be454c13a82f106c5023e03c91250da6023c5d2cba5164e14e44e54ba58a6214cc4e2408f80f21b4c892848507be023c5a684c522a61a0c13a861fa076100406190010565023e03c84850a3e060c89283df011e4494360915304ea35444e1408f939a203436081db0e4a35446a58275021a187c25784e1011501e6367808f00f2319c047807917170d1c59d4b7d8c861804740905a80f31b3c03c4b598d561a6a4d9c9b305252c265608527158527f658485270a5a27f2584cc410a6627ea289c4471c32101c1d3917489ab14f453940798da6023c28980791c9e0f7c1a38c4b18aa14f42938a73101a201c63187a91bfa3a3480b847f09aa2e0a57dc33716f92bd606688e495e30bdc15a45138da6144a540c6010bce354a289c079011e2ccc59a853d0a260f7c6148a731671144e0478b3500f22ccc29e8b3f0d3e149c1ef8b371d72454c406836d04ea1ea4289836a94e718047408786944f0cdc5c4492b8a6e24aa504ca27166127a6294853516491d8681d88e48c07175c2f086030459023e36786d3011e01e43b049b38b0616923b0c3df13d228244d98761177928268c68b46905f2a0441749e98a5214bc63749b3a35e2d424c2c3ad1a85023e367808e925714a42978a08811f1b4c047489786a225423aecf6106cd023e03c808f18520f7c44b892b0a521d72495c3df15f60f7c1a38896913309d41b44897914a1e8c8d7888b91162d3a3f6c3870abd1e8e4458b448f3b201c4d98c928f0f190c35186c68be312046a1416981420aca08ac2271131023e04780791c9e0f7c08a81690be11d8629491ae82d314a41a3816915e10c5636d87bf062a12643f645f19c9e0f7c2f8875d8a5e27aa2f8c34715ae2bc410584c511361e1c31b86430bc631fc19b85db044e2e2a08ac8a5022a46bc5a681698af23fdc40382751cc61d8208ac8a516862d045a584e31a5e13142f185e70be20cfc31b8b45147a275c57a408f822a01e43ae808f068e05a450c8c730a52225c6d582f7174905a603c83df0a5e27a40b48dab05ee46bc3c3c34314e5023e14d835307be2c2c1a38787191a023c616478785361e1c8d7808f18491e1e63c907718651d7603c83df0f0e22944f4875d16962d54240879d0a7a1e943d187970f6a45cc58448a58a5214bc5a0475d80f20f7c4f48169014236ac17b88a50eba427a452c34f14791e1e72783df08061014066844708a60e94585898516ba2cc45a58481114a1e1c13a84e112552c2e29485350a5e30724c2cb17130a138c4038d2f1cc6178c2f8879d0d0a0bdc51e4787875a127c3cc87870faa10647da808904ea0aca08ac11500f22c74367853707be0d1c6c986d3192d2a260c18366822b14dc03c83df151204543678c290da62bee4038e630f9e1804649879d18fd0456544811500f21b4c1ef81170a6e1b3c5789153100e203413a8e630e4a0da40c18fb3034e076c6394af1991a46bc63c4a8d8416226a544c34702291d9e354869a8ec32c2c1b441158a6e067403c83df0ec22a244f491530a6e203439288071cc61f6c3b386d3151a09d429b836906c6060c1b68fb3022a2d02546ca8d0f3a2a3a544c19d07be10140188a8904ea2c1a544c53722a51d8629b807907be201c73187cf0ec230a43698601168a1e745a74985900e398c3b0cb430f3a1d82323cb290c0230a4595441584ea3ed2106c7cb0ef1023e1d68535098a1fcc8a986470f821e1c65f8419082a083481e80d5011d260e00f8ece8ac7169c2d083bd1fb912861a28984850b0d144c140798d9e01e48c78b12811718dc40687b70d821da42b18d2f1aea11742f186c518d21a1203cc6cf15120a14045807913a212841a389ec951301e425082850116270c4e8cbc707de06448ab851f0d320d942d282d7077a27441494a85804a4102250c6d30941214e35783328943214c54280790a6e128436783df192e211e3f987d50c0230a464944a1822e0cdc36784a109c22a245bb44a183b614dc360880d0e4e1e6c0d388470941214e542807910a614dc1ef87f30faa18043678c2916c52a161a38b1d0a6e01e41ef87f30faa18045424a9198522d3a542c6b3067e2a146148afa950b2a14544c48b21221ac4844900c950b1404245909711271ac484441e381120aa203cc1e300f2022c5e383ef050a224c0c8915706ca0b5c149801f13a3009413b904093671f3c30048938d9e27b20f1c34700f22d6403c808b07de0a141ef88930da62f1c4d9852f139622444e8819122ae0d9416b8293209a007c04b812d03c606ea4d9c5791fee09d44d949d1939622440c8915703720d940de80e5208126ce8ab89c291272f1c4e688930322455c1b282d70526413400f8277812e) (ReplayFast.packedGroup 6 0x28e02380790116023424180a28f1321b41b14515937e207a051c3df0a2a069c05185790a261f6c36d88071032398c5d18b910f12023c1058aa10f4714f480b45139746149c5c840a398f232340518b970a7a1a9449741a78a26069a28ac3df10b220840d3872309aa15e43e986db0fe6201c8a987d51cc609d44dd836306d2082c1b68183011e14543d147d387be1f641d4881f06da0d8c13a8fb50fa61efc827820b15ae149c570481f8f46149c5be8c928fb30f7c258842f011206cc1b4836504ea0db47da87d90e921e8c293915115c11e8e5be8c7e89ab31e464684d519391c8e35785890d35069e1dc8723096210bc0d98368814731e42938c8c808f01e4045808d0eb2069c3d1875907be454c13a848907be1d648a982750fb61ed440f804707322bd420340478eb212b42588ba31722217c2178047014603045da88ae90bf138422e8e74903f0f7c3ac915304ea131431b87f30faa1b6c3df85791c9e217c1d48595209e178c10582091376275c51a41a7811a022c3ac8079034e1e8e0ec848911211d663118c730a5a2862311c5270a66283a0d3c0790116023472783df034e31e46468a1f0a4e14f40ed87db100e35d440c8e6309c2405c7468b970c0711fc8484419964e14ac5a042aba0761ab4301408b80f202340458405074a0e6415584ac81170234045802f08320a240b48b06883302340458033080e114c23580cd003e01e41a386d3004e393c04383df0eb2207c47286230752270420c8b1a8c470f7c019840708a60334727842f133611fc34b86990c46222c3d189b59c263a324cdc3df096206cc1b4827522a5239640f83df0d3e266c5a18b4d0a7a201c75c8e6306da28847ed481f8066101c229846b019a007c0138e4f010e0f7c4cd881f11ca0ea44e089b5083310642bc82751cb23ed480585da938315e430085e720112396019840708a60334727842f13821a5c34c89cd136a188e2f086231cb223924e6c3df15022df4270836d096606cc1b246238d321a5c31149c18066101c06683df095a12c427081b315020d9483583810d5e26d65a785271689266e019840708d60ee4391842f06d224260d98d908eb30234045802f00f20d1c3698e4f07be069c3ce87590af20fca045c079011a009c0458a1d1212028439284f9085e238e471841e921301e4043808d004e022c50e8df9068e1b4c3ce81d9112306a442fc4b1160e04041b4408b80f2023401380870116242442f8df9112124be1b98eb89213111c70c8407074a12c409091389123009c4468891084213e2448c42f096206cc41d4859804e021c410883b031a21646fc885f813a0eec2174859810e223401a8399085e06cc258483b86d20d9416b82929043111c20383a72139207e5a185271699022e1ef8079068e0234369879d1c9e069c3ac915304ea131401384890116138425683bb175e0da2045c79d1386022c58b47598f3a201c7318b43139a2d3429e8e8d0eb2076c23f86b11cca35d23cec79d139614b45a0479d8a4e14cc4e447898d223a32244c489160d1d6e09090f88e4b0ee4410472395f2207c4d944198b1210641b186970702188e11585e089f313e45054419805e448c1b186af07010fce58382751fed0d661b6836684db1a3470a41ab880a00cc20180cd052600c458341a988420aca045c1db0115069e1dc851315f210bc20380cd018626cc051801d160d023e3aa87bf063209b42cc408d80f2121428f8183178e449404781ab06b21b4c0d383df011a30a451f8c2907be1e747f281a8811b0f7c61488df101a201c39287cf175a26ec512808d1f6d0d660d5808f00f2121428f8183224a0f7c1dc84b10aae04341f989d516c61b4c1ac8b551a961d6c39143f380f206ac04783f30772155c89283df147e0ee424284b10da6043428f818307be10647f28d4a8833155c3ce43f3890a0ee425883f3178e449404384190a6621641a18345125e188c4da46478c12169a20cc3b9090a12c436983f3178e021c4848343068a29e4311899a835701e40d583470831188e30481231fc5187e2c185a08357023c0d5834700f20ee424284b1021a449428f81830da620343928b171a96270a2abc57d0bf6167a0d5c08f03560d1c03c8485224a2f0c1ef8c29139e2df41b989c1055642420d5c34700f212145e3851f0da6023c0c181aa855713c489c41ab8b220f7c40688070e4a1e243e782ab03563edc3238c29011a180454942ab87be06a43008a9083533edc6a58089021a12c48b283bf0732391415a85831a99023e03c91250556023c4f641a78da62762047c2ab011e1b4c2998bf8811f01e489282ab13da01e424291250a3e1b4c04782ab034e2fe4242851f0306188a0d3c18307be2a64369835913aa2d745aa86db101a2efc0ed87bf0e4a069c0d4810d054212c41d4904e85570aac1a38079083344944e1853308310aae1a38079224a270c03c82ab08331b4c58b42ab901a1c94242851f03060f7c0ed8d4b021a12bc2708b19011613120d5ca8f164e023420c81ab04db0ea408684b0811f01e4242851f224a021c04783f307de0aac13685570a66216442f455787de0fcc36980871212217a1accb550a662752136c2ab011e0fbc03c86d3224a09b404383591ace21642ab4359810e24242ab42ab811e01e4242851f224a187c1a383ef07e6021c44885331076)) (q (ReplayFast.packedGroup 6 0x69c24291250322180a392c5dd0bae089432d41a7903e1b540d484831cd2258c0d387610e4a167c2f186090906427425684e1139a2922392c4830962049408e85830b021c9472289d98a9e43ba4e6c9a91a5d1d864e68b54834f069c3b049d7965e2d244728b6493ab032414949cd86a2254a4dfc53d0c860f846f949a98a62149c5924367810602141b34963817a07cc83a4961806a24be0c6883a9213160c1014821868e0cdc1a289628fdb06e40de80e503e51f4e1a18a4c8ecf2ee42164759970a1d645bc88071cc638120d4c1a9090a0644291912508a2141c301c4ad097a1eac41d45078772106e1cc84008353180c0d485070ece1f4c4108b0d08361fb45eb8bef11cb0f841ac47ed8fda26fa20dc347083520860d487670fa620845fc47d3877e0edc24186a909de12bc08e87ab1c8a153a3d5c5830d351d9e30181a90a0e207c3b387ab0fa623944df8961190923963f68908908f0f8481147d38f56180c1a388e50fa51eae3b381a90c06141c5f387ab1042211a3b3c81f0c062ef41a389091905141e70f8e56835324bc1dc8507068e06a420d89a90ece2fba4c9ce691325270622f8bec91bf237c81149a98a7a149c3f9880706b21f546fe8e6307c226a41dc8bd488371b3c0d588071bfa2fbc29e83590f0e0f846148c3883530d1c49783b90a0e06a45018beb075214f44038e631382273420d8561011207540dd81830a221a244e7c3871d71273622f8c0893830ee45e949bf979626fc29888071bfa1fcc371869f069626c431d845f0cde1b241c49042936339a44c847ed8a7a149c34f8359101a3ae41f087b713621fb24dfc4e91cd225a24ddc57b0c8640a482d49b189d239a44b2492f925e0d1c4d8496192c218ec40f89ba936b26d43f949bb83562b5c61287f308be26d637183f29363180c3e9881f0da9258640f8c828fa7155c367876118fe06ac641857b0c8641bc3f9836d0faa1f4a497c3470a0e180c484c8e50a7a149c3f98807101a1f546fe8e630f6e242449783590f0e0f844b089a98c761b1c3668687134b1a241b6861d1c02266e13a8a8892c330fc8d88c36925f149c40687b7100e37f429e892f234a258422f85610aba13840b284ad09661a5c09089a7134625de2fe86be92c330f48d88c34925f207c65549099cae11742ae84e1095a1a647f748e58a7a149c2ab86cf0ec2201c6fe88e506b21e1c1f08c3891cb39a45d548e39cd225da46fc3e11549224635782270afa17fc2ec45078a0e2f9a445c33717091c9634c85830b0226a425845078a0e0ee45fa88210f561c9444587f3100e1f546fe8e6310da1d9c616488b877206ac3b3c3bf076e120c02384ef1fe204743b388598b0615f46ca472587721c92283cbf510421eac3018507108f211c42c87f3100e1f546fe8e6310da207c616486d8c760f84706868f0c3609d41b6868d06ce060c702485f94562de242cc81f0355141e72b842d01d2142422e88470c76242428387f30dc620a43354509889a11ea283c5091be6141c6c445098a0a14246c54847903e32623aac3e10a5645bc3f9880704ea1f546fe875506c51c9661583e10a561c92410c7ab0fad207e24184ef09591eae36787ab13d51f4e812861c8f57180c3d58ea10d9e1f4c1f0834718591f661a38b908fa71b3c1a381ab108d1eae1dc87619cae1d7633e85a68c07180c228854e86b3149c1ac46218bc619b21acc8071cc61fcc3ea853d1fb63a340c1868d0d12188475c827506b1180e01386028eb32e142958b788eab0db434747258fe61f543008c910afa427419b8b8e8c07449472786028e3f0cdc1a289608d230d144cb468f8c76186c34386c88c07011c36a44898bc6122228ac6db0fe61d543a38319054e0224691451389ee143e302846489f309dc82644d58bc61afa244c4e108c9107e30586be88070d144d243f385d219ba1d3cc4703b2317a1aec52f0a4e311a155c20b1c8509b645f87bd0fca37920ecc53d2349011e2418046835b04841ae41a98a62149c61140278d9e009c5868b1c804f1b3c013408d8a62149c60f408b89fa12b2023c4ef1361009e369808d004e10141d383a50066100c22980cd0116393c1ef804716962d5429e8a7305562d8a023c08d0116009c0d5840507320e9c1d280330806114c0668e4f00f20f7c02381a9096216940d682750556454c7fb857b193906b606682b303661d720d5c1ab0a56149c61641ab98e614c461241a9811a009c202803101160f7c3ac8b0704ea06a48a98b05186632341f9853d04d906a6046802715f21012051c755011f1a3c18c4047811a009c0458079008e10141d28399096204840198af90806033414983a708a6030c72783df014606a401080a703e606ec0c18761100e398c3f987d50db615e446f89bb0416023c34883451c0a264a0d4c03305561352051c3a500660a4c1ef851320761452023c08d0356009e045808d004e2d2c5aa852700f2011c0ec8169083e2d2c29e852713aa12240d481db095a12c421784e1021a02242af871f0359011e045802716aa02345a5853d0a4e01e41ef8a7316c6011c051847f1369028e5aa8b4b0a7a149c3ed8819202e2c043918858808f2d2c29e85271c9e0f7c3d587db100e138440c8e63202e143c3018b00804f011c05180a100f2023450e80270e4a336427c828905651c9603c872511c5) (ReplayFast.packedGroup 6 0x6a42458b5883b306c40d380790c0e182c2fe8a6b0a5e1aec33e875903061d841b2836d0fb620640ec86a51cee1b220eccb89173a07645cc476186d220ec72c802f0666051406547598a5e20343d4852f040b1e6c5f541b1840a06c403c8bf50d9e1d6425a45a3835220ec49f85a28eb301e42f1860b0bfa45e43ac87db101a201c3f288190f521f3c3b090510a761e1c6488a7515b60b8e171866c8ec345e43b0866d05d22ae44368ace8ec331c46158c9107c218023acc1a700f217f48bc8bdb0bc62094828853b0a6a2ae46158c2705d239e43c346c38d9e01e2102c1b1096a01e40d882050d861b3c3ed87e5103206a42fe917906ca0db482d8adb10ea3242361c6cf15ba325417484b50bc617f43ed8c8f0c431f9431f866c840b01e40d881a717ea081431089d10a761b3c1b48365096a09d41b685fd22f21b3440c87d10c3a15ec5f946218a52290c25a420597ea01e436781b1034e2b0c62982e90c7608144e8853b0c2f18ec25a86870c41081603c86cf034e12d430585fd040a0bfc32a8db2836306440c18079034e06c441287db101a201c40c87a90f9e2fd43b0861717ce120470289b3184e224c2fe8ff28c2f222c40687a90fb620642408fb31c0a14443ac885f0d86185a3b0cc4118220f84436860118a630a462741b1832201e433e86cf149228d44808761036218ec0c887db10321f9433e8083145622a454d879510eb0ba452641b1832219f436789010ec2201c3e7880d0f521b6c3cb87db0fca060c041863b147e12047d983df03621af435588750f2a167c2f8c3a91aae17c235ec63b13660ba4526857d11fa1e520d8c5e30c161af4336866b08ba109421583a9036606c476c84a30302044c49c82e312851d860c8880d0f521f6c40c818318e212047d98761171e1a9451586178c2e44123b0c6a9010624143ca8191100e1f3c5ac89b3091a32444b085fd04561e9c2ec836305be1d82480c6cf032219f40418add120232543ca82e90fb61f943548a4d0c6e18fc6478343066e17f42ec8a77044e2e32526c8410cd9292651a8529147d290e305834314d928fe0c88be68d0f1f943f187d11bfa1b1c3668687205128d60d38bda8d1f1f943f187d11bfa3fac813868e944b14c42978b2294471f6c40c86c680f301e40d381ab03220a32510c45108010a361468368941726cc1a78351168a28f420b8950907b044c41e4a098d6227a61b48e591cdd275661089b3a0de190c2bd9028904b2c2c41241ab834e06ac22d807912b22c5c4f4880d0f522c543cd85f103060ea40d485a492b3069c58941ab80f20d1c0d54953890238020d5c1a712a606ac5fc895913aa0a3641d801f00660a341e189b281cb06e40de80e5014d275640687a912ad256640687a906d2255e0c1879b17dd254e6258c5518ce239460d493f803e00cc1e14825904a14c42938c0e904b30442958c4090031a246a147d3979214c45ed479b890242123cac5830b0225822fdc5fb12e91d8635685dd0bb2393c1ed8f5c8cfb008404e83bd0ecd17ee2728bf8874f0e9c6324377831a064404185830b0239144ec8960829b0f6c1bb407980f2053425ac5a10353160c41d414d8daa06a403c83650b3a12d40a644bd8a5e14a4639420596120814532852714cd12d624584b50d35053603c814d096b1ac424fd01106d105361b686d50c1217ec0d4859d0bc601e41de83a9034e1a6c23f848f06d2032c72c8e6f029a116c51188a5093e1e543cd8dfd1002290c6958ba0819704b43f640798daa06a41da8191031a01e425a80830a9e032c2b144b58daa06a41da83bd00f212d46148a210d2a168225ac0791fe5116e58b91731625057e89c8b21068a25d20a6c347066e1f4a03cc6d50352069c2ce867d0bf6182403c9111085606cc0d88ed902be1a6c25e86b109a206044288cb90299057e26484b51c2e057c65c876082bf064451f814d14120db44a983470a0d01e636a86090cfa069c03c842b1db206c40d9845b09c206043b0815f02ce059465e4761944a1d84283c343127d116e36a8609035219f40d3807908563b640d881b3012e17ec339859d01060ef41da845b0a0e2884358836313aa0a340128a0b0982134c0c0814d10a1116e76c81b1036606440418a35208a06044b0845b0996053451f8e5906c60db4412895392a2255c4ac89530a4e41ba412cd97104a0c5c6c68dbb0ab236e251fc14d03021a5c19988519042214222dd045031a137422d8148946b140425c817688b7025c041845b141608a45014a25929e43c44a947618ec2138c4b34a21831a020c3d58d951a762582283c0830d361ac41c080c9019a0b6c5018960835306a42d391770cfa020404e842515f2141c1b441a9834e06440d4854f2222112c2124a1d868629824e8c9d122b1283e0408087017a031c8434a0b812e401c211845b019d277e29489de941339641b14a03804a080c14680ce93f3149c62549d593aa25823b0c96b06a22fe23aec083005620ea283c9b301920a344b041a980f21d7421241a7834e141c1db83bf0352120c86b86a90f5622244b04507834e1d8424291250322148c228850693d7117c58847618352069c1dc89eb1cd21d844ed8a0893d7069c1df83b7090639a4358909d12c61eac4b080cb13b1276e58e88e5162927362bd86390c39180e4ae833d1601078e0f1842e834f))) (q (q (ReplayFast.packedGroup 6 0xba4596845f0aba19c427085e308ca2d7a152c7a501220a9429889a9104a0d1447142a597d619841d341ab88be410a048c7a500f21b3c04882a518ee14f42938b5b101a1f6c3d48819202e2e541a2899f1cd225840d58c5a854b024403c86a90f4a0b9c27b8e690d860f8c1528ae3158a18ec0ec42a58a7a13dc354835918b21f6c40388191cc6405c3cd82a517250f8e5688c7506b318ec17487db0fca135433642e7812201e43d28901094201e43d2809112c62ab403c89010a4e18ec29e87b30d520764142848309de207c7f8811d024a448c34384d511510a161428b3683b314f43ed895910320c1a048c6cf08121e940ec835d0a4e1254734809116ca319440383371cc62e74153c2a50f35024673484f70a7a149c35484f301221f6c40388191cc6405c3cd8a9f054b060c4b040918af214f4293819d101a1f6c36087f306b225643d488190e921f0403f83e30c321e6c80b818312c22bfc456820b0a2a413c15282a7061e0c341d782e70dee0242279cb3d120a2b2a24ac6cf03b230243d286cf03b20d744b1853d0f6613cc24a8527101a1ea44a944f38d9e2ac429e85270d521b3c3ed87f310321f043c384f3090613bc40f8ff1023a04941d4904f2246082c5b044f3967a0d144c3435d8d522b546408b49068a26444d884f70eb224120ecc35d0a4e14f43d981d9113221f43ed88071032398c80b91a5153a13cc564879b03062584065489986ba12d629387db100e206473187cf096907661ae853d0a4e1e943ed86c1100e20643a48e630f9e405c8d284b5094239a40ec879b0306258457e820b113237d24b0c6a913d107663548c5f16760764737822714d5128629e85270fb620648d288071cc61ecc4b184f30942254e3cd8183019513ce354848309de207c7f8811d024a448c60144a189422cea25ac53d0af218ec36689a50d8d0d763d28aa90d521e9417484b509ee39a41ae852f0fe625843e08b4704160cdc8b48b8918f639bc11384f286bb2ccc623863b0d7e178c336835d0fc912d63d2896312a614bc25a89618c761314213820b1629254e25a86a912c2120c277881f1fe2047486b81250752448c35f85e312a622a24b0c97f068a2cca4acc53d0a4e1f6c40388191cc61f3c366879b0c3a0db44cd49538fce4262213c3df05d21b043a482a9011237d43f987c1209e18641d484271369250e35484830f45241626a8a8c920326341a28b4291fb02241d483df084d229666e855e8a2b082c28a48938a5e2c2242fc63b05d2378a3e1c5790c391e960c886a909161e8e835883a8f33390484c47958e921f0a3b0c11f013a06f23acc52f0a4e3122361c52f0a4e310a1aec7bd04161f6c425835c8d7b14bc2938bd88d7714bc2938b328d070d144cf442788ba109a065c0cb1075185e02d8f0c85c70b8c4a94511866e2dba25acb47068a263a20acae50db506a61f083ad2206277c3cc81830faa10541b441a789b2136c22a854e80f301e40d4895880f3069c0c881a9096a01e45a88a8f0d9e2d4c828853b05d2185a25ac1a7032206a403c86cf096a178c2fe85108c0f123434d41ab83061e6a0d3c1a7035517c634f89cf1ae90e9e5e58aa917da27042d141a7874e181c2fe85e30352069c2f88b51166a2a3c5a98683114a19f61748d708be32c4c288c52f150e2c7c83d88a8874f06a40d383a70cfa1b3c507851116a22cd45478b53114a201c3ed87cf0fca1af2288c1a9034e2c4c0d485111629168e31d89b48a2314bc25a853d0306384c4a943f39cc614421d3c3a703522c421d3c1a9034e102441289db16a22d044038dfd1cc61f3c43686cf16a50b8e3d2879722050a3662482e9158106c602481bc835306a40d88191096906c60d490e3036108163e585f483631b0c10281a903620a3417143778c7628aa171c1a70b46060c41288070f9e1f6c3f282e313aa27044d98c7d15a618ec1f942e3901a1ea43ed881906b214f43cd83e10f0e3052146c6c3040a06a40d8828d034e12d40c1837705c6201c3e7833713662e1a1bbc5270fb6203440c87a90a4e14f43cd87871f9228ac5bf428d840a06a40d88079096a060c33e81a7051a0b8c40387cf074e0ddc355859f16b20ea423f8d571a850e9e4d98c4485c7069c2978bd8851b1d74293853d101a1ecc3d487950a2211fc5ac4205835206c403c81a7040a1a9c146835d0fb620640ec8a270be2169a146c0790afa3fcc5ac42058d9e12d40c181a706ba1f6c40688190f5208141d341d9988e1e8c5c041a983520a340d381a9104a076403c85fd0c16181c2f181b110be20343d482e3112626dc55a83e1158106a603c86bb0322127c0c881a88d771aec3ac849f893e0d923acc1b100f2181c0ec85fd0c16178c0d381830eb11aee33e80790d7607642fe860b0c0e178c0d881a70eb2060c3b047598eb214bc40687a905c70b8c297879b155122a6174913d0cd90b8e29788070f9e20343d487db0fca26cc3cd8c7d14de18ec17147598eb21f6c3f28893159628bc7e482eb0cd9224e40387cf0fb61f944d98fc918c221d6174866c8eb3149c1a18a6483b307643ac828d83220a323acc0790c0e07642fe81b1034e20943ed8819074e1d6442fc1830519032e00f802f01950a360d3828c83b301e430581b1034e29ac0ec819113a214ec29785fd0c0e1f6c40c81a9202e2e748d28b988353) (ReplayFast.packedGroup 6 0x13e428a81a91906120427c833504ed06a628a840308d201e427c833500f213e415381a917ad0a9e56b82a7184914562348be489f3151c828440388d2100a250c7bd2355100e60580790da62acc5f2849f0a521204606863b0805127e0468bee87db15cc2a583ed08550fce1f98806884f1e541544403884e350c2c9840286b306441b2836905ae0d62234c6d100f1119631d86870a0a1a3a20cc373102a0d7a20ac63b1a490fbe40c86c886b31d7403c81911076397c01280cf07de15248ac4335866a14a42958c1a866b312c29a8c2484ef319c4c28c3c840311b423480ce811b0644245827680f30804046807917f108061a3820084ef1e8c358855c84032c5c03cc20100f1032e31d84a080f301e406584e904ee39a44a542778196023422d40cb8196149c03c853d0be1053635b8a8c819701e4065814d068e120c35887a3032239a444b414d819601e413b8347029909de2448191091641441b2883b0a4615341bc801f004a00cc27c840084030d1c03c414d968e1aec7e78a0a819701e42ae849480f301e4241814d0a4e080435887a3101a1ea40658358840301e4734808d03b32084301414d80f202340a684830d621e8c0c88b4b068a264a0a6c08d093e064420c40cb86c21e22048c38105be0b6c2ed407980f202340488c8d18ba3284297890d101a1f6c40387a910321f3c4dd8c9d019631e429e88e503b20d643cd9017186618dc72c8183172e20ec357801f006608042f083db1d2e280c04b87668197064424586ad0f4502460468bf9066a14bc046809101962a64575888115ae239440386db03b22afc73187970c6e190c3cd883d15d21ab40c1894706d220ec3b084891cb2080413b85e107b6280a065c08d066a14bc36d8797100e398c04880cb16ce320c41e83370f36269c5cf81831411032e04683350a5e201c3e78e630fb6206404889bb082a032c0a68c25166230e40ec879b06b22a343578637030639642f185d9040220ea065c08d066a024429788071cc6255c0468335012212243ae83691076396406544158a5e2394153c41504162d2a0a6c419054e1192065c5790a5e201c3e7836904ea187431b87db10320d941b68201003e26ec13b8a03029a14f475c869d0d1614540658954829b053463f40cb87b61782048c08d066a14bc0c88369012209d4575915307be3b7a048c08d0322032c1b48e5901222d9c19b8b9f021b1ac4737409183220da441d8201003e396413a836505ae0db404683350a5e1b6c3cb856120a2039429d810d012222bc31b86430d9a0eb475c868909451b365988c39151a1ac42f185d88ac31d74244819106d220ec00f82011cb209dc8568a028abb064424f44f38a5e14f43cd8ecb1cd90cd60468c55167e15746258527101a0cdc27987a917060d14358898906b2051472c8361066915760468c55167e319c47488eb032213cc2988c1b0912032c1b2836910761d841b682751cb2080413b904107de148c8ac86970a7638f422a80910bc2190c63144f3959a319c3ed8807151a0cdc40c87cf0bc62e0c1b4883b137609d472c820118c61f0c3578ec8896b0d1c39744a18bda100a24ac34713c111965228b3088332e8c5a544038fb6201c44d87e50f9e19b414e87c287c70cfc5d88af287c30d1c5454307875a2f52046c08d00f20c1c5f843a79ae61f8a183c08d060e2fd21bbc63f22610c1e18387a5011a0ddc1f18acf15720f8429584c50c760e9a1f1c4ef090612bc092811d103e0ea4734896321ae0f8c20c820b209e1c7c1a287bb05e237f43e789bb132d0f8e40f83a9100e1fcc3678dfd1cc61f3c3e0904f04162d04593886d16a50dde41288071bfa398c3e78377159e2ae443683a78d9e2b7a1bbc8250fe61f045ed8377054e2f321bbcb4114523072183c08d1556023418386cf17ed0c1e36786a90f4a15e404683071cd2120c277881f21ae258c44684af075204744a181b3224645e435f85e321321eec3de87cf0fca186c33583df08ba10aa183c3a70d520c1c17483770a5218ec59a820b092a1194533878906da416c3668c4f0a7612d41f143778942082c58b430786ee14a41834377900e37f41bb84a0874f1aa45a0820b05d218ec2018465092a29b43c4836d20b61b34636853b096a0e9a26ac4ef0d7d12d627b81451c0e0c22213c42709891286213863b098912562f782eb225e212a244c02f125d11962bc8819103a1ef43a287d10dc6413c154861b11fa19ba201c88b16810f8e4c0834516690e9e5a0834513150dde105837715ed0c1e57d8b34813b02740df42e78c7e36f2152c4ef1fe102463e18e810d99023603c87a501220a940468be90a7a0b9c4728ae30fb61ed43f28819060e1b3c64f430788be46942ae8de50912326a173c53d185e1f6c40388191cc61f3c1ac827505ce18ec3678c3085cf0c1c30e42a581221e9415282e7074e239436785270fb6206429e9017100e398c35489d7173a0d6472c8e6f08050e9e1d386cf18750e9e1d386cf15790e9e29386cf0d522cbc54683450bc625f41aec4f70d7d0b9e3d282a50d9e0d72153c3e114190a9604882a50a4e14f425a82e71576117c2b087db100e077c40c8e63128a405c7348a9d054e2b22173c5270d82201c3a48e6305ce082c6fa827506b314f4293836306d20db40c18eb90d123802173c53d0a4e1f6c40c91a50f6a)) (q (ReplayFast.packedGroup 6 0x35da0a1c5a30c12038c2cf85810d32025c30f87d9003203243b38081006a04640a185a30c12167c06481050b021a5434c855706d210942358f7d034d038e2d180190192182430f83b503b21a6407182e30d1e1ca2171c119031e050a071c1d900320ed404b85a30192038c01480c710b2069e2a7847481c7076434c8019076a0ea404b85a30c12187c3ec82970192158c08c81a701c6050e0a1810a81c71a540828349020a060c2be837d05c6145419a80e307c615f47ba86950d320da4282847481c71d640718c97173e13cc64143e39baa35746da83170a990b8e1f1840505c612521b4ce4f1c7e137a0d3c6950d3213840a181a686930ccc198822306fd07662d181b98c121682071c64312aa0cdc5cd40c9877a191a04bc15f00f200642d186090afe167c38f861f012e01640868348812f0ed41de8755006a04640c68369037a025c21090410c9a3fa200cc5a30c12187c00c82f71ad230a42d385a1056a021434a85810afe012404a86d31efe032401181b9093e12d200cc6d30b46182400c87d90c3e1f443f680e2824320e41a2889c81cb0d441a3883081c701e40d78121006a047407281051cd207643d4855d1ff1029e07180a6835f06bc1a447ed8b020edc2cf47e39c7206fa3ecc5a30fa718247e140199852168c304801905cd10163ec91a285cf169c2d085810785076620281d883530cfc0d440198da6168c304861f0c8e0114139826f059e08d417d85a10afe012c0248019003601e43cd82e68fa30efc32347b58b421ece34a83308f53029c3d3c1f3037d1e962e8869a8f3705141bf8ff885cf033c17381be8f2b3e4c06747618fa614bc29a8bcc8bbb1abc2ee4121a0fe04844b141b99bf206e401a475d809604b22f0d0830bc200d23accc630c86319a17cc58305f11d5601a818d06c9181e35886068e93151c09847458c9618ba397c19103751ca6291808300691c7e041808506d114565668ad70902145237fc6ff18aa14c460d46ff8a5e14d461646f79a6236b414f8da68d9b430434242a390ca373c69a82a31b451a3e043868e88eb1a6434a85831912137c18884748d9714ec09846bb876a167a34ec48b21351a4e06680c305f91a3e1cc803485f3007c01982f88d1704e400587b88d0f186413e43a5874a0ffa30ec57f0b49186e0a2810d1ff2180e16d822e86b311a41ac45fb85be197a283c45507b911d634a8699232e17ea064ce45006a11d406485068bf739144ec80348be33df47ba86848bc3124c0c785e11442148a2f0c51d0a3e10040c78e448373122408e818d021606e40b787ec8bb312dc34d45a388d22874590458f872e36522bcc3470d95158624680348abb03041bf454d961e09e45b345058a0a11640c7854e835f016406481ae8a2b2bac5748aa315322b84566857b0d460c2c44986928a23112c23a45078cbe1a12274c2dd045d138e271896709d22f6a271c4e709c625aa282c4591e2d12d63d384b50d0913e62fd8be4896b3d9414c449f85b20a6433987a6891b1ac438e44899bf200d408e84ae88b70d1c22d4469869e0d1c51b4465828a0c2426e848d07b90b8e29e82e2882b028421544039ffa14021f9c34709110fb602986fe87c3012c7bf43598be242ac283433586e60dc45b542e7818607ca0b9c1bb02e606f2154c1f3036d0a9e29e8bee851b07ec39441b386e20d7a0d7c05706fe0cb20a6c9c11795023603c86d30119032e1a38b1e811b01e404684e101960a9c1ac875d11da120c35887a3203a06cc0d7861d06f21e22065c0cb029a100c03c86d115d505360658ca9019601e40a686d11955053603c808d09c20a9c1ac86b1019605343ae82e908d2245c5b38c83041614a43f987471bea0aa413a808906c60db41bc8f2b03aa18720a6c0790da2319a065c2a7011a0b9c06583e10a0a1acc35883590d3e3c443c4852906da1052065c359051a05341a380cb16290a361ac828c85cf01e417386d115650b9e28a808d054e138403c86d1093e30341ac85290d821da4358807905d20cd43c4836d071a07542b983ed0a76152c04b82e6866b11742d1428d851a0cd4065c2e90c76032c232909285cf0fcc0c182e6854f01e436984f9054e39a420242a789f212d427c808d054e157450d814d019614a42888b14829b2c7c5f68529029913e62348b2109130cdc5bb43f3890214a41f942e786ca20ec5428368835b1ab42ec408d80f21b4c24485e105ce023427c81ad1fe113e62bc88f9090612b41d48b7a89130d1c17344058d660d4442842e780f21b4c2f0808d00f211a4301875d091223b424184f90d62427409284ad0f4640741cd91230b1e06bc0d9865520da0d8c1bc861d080a15345758b671956329c10582e68a9b158430d854d04162b5c3aa8aec8c3b08041f6461b96d22d2c3aa8b308c0702342348e6903b117c6855895c8bdb03041c045e1811a13b403c45619b5236dc30c8dbc8a9b2afc1058b30854f0cfc1a38afc83530d1c577408d83520232146c347166506a63698078811b06a4046828d066a0d1c5a4869f0a5223e4766428d811a06a414682a70bda0d1c5a385291a5d0a9e2f68bbb070a0a9a146cb8b07c20a340654505868e2a5a201c34715290cd61a38b3c851b17b469587ff0dc61fe43e885790fee18ec336861b0a0a0a32153c63b209234aa13bc3ad17ad06a603c840308d2) (q (ReplayFast.packedGroup 6 0x262c06380c50cb5175e2eb886a86df089c1f2436786ce020404282b306dd1e866c2891c86df031405e83030d9e42021b3c8b701220dbc1b387a111090a8e040808505451e864c580c7018a021c04080850056020c36886cf05623c5c32d85210f4208d41b88879112e21dc43d8dc510e521e6042899b122221e448a489786e2021417490211bc2240c29e88f2910b0d9c442889e86df22c41b7833b10d50dbe4c5891911620314042802b01061c944408897046a30a448e836505d222f41b782791b9d225e2f1826a8e4b020404282ac8123024444b8724917703141bd47258e4a235a45bc0c507011c96367872490c702040428d0b1a0e0a7468648479a0e164c6884725817a006c038808701061c9434b88470a46218a423c725010e1a5c04185251b021a9c3688a0f0caa211a392c0c7018a021c04280830da23d743188f17141e14844238083018a178c1c083650622031c36880871e2e02147ae8631232a1c9244bc09111ae0f9436786ab018e031404380850106178c3688f5d1e2e18c42908897141e211e44e884711b2179446e4847810e211c4838915137e23d2423c5e511f6242c42388ee913b244447f890f11e2211c46d4897844e23da43cc6431ba91fde062871f06fd175e1a1889c87cb02f47b740918122233438f8091112e16ac1f285e511ae1b3c062837f018e197445d837119e90f9606380c5121a22dc1bf837119ea1b3c32e436b86e6227a048c0c5010a020c1b580910d5e447a048c87907ca024409985e30fee46542eb47f791ca1fda47bc0c7018a3e32472c6cf11ad21e604380830a4221e4063808701063c5a43cc0870106178c29186970d32175c36987f7818e031404380851eb90246048908307cb218c46b409186d6021c04280830bc602446698ceb198a33b4285887881230dac04380810106178c1f28879012232d4658850b196d02462f1836b112e021c04187f719ae33fc22081cd012216a406380c5010e01dc2f1831b0d5e0c942ed88e519be0924160880b01a6035467e8cf08fef178c1b588970fee21e604880c7018a021c04186af064a176c2ee88e50d32149436788f68fef0e5421d85a901060f543bc8e850fee0242434c5a907a91fde18d8325199633442858ce087cb16a444b8087010633046668cc90a1611041ca87f707ca1e0475883d48fef021c6648081195e00b400d8409081e0f14663436b91ae0dac3fb4863818e1b442a747f7818e031404380850056178c3678f5d0bb608b406280bd0102021413985ef85660c0a1b5c6a7018e031405e8087010a020c1b58ec70da21b3c6cc8f5d1e2e0c142f78ce719da1b1467745ef81020214156899b0fee17bc485887904f222da3fbc8690fee09e4431499b90fe245413c88ba912f235c0418cd5010a33a40438cf7018e031436886cf1eba3c5c2908cfb0c62225c30c88f2932714e43ed4991940e14bc50c498f8a6614bc4ff498d885e10ac1d483df1eb5262e04280871e410296145910f0566039c05249898bd235c24c2c3ad213126062298f2e92fb07dc11e821a89cf139c4a549619e020192211c4231f5125762bb8d4092b30524017823484e30bcc111827092af039c0df495587b613724a9c5850c5d251e17a82b484ff0b8413f4945877212b20d7c459035d0e9624583a4801337246e58dc3001234ca4a1c48307631ac40a284da814f0e4c1f390c30761010602080a6925f120c7f0492b91da13b4494c04b0959245e0a2817c8e8b16143a249058cee450a480c2c7043923f6221915c91f30b6414c48eb844e09aa474c8e91b8e16ac6e648e98b5e16b46f848e58cb63d0432e43e388860f8a471cd111a12344c467c44303ee0f8e1c883e2915f1864467488f8072223a456c25d00cd22a601c806091330b7c32d437d84860df244bccf90a1633da449c5c3045d223e127805e8837111c20d451d87be14720eac15b03aa057469e488d83ee0862445ca1303be24a2436cf1f003a3b022fec57d0bfa1682432c1fd05aa08b242ec0ed10b30b3c1824043808604b2428c0eb03e5212e2d690cb0e761f342f942138b5e084c1ea483d9f5e0f540078015101d1bce2be86f2907305140bf48318866118a410c225019d1f9e33587e70b291e0e3e3881c8de717fc2d044f386be3ab48b4427f8faa13ca13ec2bb2291061604180f31d45024e0708f048013186415f843f081a002414f8007000a0f9c13e87430f050026206829f0c320afc070843f0012024c379873d0ed609fc0c283e8902b013477447f7810a0204156885c8fb3171c71347d18816444a3e1c4411ea91ea621a8f548ecf03bc02a8ee68eb7021416a80ce8eb310ec1ca83cc8e53041488046e183a204fa326c0ef0aca14422abc6291b3515362bf862e8a2b03640314505888607dc1f144f38f8609d415744b585b241b4866449f8642384224ac92b13f9084e12a821288eb013c74c4421809e4392202c31d224d0f8e2d986e121910df639b86ed00be001410c4369829e223c2e287e10026000c7cc434980f632ea19ac52b0db50b8e02583c283b303cc75f41af85a6416204bc54715062f8200cc5a30032025c0a1c0a115e1025e369809681c7051c26d850709b1025e0af80190b46182404b83b90eb5025e04b81af0b46006406486090c3e038c2cf86990b02050c17180351c8a069e04180871e2e) (ReplayFast.packedGroup 6 0x200c3c08eb1206122ae0a88e9291470144382880f0e2600541f5489f83ee341a44ec07d21d5225e7d88d02910b01f403f8d0b1a2a111c82048818472341a43fc0e10592090c47e441b883a106a14ac0dd038e0a5243ec44b00aa03bc82082df1c7a021c0048d1d0cea3d7243dc43b086a345468b80870ecd21ce4398d0b0e621cec3b286490c2a186468a88798a32393a439c45500aa41040758d0503861f762678d008a3702a42d682450e621cec3b287dd0c2a186468a851b1c9d1f760048f450862110c21c8445087e344c68b8d1b1a2a016c3ee81fb1a160b5c7d088268fbb0e7c68d86650b5a18dc12285e30576085410c873b0f9a17dc4398cad1c3a12ec26381ad1a3212bc2c280970fb921ce39d87cd0bee3a44373887186a222b214ac6650b5a091415d879100fa01ec0068d0b1a06393410c836105ae0a6c39d82950eca185432447918576014440787030e9607d40fd87af0536342c324902b1cb6185441d451b848a146c22e87911f5a34140e081c710e11e46227805b2082342c0fd8e4d053a341a28dc6650b5a02dc15d8d1706ea344c02d844f073e1e444398d0f0a36410468587310e761e4c3b2809310ef19242048615080121ce0e981cb10e3346c28c8d028f230e7c22786651c56101c204861508c63d143d787908a37345c1ba8d130cca146c68181c9039a21ae6808867899e346a28dc5ad016e146428d8d1b03a23404082886720ba342c398873b0f2615062a0846690cf3f7c2ae4863800200346c1485f80fe10cc77c449f893e3402427c2df0f1b0e1468747299a02411c77841e788121e3468781cb039e340c680872903ce44423c6c451015202d47a485fb06fe198430a862906a6118c6858f830f19212e1278d0686eb096c2d582bf0cce038421a805310960f543bc8eb10f961ebc3c785f30bee3e2c04984670a621f6c40388190f9e3eec75a83750a8239aa425c667057e03842d5843500a6003c1e987791d621f2c3c78eb50bee024c23383750a8214c475b48498ef21bbc818800700c51df668685b1857e038411b88fd1a12199c21a8d070072018c37386ef0de21df43a7879305da024c233829b053a0e142988d0b1a1e07f48158e591a06185403d8649102a16c42a08eb8908b08dc1328d0910831414683483587163432418c23b1a0d209e1c58d048fef1b1468747a19a0e211c42547258012198c3328d171a1a0b443f546a781d605b403a806f003600842678d1b09961c943d086c50d4e343a3d0cd1107b61124214840f17a11a9e02d86a68e4b133c68d84cb00b6113c3628d0f0d4f45b42dd826a8cf316cc1c8844307a916fe26784f98d8a346a1adc5bf06b5025604a81be89c7138c27c45ef96ae0d144ce45d9898217622ebc4c7099a39ca286c273046513fe269869a8823412c6b0440f8816358c2078d16881710442058d1489ab036c74a82b088f3053c09e440d838604f21b7c4350ab6119a1b5c02107b90d9e1a38a4086af102c15886190f1a1dfc1f34311809604ba158c40b10610a8e0228070854341cc15941d580260f320d5c1d503550a7e313911e83ab077c0eb89ae835724e40ed891e81a7153c06980ce82bb05740ea8cc2834f14dc29c8c1483470d1c44441738a6206aa0b5c57d108100264448347001104a635983588013002446b40d3818e069a004c009005a00a400d802b1b2a034c2f186a702520d744b141298d4e178c1ae86a70bc6135400485e302e604a406a82270fee130c196412981a600a400d8129017a07c438f816b108905ce00d8029025202f406980c5106e068c367830501020214156887102e6218a0d1c0bd03e202144248d49104e077c427416b818a0dfc040808302d622aa0b9c2a1053e3562069c6d111ad002600480d311ad05ae1b8836a81a7222406285e301a61c7c1bf805d03461aac06a86d102e613f40b7907d02d6175c463884511ce23020d1c5e30e3e0c443548173817a0204014801b01061afc27f84fd02e607c465940d58d561afa069c835068a2222048c305056101de4518d3e807b34a46b781a31a8d002601e836f06ce00f42f780910f421b441f280c7018a262c32c8a0f0056031411780c7017a11e40048867122223fc46d82eb08be33ca004c0090cf2338a01ec5ef06ce02444c580c7010e020c43c86cf0da23c5c290871f141e22744c587250106021c2908a0f10d6031c05e8479018a0dfc32c8237010202142868357054601dc2d582cb1bb2374469b8dd70cc6035401e8da480ef021c0408077010a020c6e98d7d1a72376c6ee8ddf057a072c0698053087619a42068eea86af020c04385211316266c43886a30c7e0d5a286c5e30aea16821abc081010614341ab8d27053e35fa286c8b304f223ca1abc0c506fe021c1ab88b9116a14f442f435786aa0d5c2868de690d721f443f887711be21ca004c08510d6021c4748081010616b42d580091af121ae43585ad0b5636fa43cc0910bde1c94440898b12320d9c48980c7018a1c7c45e82790cbe22f4062808506fe190c1b88dd490d7376c2d78dc08cf316bc67d45ef91ae175e06280bd0102021436785ee86df1b3c2eb436786ce024406280bd0bc615f489d85dd044e0dbc182809106ce178c89d857d0bba19e41b7c36f044e020404288790562262c04286cf0e3e246443588bd110209e412d8ce490f3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34646828cad0ace03ac78684de92771dc4383891d06360c94680893982aa04f248ece031bee344c28bc5a907a50d0607e8d0083c30d8428b805b08aa410406881e11a1a03b46568341099b1e1468443419c1e0bd443290730d5e173434d41e186c2145c22a904103c2345428c8341099a18ac34d41e1923a0d8428b84552082078425d8d1891c3185414c41e1809e0d840a981e1033a23847d8858520712476027900d0a0e12ec68a80311a3241740a9819d03c12466214904b14a1245616489152296341a48ac7370b8a0c8409e49138026005409c870d043124463bb87790b8a3a1409c801104311a2e3c7878b1d3e1a2a487c23700e2341c010890d04763422486c5c7205e0f72485cfa5120f16a42d7865d0cee3472481c05501da033a455c31b064a22ac68048ff84be0f54780806691f718a486048f780fa0b0c75a48f585760b046868eff1a1523ce1c38d0491e3223c68348ef87aa40c42d485af1a3e342413084e9003e01b22b3c1750ace2142474c1c3097e3402158c2b11069236625f8d188563037c2198f792096435415881c31a0205c468c88d91eb118f61928d08856323a468d8f792096344406f839500a610cc03f88ef07aa1dcc758877f0f1e3ad41f382b1056e1854330863d1a3e116432d48ef88ba0f7c7bc8429209603b413385a900e22944683801f0476442c68448e99ef2412c06f84330ab2236423048e79d621d62449c2b705720aec15f8d0b1a12347c0fe8265112508e611c81f70576038422c84531a363454413807f086a014c3ac87791d623a1475a821703a2073418d8d011f2a340a472c3d50b5e347245ecd0d01c2093c01c80630dce1dc445e8d0910fe239245ecd0d01c2093c01c80630dde1d3c3738771117a16a446788e59a3e237e22988dd8eb23452467cd0d049e038415f877d0cce41cc176829d1a1522f67768d1508a6230468f48b784ae21ee01c8fa690bb342c6838d0d055a0a7442e47d183fe17640fe80c301d603bc0768d0d055a1f4242ec25114651f460fe8d0b053a346468b8d050ab600cc1ee85d70b8e15cc68e825114611ea6038876781d603b42d8c8351a09075612681d4881b110443d8d1a83ab07546848159081a16c405c82b9057a0afc6858d0f1a3e1d641e98d150b5218a422985fa881b01643bb877b0b8a1bc407e840d027604f46818d05000602a40e781d10106017c6878d1b195a0b6c07582330ece38f468e876d1a2d16c60ea8d0902b216c465680d9111e1b9c383813b027a004c05b83cc8b6305642d8843501c20f340078d651a0a08cc2758d1c8b63345c2d884430882347c68d82dd10f516c62708f551a2201143ac83cd1a2a0e3c87d41d582b20aec19081f7216244b439b873b0b8a1dec0ea813a881708cc68480eb22d60a8c68c8d1105760904683832102b207dc858912d0e761dec7aa4233837a347c075805507960b742e18265045e08cc8b5801f005601b476084dd1c7a3fb20dec637037a34043d48d0d0b62052c3e88d0904ca18dc0de8d010f5234342d8814b0fa2342422180eb054634447aa87771d6217143c7840b06360c7c68782db1179102e02a813b027a03ec0e781d10106343c68d82db0ece033c68b84510816024a3e8c2bf088622042d98321043a1cdc39d85c50ef643a409d47a988863de46888f550eee1de475885c51d0a1e3c3d4814b0fa2342416485b30642087c008813a8fa33de4688826701d61f4418d88b48fa303ac07e813d1a0602a40e880831de6346c228844b10ba345468b866105611ea613391168b6303ac8838d111a0e16c4684826500e91e7e30a90331a1516c611c88ce837b347c075816d220e34440de8d171c36341c03a801d04ce099478f8d0d1a12356c18d86791d5e42c20dec16d037a435468645939de6342441888e2837b347c22180eb02da441c6888391079a3ac43c7845d0b62199c07080931a32119c20785510aaa07b468d91110379084e1c8843500121db410285931a1a038433482130b5e342416e879f08a634541588fd50fa11e7e0758055019d0d2e06d8062842722dc1ea42058eda13ac68c8f271a220e440ba85e301d610d46838847007e09541098d0904c201b400f84e90b5243cc1ea8a4112761de41a582048edb13ac68c8f271a220e4468f86630f3e341a275c0eb00aa13ac68883910f523434683876d1a3e198c3cfc25511711db66838d1107220f2c2708009086a0b4c0d783cd0ee61db43e88d1508a63da426e44eb801203ac02a80450f3e0e5468a88dd09d6114c46f85af1a120b7406748df886a0f4a46ec4351a3e16ac1e986630b5623723cfc79f1a3e16ac818866311bb1de43e5874d119b0954683479f886a0f34275c00901d601543bc8e8509d61e7c4668d0c8f3f03ac02a82d3019d13ae758878f0ef23a143bb879f01d610d406684591a36155446d8d0d0d6e13ac0a5806d1a0e08dc1308d090b5e10140fb8f431a1e0c6c1c048db81c219a423347a986ea347c33480e10f52114c68a82b111b338bc3ac47a986ea347c00480eb00aa1ea43bc8e85119b033c15b82d905ba342c68481fb0b5e091410c45b19e4e34441c883751a3a16c48b548459a323c9c68845b1908a16c465648c7853a08e417648c188860f4a45ed0d300e122e62d58847206222de10685f2916b09844c180709167097c03248b1872a) (ReplayFast.packedGroup 6 0x346c71284451a260e44477420d8d6e17d2102cd0901d6081468f8075037a34742d682c902ea05b468c8d0104921adc190821d0e761f341068e230e9a345a106c5ad108e17d2102cd09040a34341068d1308ae08ce0de8d1d001203ac02a884f019d08360de8d1d048a45ac68c84eb1a2e388c68883910b5e0aec68381f71e6108160de8d1d00120b4c07583050cf6345c1028d1308ae240a0dec0eb0682344c0de820d1a3e343c1198d0d04ce3de41698f6d22d6344468c839d1a120c74408886d1a02073c0ac87110ef645147aa8431120d0e762e182a0868303ac1a08d0904ca2434010807086830e746878501073a343c10a80eb00ea05b44188d01065a0c8c5254233837a347c2808233088210d468d8d170cea38d2119c0eb054634441198d0911263d5420587791a023a142fc420d837a347c0708d09041a099c6838d0d0682113411c8d16841b06f468f82df081a038468480eb054634447aa87791d0a083468682bb081634042fcc86d063614fa106c2df1dad038607585f900e217e416d80eb00aa08dc13082651a0e343468e800901c2033c689820d089a345c109c21309d62112106cd1f0eda16ac3328d171c6e111c68c8d150d6e1d6410685f68bf30b6c02a801b008a341c68885f9046e09841328d0d1a3a038468983910426345c3e4c1d91a3e199445c45f9803e0b6c11785f91a3a171c2e18d13037a347a2fcc2db003e08bc0228d070bc6211c12a90f314b1038602a80eb00120b6c06784491a2e115c68f8663089e345422a8d1b0862178c4468d0d0d0a096c07085f91a323c9c214904b17a917e635b855508ce1e3c3e485f90b22211c1cb8045078e23b45fb488d80aa03ac00482db019e115413086571cc205d40b689550541214679f813c873b0e741a0474d8cc61d322b7c1750ade2142396d00d1a291a9e1ee83971a2105660ac813c8a7f42c4683450184ce135e1c28d0c868303ac68381f7042a01548208d0b058214fc11b82671a1a223414e82170e661cdc74d85c51da60d4c26b8d13037a347c16f80cf0106006c45d8d0300de05141a044d780aa03ac8208d0b1a0e14fc1338d0d058207dc11b8215111a085c3998e9b2066185439b87ad1152347c30c8d15010e40341cf8e4f019e18142ff809709ae3c9c0229003078d135e727848b0a0640342d4839f1a3e085435390f71a021cb468188791a36135c0e881750a0215442a2453f80aa03ac8208d0b1a0e01c400d916d04763434156829d14590e761ce8d0904ca171c817439d889e34542248d1708aa10c402a80eb1152347c1ce8d0d1ef2099c4188918873b0b2468381f7042a014468a807f1a36345c12080e10cce231c688904b111a085c399873b0e6a1dfc3c98eb5224214fc1ce48c79a0e07dc10a80eb220e05b44468d01042e3a1485b48a985be447422b802d019d229e00485af0b5a344c7948d1e911b0c6c0758d0906421d466808f1f02da3d320c4cd1f0cce10e407085a9056e16fc680804f039e1d2c68482d50b9a342c83387af0c9218643628d151a3640fc25d81888e97073c02783230a223ad475d87350022087a288c00b001a363a0cec66701c20adc16d82d71a12342c4408d070e62392c463418987b209d404b8d1f0b5201f415b80c1099e151c28c8d011a06013c0e487511a1a06242888a211a2e185433380e1114d06262d485191a061d4468681c901f6400c2818d1900fa0adc06084090e96345c71986cf09c6052c87f81391a0a1c2438a8189033a3d8a3a8c2b7059e0b446848d0f03f60c8c396474b8392013c28d472d843e1c3407e451b8cce45f204bcd1f018210e42218445087e345c6898d1b1a2a12ec68c89530976393c7f885471c661b3c32280971815055e68085a903f634640ab8d0f05a2343416f8d1f0d5a033426d83d90b76146c68e4157856e03040e78323043e1cdc2e2813d02ae052c0378cac8dd316a415b8045195a341c82380db11521b9c74886e91a160b54684823d11191ba668385a904ea26c468482cf044a3434156829d049e28b21ccc1c3038a084668083251a1d07e603e85d31a26014c2e18d1d01a2030c06080bd03f232b407780eb1206345c6828d0d086a19a415c829d04a21d2c17681c70ea2346c3c988e906de34620fcc1f90ba6344c2e18d1d0b520344061803904ae018c7d386e70dd21bbc68a873d13661cb43a78d0d05720a74819821105da185442386690732345c20e8400936703d468b89b3086a10e468985d31a3d26ce07a8d17007216a44d98fa31a2526ce0788d0501a2013403e85d31a3e0b1440487b91a02071c43349b183f20b0411e8218935f03d468b8435086e219c68949a79d0e018a23cc0ed195a00e40788d0501ea345c06880c10386053c4d38d09135e26a41178235046e0c6c02f8e8908f126be06880ed195a03c468289a71a12053c0e18039018226c468989af045e08d411b831b00be1b9c383813c936303c468280ed195a03d468b80d106d126be01980c307b926a621a84371a26175c68d49a783860b043c249a58296053c4cfc1491a01267615c829d1d563b4a4cdc1d1039a071c6808d031a0a3e544c1c8bd1959237616d802f11ba1a6c24686ad0469237607c8031005e04cc04182db00b21a542e582350636260c09d87110ef63dd4689884d1c7a430431288dc930734040ac815102aa)) (q (ReplayFast.packedGroup 6 0x16ac2d98d1d1a12098c192914e8d0f036c2218053058a01f43dc86e71a0e00e428080628c9b036c02980e11ef2341468881c71d6516ee839822f1a1607d4282c2c50d0d0ab622581e101c2341428285bb1a1a0ab443e87a8855b343468e8d131a3e19941568e231a0e09441ce42ad9a3a344c68f85ab1a1a01540778009019e09ac3ad82251a160ab4683829d155d16ee02a8d1d001203846828f5f0acd1416077844b03c2344c02a8d07049234341338f7907ca34440678ef307220b4c6848d1f106214120f0c1e10b76347401087f1117516ee0f0839f1a2a0e5c688838f0b76345c20784330976345c06d80e11a0a34642ad84610f1e1dbc8898d068b771f740f08397073e16ec077802100de0384099817a8b7710b432641e188aa038468280550a0e12ec2678d191a02078468485d30b8e347c68e8009069216ec68b80ef10421a2a2ddc4390b750d2615b82bf06911a2e68e800900aa03bc711875b1de643cc423885c8b77070c02780db0ab6198c345846683c3115426381e10b7634720f0c9bf136e345c22a80e11a0a002411f81e1056e0aec1a4c9031a19078628385a9099e34040e189bb1a1e036c44e83491a16078468149bf936e345c0708d05099e34040e185070b5202e421c8d1f223a347411f832110a126ee191912b120108fe11f8d06936f03846828455099e34040e185070b52015407789151a3e447443e8d1d1a1e002419180cf027a0b643878d0b136b3a14665491581c2341468081c3122926ce88e8d1c91df019c37387071e79037e2618d0081b7036c06f88ee92c3091c36b49558b52197248cc249195923ce68f8d15073e447206ec0dd01b223be68280e1195923b60ec8d1a918f341c01c8064917703842d848b98b8e08ba45bc5c50dda019a454c1551959223673f886d8072341a12dc25b1a19217e0aa8d00908b110c2228d130976346a3d0c7a11a09204637387071f111f3618f8d0e8f93140465642a185423db23e1c4211aca01f40078d0b07aa16a483947a98712343a3d0c3891a191506164824b08621154224844f1a36345c68a80db0a82217a3b6c02f00120b6c0ff83251ed2341c0a484310072095c0a587511a26132c27f47518b5625841e9474d80e232b20fcc2c51a3e0ae468681f908f11c0645b8d068cf7002433d8d0f0e02342c05c80ab056e178c07a8ef30fd611342238d131a3e34542d583950e9a32b43a88865046e21ec6834751864a34040aa88fe8e9b07f42fc467b857a0b2c33d470185720b1433dcd0d1a3e03d42268ef28bf303b413082cf045e01c468e804521e601144238d0704c2095452c45f59a0a15be1928567870e343a280c2531a0d13ae0788f6889af00e426b8d1f0b563e8a26bc03906961b9c3b888de881708dc13282630b8632b46868d070816344c45e82dd0cb9102e01c85c308ba115c713840b1a2218541a586e70e7a1dac8198d0b22863454207843307260f9a206c6630cce34741318d0c88170b7422b8658873b34441c888b8868309841328d0d06ea347211dc16d1a1e08ec68482db0b521d9c1a08d1f0b563474132902c868316a411d8d09049b0924686826109d2007c3d4424981c2209a11dc0e11a0a015411d85b30b5e347c68e82b11a2a092407688348493114c04382df019d08ee0fb80e11a0a05440e1912b04350836119816d1a1e0384682815103860834684912b03ee4324858821b1a3e0adc15d844d120e3432106c0e11a0a054410682611069083616d80ef01c234140e18e2300e20834688423382da343c0708d0502a2070c11b82550476093468e8d091a1a3de416d80ed116a01c4688840d0636083600f8391045e16a410642139ef234441c8831b05b610340708d0502a2070c106c3d50eee171409e41bd863e07dc11d82c7042e05d639b87350b8a3ad4005813682db0384479415984ca0b3c76e40e1837a34740ba80e11a1e08cc68982491a0e084c68b839d02da211c0ac8d191c6e00742d38f1f16e2075618f8d0082b305d4683816d1a2208cc689839d049206f468e82131a2e0384687800901d601543a8831f02b105b60ba834104c2343468382331a2603846878f27041a34640b68d01063e07521cec17501c20e747f6820c873b05d41a082230466344c12481bd1a3a341c1098d1704c2343400480551a220e443e44341849205d40708d0f068221b4680831f14950d060de8d1d049245ac68c86b70466344c2758d171c4634440ba80e11a1e002402a831b1a0e211c0ac8d011d820cac00f86bf14f643cc2748a7f0b56347a0acc1cf02b207543888d0d0ef60b3c3e18fa11a3509260de88cd1a3908ce0ba80e11a1e06f468e800901d608cc68d84551de6135a119c17501c2343c12481d98d8a347a0bac1750ade34620bac1bd1a3a05d41a08d17089a002402a81d905a608cc686434182ea06f468e800901d601542758d1308ae033c0ba82df05a6135c687424988ae06f468e800904663434102c2d3120505d60de8d1d02ea3c9c68c820d0d6e34240b68d01064208140a580451a3e16b411b8d0703ee432c39d87cd225217dc2fa8d130cc2198c2c883971a2e0f1c4768e24841b011438041759a3e05d40de8d1d1a12081411b87a082eb34440de8d1d1a1216b4102823701d6198433186651a2e3434683884721961cec3bd87cd041a34640ba85670ada) (ReplayFast.packedGroup 6 0x1e2c3be40d9888603e401780db01b2345c68684470896098c68a8d1b1a3a0e5428583d511621dcc68587150efe42e425ac3eb06a62382106c0b1027232b468f8443046e16a403d86dc82730f2c07086570b6102ce083802f046a02c468f822d004600a406780b3195a0d040778d16816700a401180cf01a2041c01782350162347c221822d046e16a40828d0300f6005c36e80290046033c0e08d051f5a41643be4017805e0adc00b871b1a3e083411a80b31a02041c05840b380520adc01180b30e36347c0178017041a08d432980cf0b863474325822d016a03e425a85cb195a055409c45cb81c20984077806b1a0a343468b81510cd225ca25ac2b7005e005c10682350b5212d468980b90e221dec1e9420d8e36347c00b820d0b961232106c31b0e36347c25a8d130166185400b80b9016a02ac15b80f9006200740118029005e08bc11b87a51a1a0ae415e8d0b1a1e189c3148325064e1a6c68a8d011bf204241ca8d030f6232b407082651a0a341c7e188ab0e121dfc10683c707ce412c68b47b182aa22dc09b47a584c2098c6838cad1a3a004c33d8d168e3712d468980b3002e02e405582b7005e18dc16582bf1a1e343438d8d15072a1e2c1928d011f3608bc1308263195a34740aa85ab11fd1e2e6898235045a16a411b86571a0e21ec656471b8596343c15b871b070112d60598017096a34543128d1f05961e2c6874625805e1bd4312848c8f1700a415b8023096a345422780cf0bda12d468a871b81660b14685862b091912d60598017016a02ac15b80f9005e0f7c25a831b0e36343c1928d010f16347c15f8d0d1a0e18b47cd910d045e17e411b8cad02aa00e474581368f17340424788dd02151c6e05982cb0586347c685862709191c5e1b08d028df7008c01480ef1e1512d61ef80b3002e0adc01782350dea3e6a059c017056e03e40118029005e02cc68f82cb058a0afc6878d0b1a1a252472c836106a6340c68384b5045a08dc13182f504c234740678cad0cf600e468b84d70696344c3738455089e1bec68d90b91a2912d600b80b31a3e0b1468589490596343c1b08325230d0cae25a813e8167005c15b80f9005e02cc22b845908a6344c68d8d150e2e08d418d832b1a021b8425ace470eb10cae0178017056e1c5c11a8105020e0cac1928d0f096a26ea38bc0b308ae344c2298d15072a116468d8017017203e42d483d50ee61c5438b8353217202c40848d028e2f02cc2d484531a2a116468d84571a26005c15b80f9005e0a6468582c31a1e0e0c77b831b1f3e3402149c65905f608ba059c2b7002e123c32f80b18b961e9200bc2b7004600a40178d0905920aec1608d1f1a1a342c00b80b105263a7432d40b19a120b0468582c71a1e02c41b080310052008c00e82c91a3e00bc31380b31a36123c39084d1021502ce68482c11a160b2468f86291a2a0b1c68780b106c2340c1a982bb1a1a00a400b802322da341436f8d17017202d407c85590a1642e438d87b10a8902c668482c71a1e0b047eb8d0a802f34241638d0f056e0dfc1648d1f08a6345422b8d13072a116468d80230dbe345c1608d0b057634341638d0f017202cc05880f906a60d84681850b21721c5c38d8eb10e2644846888d0703ee005c01c8cad1ef2239236fc2c91a3e113447a45438aaa346426187591a25150622986251b3d07fe2eb8d1b03fe176468c81fd0066007c1ee8d1f1a160b1403e80db0186113c68a86350c3208f4656826500e108f62aa8439009a2fd47c3913d17d6119c2a186de835b16b4164824b04321cec3c98540804b16242d48637005e007c06d80251a02052426586ad029641b473981ad1a16341c68487f1195a26fc4d840258872036c2d48033009e21740128d0903fa171c6858d1d00fa0b1433187030f721ebc3c586490c2a186468a844f08021024231402590ba036c0fa802b004a0b244db807d00fe342c68a82cd089e341c48180cf195a03c411e8d050432053c4dfce910dce3b6a4dbc2c9009e10e406d81f51d6a1cd4190821e90bb00ac01281d10386073c68d8d051a1e11548b6463d809e014431e8d00879f10e4221843f1a2e344c68a80870fd5004e16e8039046e036c1318d1d001221740318ef30dce03c417d87710e0e34140b089b71a02238c00983cf0cb926de68289b70acd26ee1618d0a936f0c942f648e39a0a070c7c481371a1e0c6c2f64821839e1bac02780db11ee342c04286e70ee2002c00987b9058e0af46848d0d104232b41e79073046e098c6838d1d10ba3bcc43ec38701e2341242ec45709ae344a1e7c5a90ba60f3c689482183fa098483985c30bf11f7606d80608edf10e41658eb48a2b090c28a476d88ae0b4c481801b00121fc468e4687801234721f1cd0903ee344c864873b0ef6417a1b7c0db1a12344c0fb90c90e761e4c0708d0511c60dbc33386631a1a3de468e415981ea099c03a814b055a346c02a83e502c6347c7bc8d111a0e056468481f707c6344c3f582d10fed0f8e41883e282c70b4c75f40d781ae058c030465784ce09842ed416f81b6110c162868703a607440e681c71a1e34046818d0505a2020c27586570b5205bc11b88fd1a12098c345cd1d09ae341a32bc0f105a2036c221868b02de08dc47e8d0904c60c9468e876d046905be07880db0cae0c140b786611a32155477a83d28d17))) (q (q (ReplayFast.packedGroup 6 0x14410e8d13099e346c2a08d15217210f4747421d804e02ec68f82d31a1a0b74684824105be343c16c8d0b1ed6009c05d8d1f05ba342402881051a060b7c68782d91a160d540fd82d31a1a037405980cd00f6005c07c80310e661cd474d87151d6a0a040c5843b0c2a087205dc0270176343416882cd059e343c6858d09053e1ccc19c85a9063a332a19cc29f0e66009c05d8d0d059e34241688d0f059a342c19c8d13063a1ff219cc027019a3c7214fc1051a06009c05d8d0d05a2343c1668d0b06aa0b3c68481fb0166033400b80f900623a6c38a82810316185430c821d8a06101c68a40bb804e02ec68482db0f1902ee01380c1003a02ec11b82430e9902ee0598027019a0414681807b002e00c405d8d1b088a08746898f5101ba227468582d72236343a10ec0dd0b66433c683420d9df220542d481cb80761a9a05dc0bb08861e2a05dc05101ba02cc01381051a0601ec00b87031d0a02ec68780b3020a340c03d84cf1a2616cc88d40bb85ae342c0fd90c90f1502ce01380cd018204146818017004600a405481cd0382072c68d8d051a1e38f4070916d05b6347c6568d0d1a12090c26788fd1a25009e0828d0306b6344c01381cd10cd009e0148023004e033c05d8d051f5a087468f84eb1a1a199c21c833901a2083468780b31a120414681807b053e1e4205dc21d1a3e192c05d429f86b6344c01380311ea102ee0828d030382009c1ad8d1300623d440598d0900a20414681807b002e00a40118027019e034405d871906b6344c14f8d1506720834687810701f200c4405889d0636342c1c183530316140c203862b09fd0d6e10e8d1f067200a40118027019e03440598d09020a340c00b85b308860d6c68281c110790d6e068832981c223f4656429f843a347c21f80290046009c06780d1041a343c0598d0900a20414681807b002e03e414f8d13028e39441c18d1b06a6073474790b8853f087468f80b31a1216cc1ad421d841a343c0828107043a0ca434d8147053d0ca61068d0f06520e0210ec3390052008c01380cf01a2083468780b31a12041c00b80310bf6196c2d483a30cc2344c1ad8d150802102423788171a2e0c6c21a84631dca08721adc3390052008c01380cf01a202cc68481051a06005c21d883d0382341407086d719590ce60148027016634244408d0d12060a32013c0b31a1220c4013428d848e32b2013c0b31a120a340138d0b03f610c402881051a0601ec08380170a3e344c22a844f08ae346c2928d151a3e073428586190e061c1440786271d0a1c4c2d68a711cfa0d6c68e860b168e0ce4641451f8166342414680271a1610c402881051a0601ec00b851f1a3e11642298d1b1a2a07344738eb48a3f07ec21881051a06005c86485b30e7622743bd81cd0ca6346c1ca84511a290a360598d090a7e20c468f80db1a2e11241f18d06804f10c40598d09020a340c00b8027039a070468d8d0508b211540708d1f1a2632b42d98960804f10c406180b31a1201440828d0300f6005c05d87031d6a1c1438c8e850f5e3ac4389828d1a3e147c22784511a2616cc3298015219208dc4408d0d004e185432486610609009e0178299004e0c12329c43107a9147e0828d0300f6005c21880b31a12014405d87190e0a1c4c1468d1f1d6a3ac407c802f1a2a189c14c83532172147a313cd151a3e10c403d801700a21c143898eb51d6218547f4835b0a16147e68d845520c2344a25ac39507a90d6e2188031003a0fac1f4839308120f14688428d886203e4017845708b2114c6898d1b1a2a142c85c8395096908360598d0900a20414681807b002e03e4017836d0396083429f86570e320a34218845708b2114c3828d131a363454389850b21720e541aa865307d50a3632b8719041a14fc0828d0303960db40598d0900f6041c00b8029005e0a342d483a306b6344c68e82450c4e342c866851f0c2a18a468d8d150882142c45146278396005c07c803103f60d5444e8731031610ec39985031a2a3a6c203861505010916122824b1a1a240c656451fa19a189c38d428d8062083428f853f020a340c0598d09020e00a401180cf0f42197c028861509a21a6c313828c8a3f083429f81051a0601ec00b81cb016634240288031020e00a401180cf0f421c1438986570e320db407c802f1a36147c68a850b21720d5468590cd0c4e185434d83eb072a134c689451f9a061e9428f84068f4b014430a8629051b0a3468547a18f42346c220843d1a2634542a0c54109fd1e862678d13086a345c3d0843b1a291e8632e846f21521c6e268869a8caf083429f81051a06072c0598d0900a201ec0838017006202ec32b8d1b0e3610d43c5c4cf1a251c6e0188107041a041468181cb00f6005c0598d0900a214fc05d8029004610c406786571a36345c7d68f090f41195e2208d1307463dd229fc0230052034406d80cf089a345a106c0230052347c29f80d101b6083406746538c2a4334685453f9a3e02cc6848051020a340c03d80170396192c3818e85063a14fa325c105088a110c68d8e511a25172e7d680f50b61083668b844b09f104e62218237068232b43be82630dba16ac68e40b3828e041c01782350166344c06cc5cd0baa1a6a059c107005e08d40588d1f0b5208b40828d03002e0f2c0598139195a036410681cd1a3611442258d151a2e) (ReplayFast.packedGroup 6 0x9c6808017107a070c1948d04820b0014689802f1a1216cc0078d1b016201840138d01002e008c0148881107a070c68280e11f4232b443f8d16816300bc68480051a26009c6808017016204e40828d1f0b661d2c68782d105ae34346858881033a1cc468b873b0ef6418c33c8d151c32344209cc0cd005e34240078d1b000a344c0138d0101f202a406d80dd1a2e343410f82d3059a04fc68f8d0b0e1e16cc4da4105805e34240138d01002e03e416f82d91a1e342c0e783231e0502c60178d09001e346c05d8d03004e340400b80f90a32345403f80b1020a347c16f8d0f039e3bba082c0b10176340c0078d1b0a323454281802f1a12001468980271a02005c2d9874b20ca343c30c82d71a1502c6066800f1a36009c68080f90152036c06e8d171a1a087c16982cd027e347c68587090efe0412017c02f0b52009c680804f01620b3c68680dd002e0b54685807d05b6343c0e78eb51d6200141e98d128213052c0398cac805f02c416a8d0b00fa005c1678d0d01ba009c68082db1a1e073c07c802f079e3412082c0bb1a06001468985030a32200c68a402f81c232b405882cf1a1a03740138d0105b6343c0e782d51a1601f416e8d1f0182003c68d80bb1a060014689801701f200bc75d87750636052c82382311e321df40c78e211a2d02c60078d1b0176340c08480271a02005c07c802f00c2041468f80b1053208d418d8ebb039e23746874105820a003c68d8061000a344c0138d0101f200bc09c8cad06d234140c285a907a61ddc3bd85c50de20874116831b02aa04ea10ec0271a0208dc0ecc15500cd061609c8cad000a344c0118029005e08bc11b877d04c61a2c82c41398176340c08480051a2600bc1a0822d045e40e42de8d1d0bf20dd46864105801e346c03080271a02008c0148d171f42112c68280cf038603bc656814f000a344c00b83ec80c3008c01480d101b6033c2258d16801f02ec6818109000a344c0138d01005e0874684810505b6003c18d8235045a02c411b8d1f00c20374686826304c2341c68e8cad007205543a840618176340c082800f063600bc10e8d0905b608d408480b11f62342c03e8d1f0b5208b40138d0103a20014689804f002e03e401187750e0a04e43bd8d170fea34540a881851a09003e10e8d09020a0b6c0138d0103a2001468980bb1a06042400b80f9005e1b84388877b00c23aec03e807f001e342c68a83d506c216a44a482350c560c9c34d4061800a344c01780dd0a7e0184686835b1a3d041610e8d09000a344c0118029005e343c08281d901a2036c06e8d171a1a058c1678d1f00c20d6e2d585a91a3a098c11741d99a1e03e40138d01020a1b8474f821d1a12074402780171d7623dc68582d505320762112c5a91ffd0876112835b1a1a0014689837b1a3e16cc10e80271a02074400b80f900c2144475d421d804e340407c82cd05a2342c6878323043a1b821bdc35b1a1a009c68081d10176340c00b80f905a614fc14c87751d760df40a5831b0646341468780f106f606340f542998176340c018802f00fa01fc68582991a290df61ad8d0d05a614fc0138d0103a2005c07c83ce86b7009c68081d1002e03e406e835b195a038468283a31a3e0df41e7c1510ee90df6017807d00fe342c68a837d0c5223e21d1c0dd004e34040e880051a26005c1c1c5b3110220f21bec0bb1a060d843d4435b81ba0d6a14cc4530c520a640c9840686b7009c680801703a21e12030c0051a26009c68080f9004600a406880db019e345c22584471a363e7c68a400580c2001468485d50b9a1c7214fc4491a2d089601383211a0100160138d010642001210fc0271a02008c014821e80c300c403083dc843f3d7c07a8d0f1de60c8c68441d58cc2199c7a48d1e820f00ec06d84d508c6345420490b280c3001418d80271a0200bc066823506423422002c00508aa346c0138d01086207442248d1701b603e400b844f1a2a01fc23a814b0186007403788a8800b009c6808017006200741ee85a9000a345c0308cad01c21bec0778d0500e201bc0e18237044a052c4288d0880c301846868031091e0f740138d0101f2041c25d8d1b03a204fc2e2815501ba16a400b837d06b5041e0308d0d01ba00c41ee85a9091e3924013801709b2411c14f85c50dda0df468485c7115a3472030c0051a2e00c41ee80230052075407a87eb02c63bec04b400580620f742d480271a02005c06d83831a3612ec68c83cf195a0e8c14f90471a1a1c3c2e281071d0a1bb46848061000a087a1e7c0e103c2054c68243a38706346c25d8027002e0a7c38785c5208e3a143768355067234221c1c0db00620f742d4848f004e340400b80f903a210dc75d851106b70364684435581ba3a9c4568d110fb23472083c029005e07541678ef30fd60f3c0838d168673090c28a8005042d0a7e0138d0101f212ec823813a8527092c431880a83ab009c68080f90062075416782d1059a34246878d0b07ba16a4857821d8e1a332a0eac0271a02005c07c80230052033c48180d101e232b4682814f038604dc23a85c500021bb403041078866347c68a85d30c4a0a4a082c02703a903f622a844f1a36142c68a40bb8306009c8c340b3846a0c6c07e4027802e03e40188105020e340c03d8027016602ec68f82d305be0b6416e8d0d1a1e342c68480dd06aa)) (q (ReplayFast.packedGroup 6 0x14c06d843103fa341c68582b903aa3ad475883cc83ab04f44cd41399a1a19a406e8457089e347c68a813903fa341c68582510b9d04e62278d1508aa346c22b8d1f01ba001411a822f046e04f409c8918827b07440e982108273013403f82bf0862146c40a904b006e0e5c72241078166346c21b80db1a0e00e408384571a3e04e468e82570cc6018c37386f10e0e1e4c23385551a32130c25b84c11a0239cc0e88235063624e209cc26303fe22e2059c45501660b3c083c01300ba04e434340b38976346422a8059009a343426785d71a02411c1aa86e70de21bac3838793045a08dc125823501660c6c681813d010602dc0e780cf1a1e087c0ea8d1d020e1f64688424b81b60b6c16a82dd1a1e342c68f81cf00fa1dba116c231045e0c6c16d813d039e343a02ecef3002703c468281611a0e00e40788d0501ea345c02e80d1000a08b48a78df7046e004c685805f1a3e11e4378840d1a021e4c40282419e46346a116cd07007203c468280f51a2e013406880c1073208b41298d1d00be098c375822f20e626a468588f708f20842116c0f11a0a08b42b78d00845b0344683825700ce1b9c38380f11a0a0c6c23c8e931a16340c1c3907303fa343c17a902a83eb07d44ce8d0a843f34342f1805d09c203040b386b70a1a0e146878325064e05f435f8974843b341c06180c11a1a087432c91430f3d08766868d0701a2030c33084630812100447d879e81af00e406880d700c6341412780f11a19079e12182bb01ba0014375873500ce0ce40a59047063605220d7c39701ba236c2338d1d0cce447468f419d9a2200ec12181d509aa1cb20cdcd01039e1ca20c7ce291a21061648a8d0882f300e415f80dd11fa018c68486e700b21cf415f903311fa342c3ad8d0882a70b742e190a2826704cc68e815308ba3eb42d841539a1a19d42268153109e061406780851a1605e468485c30cb9061602a8057195a05f4823883282f3090468c884f01ba19d422681851d221b9c1c58d0501c205e20c2c9550e6105e6656816382ce019a0a9c675089a11ec686856d104d04fe24f8cac8267347433a844d01ea04cc2d481590b8617046568d091a2611dc23d813f0ad6346209fc24702ce04fc688841d1a2a10ec1ca83d50ef61bc4463413f80760e440b382472282019468086e700ae1dc4011802707a904e613190a28267113468e86751c5902b619287f68157015c02e80dd1a1a036c68b80ad01a2002408481630fd6347c689825f10da1d42054c85f1a02002406e8d0d01b6345c02e81090fd6344c05680a9015604cc68d8f090896016468482450b5e244c48883d48267217c680800901ba343406d8d1700ba04243f58d13015a04cc08283d300b216bc68441338eee1dec2e286f121fa000c4594109995a037468682d3059e0b3468f8d091a1616b412587310e761dec084905f1a25042665680dd1a1a0b4c68f82d11a1e16fc68080dd1a1a0b3c684824b05a6347c2d682cd1a161cc474886e70e6e17141688d0f02aa3e24001806481f3178c07c826e820b034406d8d170012037468681631a3e1fac0678d13088e40c41ca8d1481f3002406e8d0d01b6345c0688059059e058c78488ec816301346fb8d0b1a0e01f416180391cf5018639e863705b602c4685861900c2344c2e38d0720663434131822f005607fc3f58d16816310fc07c8d0d04c602c483940f983fa01fc17080dd016237dc192863d1a021ee40e48d0301770ad481540b18ee216a42e384b51a25018639e861900c240cc6834061887e0e543b88d0d10d2098c16d873d229e16ec68383250536340423c82fc805f066c681402381ea058a00bccad015a02dc05c8023004e005c1698f08804f0014015801b005a021c0048d151a3a10ec68985c11b29008e02c84cc802f341468687a91a0a32b400b8d090862003c09980230e7e009c8888d150876344c2e984bb1e5e34640bc90030d9e138a013c14f015a03ec3f085c50dda23c2011c1330862159410084711e92174c2e88d13087634541d284da802f02b405b80b90f09003e16e82df1a1243d468740058052008c01880271a02001468980bb1a06003c2188443088210ec21a8d1f1a36345468b851907fe38848888d050aca080468c82dd05a60b7c0a98d091a1a343c15690f51959003e05d8d03004e340400b80f9004600a40078d1b0162041468f829908b2033c0178d171f5a3c540778d051a1a32b40a790fe805f02c40078d1b020a347c14c8061004e340400b80f9005e34140e183ce805f042405881051a3e0a640078d1b00c200bc68480051a26009c680804f002e008c01480e1035e32b46868f3302721de43bd8e850de20ce409a806682730014689802f1a1200a401181051a3e003c68d81af1a1a04240708cad04fa16a40138d01002e013c058806105323ccc22c80cf0176340c0188759079a345400a851903ce0ffa084c1051a3e00bc684800f1a36008c01482370212341407081af195a090c68641098162041468f8299001e346c03080051a26009c680801701f200740e1836902121dd2082c00f1a3602c403080bb1a06001468980271a02005c07c801d004600a40828d0d1e2a345c09c8237027e34140e18369195a240c076845100da34540a5807f0ee904fe09c802f1a12038414641398162003c68d80051a2600bc68485b300c2) (q (ReplayFast.packedGroup 6 0x1bc41a5402588620b3c00480050fd6115422783d71a2e346c68a8073006e3914115802480e7007c65682cf00121fac68b866301b60d2c26a86ef0de234443e587930be6119c23185910aaa10241e08d19094e0362029c009003e32b40298d0900ba0b3c683807300e2344c3f581071a2d01ce00f8cad015202ac0a5895902ce0c943588d191a1e12e407c8e73045d01c600f8cad00723e9c68a844700ab135c68b4053809e347c004801f195a0b240288efb019e342c08487311d221b9c0298d1308861b5a029c01f195a072c03140518592002400f8cad019a10c402886d71a261fac68b8663113e06b2028c01f195a0014054810501561de40a58e851e8e0522027c009003e32b401182d31a2e033c06d845708a6344c3808d14803f015400f8d1d001201c468f804f0ece092468682d300a2193c067404f82a2344c00f8d1d0012038468281651a1216bc02980c10186034407680ef048a343468b804f057610d403990db1079014e0a88d13003e34740b28d090b5e01c468f800901c2341402a807500a6343401182d3040a345c0678d15086a11641ca8d1b07aa38bc402405382a201c468f801f1a3a002402a8053019e11341088d1680a701c468f80e100a6341203ac01f1a3a01c468f800901c2341402a866100a2343433480751a2d01460388d1f00a205b6169830482cb01c41268d1e82a301c468f876d117501c6683801f1a3a05442d58d130b5a34242d4805100e203043e8822e80e3007c68e805102a216a42d58d130b5a01c46844159853a0bb2038c071205e0daa0a8c1511a2e0144711801f1a3a341c423825514b243cc52d415182a2344c00f8d1d06ea3434076866300a20a8c683825507390546028801f1a3a05440618449089e345c68a8159054610a482590f3108e2f3a0acc151003e34742248d170cc60564028823f205e34220acc0e11a0a115468d84491a2e1564028815914fa1b4c53a4159889e34542248d170186014400f8d1d0546211c214904b21e6298a0a8c01f1a3a054412d8151003e347400480ed1de608fc6844151803e347400481511a12092468680ed1de505460a88d1b0fee111400f8d1d0012038468282951a1a0b444814151803e3474004834901c234140a880b7038a07046878d030e4a21ca0a8c8bb003e3474004834900aa03b477d89031a160b4468787310e663a6c0fd80e11a0a0dc41408645113a07740f04051803e347400480e11a0a01541248d0d01da014406d8d170046347c0a884490fd60b44179847b1a1e1b1468d82ad0aca05920a8c2491a1a007c68e800901c234140a8890305a2159a0a8cd13046e09246868d0704c2342400f8d1d0012015402880db1a2e008c68f85ad21961cec3bd8093888e418c68a40518492343468382611a1207dc0768237003e347400480e11a0a015404989030862014405a86df05920b1c1608d171a3e343c685876d040a11644538d131a2a346c1ca855907aa1ddc3bc87ad1d0a086c18d85450a16225a028c01f1a3a00241248d0d0126240c21882611a1208dc0708d0500a2347c3b684591a26346c2d781c71079014600f8d1d001209246868093120610c41308d0900a2341c11b80e11a0a16b4865873502a23ad40e38d1b089623a422a8d1706de34620a8cd1d1a1216b431b807f1196345422785da8127092468682611a1208dc00f8d1d01c2341415b82d305a20b3468f8d0f1a1616b40e2889d087211144228d170426346a03ac44d019e014e16f87a8809f0aec21a85af11b61e3c75887351e95007e0708d05003e099c41a401f9176038468283e5003e345c06d80931a02070c02780ed02b2347c21c807100ea0544683802102f6014c689890d1a120c8416481752161014e00f8d17012634041e5805304660f8a0acc01f1a2e0384682876d040a344c1588d14803f05642f181331a3e024c68080e11a0a03bc0a882ad1a36111468381c3009e015406e8893003e05b41328d09064242c40de87351a1e221475a416d8bc604cc68f80931a02038468280ef02a201c4010890d0309007e44980dd0bc604cc68f80931a0203846828151055a346c22281c31a26087c00f80450842344433c83911a120f5413285a90f860c6c118409381c23414049816c843f178c0998d1f1a0e03bc038823704ca0f8a109c2ad02cb059468c4093849234341338f7901da0f9404982050426347c68d8451099e164c683409381c2341468a82b10126344a109c53b04923434070826707ca01cc22e82051a3e084c261839f0ae6243452b88311a11084e21b853b049234347bc8d1101da099c03980db08ba03846898391079a3ac43c784670c7e190403a864d02e215cc462420588a608120b6cd17071605660ac8d0c8127345422e82491a1a099c7bc80ed0852412c4878a5080e7038468285590ab6236468d405380e605c468080531d6222ec21a8f7901da22d46888d0706360e44119823b07a9014e03981711a020d040708d0505623454043805304960924686890301da22d481785a902da084c68740738682038468282b11a2a10d486a807500e6087c68680c10186007c01087791d620afc333822f0f5e1e3c04985a910ed087e21a8075218a01cc0608d11003e0e44434822e8423344c6848d070422347c43f891884230b8411c898283ab0b8468f84531a2a116468d839500fe) (ReplayFast.packedGroup 6 0x73c0328d0e80ab000c684801f195a008c12182bb086a037436b85af1a3a16a443f8d1f079608440fd80551a1e0b7c03080651a023da404180871a0634540e683951a3612fc2fd81e70c2a1d043c08281030e0faa032c1d11a3619cc7a440618006342403e8435003e32b401182bb0486037402cc04d1e6501560018d0903f610d400f8cad0046000c68482bb0486015410b873b1d221b9c28a80071f090156001831d1a11000e00182db1a1e013e1c28022804b01943a2841a80070164011801f195a000c68b8ea51a2a013c68982590049013e0018d1700b21124067802d001234742e38f7c804b000c68b8059004a346c225875b019e342c00481331a3e186400481331a3e112c011801f195a05e46834025887601fc0018d1700b2008c06e801f195a009468e81331a3e0afc027886d1029013e00f8cad000a04f40e981d11a1e340403081490dce204a012c3950046037400f8cad0012033c2268d1f0b56199442490310f961dec2fb86f110e1000e02c802305c2007c65680251a3a002412e80cf009e04e468983751a3e075422c8453046a346c68a831b027a000c6808053864a1e32001c32b0eb2000c039404f9a3a013c1ed8d12809f16a4218801f195a008c33480dd06ea347c22c84531a3634547768eb10ef61e3c37888db100a22b42a88d05029607ca012c023003e32b40128d13009e16a42e18d1f00a6096400f8cad10da0d2a029c6e70ee22302027c0251a26008c170801f195a341c01c824f06961bbc3a788cf009e08bc0ea90a2809f0094689802305c2341c00f8cad049e00e41a586ef0e9e233c68f80dd08161984028804f1a15014615c8158809f016401182e1003e32b445e875a804b008c06e801f195a171c0598d071a3600e41278437004a347c0ff82bf0cce08d402e831b027a34648068d1500fe1c2c06f40258b8e115c0274023803e32b468680231a3a01440298d17004a342416785c7020d009600f8cad048e341c0298d171a1a014402d8025003e32b402a86e71d2226c48658d0b1a3e115c77d4055803e32b401c834a80a73434028805b004a008c68e801f195a04cc34084491a3e3bec23d8d0b058a014c68481fb00aa08dc10c8d071d2200e4373911500e315c4682405580463474028844900a6342402d8efb1a1607ec34081331a3e009418282ff05a20a6c68780550e663a6c282827b1a2a340c8068d1f12a621e427c4055803e01c4656405384c60b3c2e390a280a3008c68e80510d02014c684826310b1014e68980231a3a014c028868100aa34540328d11072204cc68f88311081019620e847680ab344c01180510266347c2218d1d0d0200941ca83d50ee6210474d8237060a0bfc166829b1a1607ec282405180a6344c0118d1d003e32b468b80db00ca342c0428ef31a120154028406584ea019468a8d131a2e014c0118d1d00ea3424131910d02a63bcc31a88af1a3d01d6012801f195a3bb43bc8e8500e3091c39840659a2e01c40324051804a007c65682cd1df60c1402b82371a02341c190805080cb014c0438ef31a12344c01280651a3e01d42ab8d0a80eb10d400f8cad01b60b044b0407180a6021c7798d091a2e344c0118d1d003e32b402ac67700aa347a032c01f195a01561648247003e32b406d88fc80a7344c012802300a603340328d1c80a7347400f8cad046e098c6838d090072014c68f90cb0e763a443bd86e70696024c68b4053803e32b401c81331f46345a012c023003e32b40128d0900a608dc683803900aa344c2d98d1f0266345c1a586e70ee2237c2d98d1f05a6241a02ac0231a3a16a402a8d1720ae38a4806842c80ab007c65680231a3a014c6838039046e009468480550862115422784571a36345468f82c900e2344403f80db003e32b41a588150dce07443b88d0109a6132c2a184c3095e431c34d84090b3a0f02038c45d081e13541c9834b0c721b9c3b583e680ab007c65680531a0e00e40128d09046e16a41a586e71d22101468782d1009d014e0128d090b52008c68e80531a3e16cc689900d00aa345c82b8e29085901560118d1d00aa0b34032c67f060901762aa8f710695015606d80231a3a014c68f80251a1216cc68985a9201a345421f807f0592007c6568d0b03f6186402a8d11072e389c28386931a360a6c3188505047a1d0c68c90b701bd015630c845d087e00ec2078393014e0d5c2c88f3880a719dc0b6404f80b6033c01683dc804b16a40118d1d04c60b3c83980251a2e1a041598300804b16a40118d1d04c641cc68580251a3e0b3c85180531a26007c656910d02de346c22886331a2a186400f8cad1a0e098c1298a5c804b098c1504023803e32b400480250b5223340278d0900b2017468380531a2616ac68f802300a9014e167801f195a041c14f404f804a00242d685af1a3e344c1698616804b0094464802500b2015c429804e80a325f401c89a6809f009402c8d0900ae451c6804025803e32b412f804f1a3e00242f1801f195a014c0128d090bb60b240288efb019e342c08482d10e62343c74886e700ce16fc6809047039e0c8c4228292804b014c0278d1f0012007c65680051de610c40128d1300ea345c223844b0cf6345468d839520621dec37880ab1a0e00e403880650152052c0a440ab803e32b403f813d0dba02b4054407581b601c468340738ef6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c684800301a2079c3c780151a2e10dc2aa846108ce06bc46d904b0cce23cc68e40159a1a000c0798826800f34340078d090576007c6568243000e1b9c3b88e910046016410c801507a1008e00386e70ee21d6468a8d0d001e342415d801f195a000c068824311fa347c37887930e7a345c21a827d079a16a41c7821c800f007c6568d0d001e3424121800301a2001400388130291001e00f8cad1a1a003c68482430006034418d80071a3612fc01340078576007c65682430006110401181c71a0a3eb41a58339000e3e1439d40238006034400f8cad009a20f402c8d171e6600041a5400f9a1a003c00280530291003e686800301a2030405f80bd003e32b400281450046344c26184cb09a6133c68c8e732176346c11a86f5046e0f642e38d1f006a347422280370cca017400740238296343400180d1003e32b401186e711e1009611b806680471dc40a2814b1a1a008c68d8441004a0afc15c8d1f123a342a012c01f195a343412c873d000603040128d0f005e16a46fb823503ea341a017c4410ee20f4a012c4410ee2000c068801f195a01340e987b9044a02c2011c0030182007c00284c909a23c8c7398fad046a10d428b401190fa000a007cfad0301000e00880551a26000c22a8d1b03a234041ed800e80070154689805b003e32b401180031a12090c06e804f1a1e4104685802f0b521cc474886e7004a130c013c1631a31009600f8cad0046000c6848243004a345c02a8d1300b6013c68790411a1600bc2d487311d221b9c0138d11002234040e481d11a06346c04184c70976033c3748156805f013c6878011004a345c02a8d13003e32b401180031a12003c68081d11a36389c0ce400f804a345c00780551a26000c684802301ba007c65684c3099e346468d8555201a079c68a878f08c206bc8254011804a345c00780551a26016c01180031a120aec00f8cad048603740178d0b0022344401d8027102a1b9c03f800d1d22345410b844f20820c746874011805e342c04280251a2e003c02a8d1300b6008c0018d090576007c65680dd009a0e5c0088eb500fe34542279041019e343c16c818900aa344c03f8d15089e389a008c02f1a1602140128d1700aa344c02d802300220f7482080cf1a1e0b640c440118e6a007c656804d0046037400780031a120aec02a8d13089e345403f86fd0e2a090c066802f1a16013c68783811fae0c6c1a98361042e340c00880fd031500be0128d17001e015468980230006342415d801f195a090c06e804d00fa07ec44e90671d6a16a43a186eb004e34441cb900d1eea0f7468a8d1f019a186414083711d7a343a013c03b0695009600780551a26016c01180031a120aec00f8cad048603740268449004a04cc00480cf05b2342c03e80271d6a227437585a91f3a063a013c02500aa344c02d84490266002406782df004d009602a8d130892016c00f8cad0046000c684824301ba015c01390411a1600bc2d48e291a2200ec01287810dd61cd402f80611cf9009602a8d13089200bc2d483dd071e009468a8d1f00b6015c01390411a16186400783e708123cdc0398d1b038e01c2039c4cf0ad2437a032c1c31a0900be0128d151a3e0154689844900b6015c01390411a1618640018d0903f6003c01182bb003e32b412180050e621ccc39d8e9b0efe1d94140864906a6198423b840907d2140c0c3802e80af008c0018d09057603740128d1500fe007c656800f00aa344c22482430419009e68781cf03a621aa012c0551a2640342d48d1f004a343c02a8d13001e008c06e80031a120aec3a585bf1a01009602a8d130892016c00f8cad0046000c68482432082342c80685a9004a1cc46888e9100761b9c28a400f80aa344c0078d17004e01cc68f843f0e59003e0328d1b0046000c68482bb01ba007c656824300ae003c0cd8d0f00aa344c02d84390866347c68a80871c7901ce02a8d1300b6009c68f843f1a2a3a9421880230006342415d80dd003e32b41218057001e066c6879041012d009e0328d1b0046000c68482bb01ba007c656824300ae003c0cd8d0f00aa344c02d80271c79019601180031a120aec06e801f195a090c02b800f0336343c02a8d1300b610dc222843d1a2e347c68a82df1d49003e02b8d0108620154689805b0046007c65688451a3e019468d8437087a345c68a8ea5201a003c3288f1b1a09019602a84bb1a25015e02a8d1300b6007c656802300063424121800500ae052418d84cb099e346c21b8445087a345c68f8d150266009c75282d91a1639f474886e70a2a3e7401b8d1105e238a202bc0551a26016c00f8cad0046000c684824301ba052c2678d1b086e111421e8d171a3e345409980271d4a22b479282d90dce343c7b98d0a80ab015405b805680ab000c68480551a2e016401182bb003e32b412180dd0dad018618d8005029604d44cf40598b66019202bc05900ae01cc21d80611a2901ce02a8d170046000c68482bb003e32b412180dd107a0e0c032c5af0266347a030c0551a2e3a9402a8d170046000c68482bb003e32b412180dd11fa347c09982d90b5e342c398873b1d221dec37383d1000e145202cc0230006342400f813e80ab0f2c01180031a120aec00f8cad0486037443f8211086a347c36b85a90b5e347402a8d0b010a0b6406780571a020184411805880c3) (ReplayFast.packedGroup 6 0x42d2049c0e50241023e34b833280ff077c27d407d8c7e017203dc6a90d7d01d6115820280e70e143f4407189ea1372033c3c1078e012421540658f2a0fec067406398523f0c7878d6880c318ec250909880bf18cc31682d90cb901761d3866a802718fc009405b81e207ca02cc63f06be1e0c2db4057809612ac729812c80ab0db47f6405384161ef43a9808f0b2d01461838be2809f01247a7404d84f2273201dc10314d100e62a585730892137201bc53d114900ce31982b308a642fa017c03305220a5c16c8f66804f109c2cb402585160aca010c0310042049a011c0230222044c4e94023940a043c59e401f802e27ec0878b32802f044408989c8802b1a5c19840138bca15dc3f3401189062512007c4f11fe100364a982af0c6e361a005c9910a6e14cc62a4007897a27e462a4005a0a641548998c0c8007195432e84530c6500060038d0100261f340078d09001a001c680801f195a002c682814f0002000c06880051a0e00e40fc805f1a161b9c0fe8707002203ec4714013801e34240038d01003e32b40058d05029e000400180d1000a004c68680f7057e0ae415e8d1f1a16343c09981fd115a00443738ee11a05004e0078d090002001c68080030026342c0fc8d068027004c687800f1a1200340038d01003e32b40058d05029e000c068800503fa00444468d028027000c07a8d17001a001c680801f195a002c682814f000202e405a80d1059621b468f805f0dce20846f74011a0ba0254815400f8016000400282c70582343c685800f1a0606fc82e400f800e3404001800d003e32b40058d05029e0344477400d803e1f22005c003003e32b40788d0d1096000400180f11a1a0af468782b91a160afc68f82bb1a1202e405a801f195a002c001801f195a001c68080d103b1002e49d86e68003001c680800301a2007c6568001016e002c0068fac801734140078d0d0016000c1c485ed1a1d003e00080b7000e340400180d1003e32b407a8d17001b0034266400b8002002c68980b7000e340400180d10186030405e801f195a0c6c0078d09002210e42198d1f1a2a0e7c00980f11a0a053c39c82451365004e000831b001e342400884371a36002c68980b7000e340400180d1003e32b468682430e7212ec8234011800e3404001801f195a345c7d680f51a0a1f7c686400f800600342e58d16801b002c689801f195a10dc21c8d1b1a3e174c059400b800e3404001801f086a110c2208d171f5a347c00b8d1a8003007c6568501000e340400f8cad02aa001c680800b00ca002c00986ef0e9e1b9c39e80071a020724681800d002a342400080111a1a000c7d68d07001e342c0fe80ba801f000c068903300a218543308667206e347a005c00d0002003c0014001800e340400180d10182007c656807d00f602bc000800b1a16340c02f83610dce1c1c37c8136802b001c68088311a0e07dc00a86e71d220c8410b40159a0e007c656803910620052009c00301a2007c0338cac8023001c680800301e234140e1800f81a2007c656804d1ea500360038d010006034400f8cad1a1e003c68680f11a0a053c0068d0906463ddc683400d800e340400f8cad0006003c68680f11a0a053c0068d0f01a2341c01c80111012017c00588108023007c6568d070072000c0038d0101e234140a780f51a2e073c068804d046e219468588f70dd61f72007c01f195a212c00f8cad10da001c6808d0f039e007c656804d000603447548d071a1e007c65680071a02055400f8cad0016001c68081cf0006034418f8012801b343c0068d09001e341c00580010636001c68080111a1a008c3738707215d008e00f8cad049e005600180d100c5004e09b8e89111d00460038d010006007c65680f100263414113814f02ee094c415400f800e34040e7801f195a0c6c008870b1a19003600382150659001e001801f195a001c0788d0502c200bc00a8e910006001c06880c30182007c656802306361ac40128d09001e08dc17a8e7d1a1600341648d1f1cba1a6c48584cb1a2500360128d09002a3a44011831b001e08dc73e8d0b0006001c01386b1005e03c468280d1003e32b40268217001a1ee419781c10e2d003e0128d09003e32b4123800e805f000c4d78006801f00946848023028a0c6c00a8e910006001c0788d0501ea345c068801f195a0134007882b1cfa1bac6858027005e343c0e28901058e1dbc2d487b91a3e430421986291a2900be0a28003000e03c46828361036e0d6436881aa804f009468480151d22008c18d80031a0e449c2ae8d0e804b008c001800701e217d2011c0070006007c65680231a12004c3568024804700140a48003000e03c400f8023002a1dc4001800701e2341407a8d1701a2007c6568005086a417c3ac83d31a3e34542d485af1a3a241468582c107da071c1204025800a052400a87710006001c060801f195a004c2d48d070072009485d84cb1a2626bc1e940258006007c6568007002616a407a8d1701e208dc7d180238302130c68940158006001c0788d0501a2007c65680050dce005468480130d5a008c68c84b91ce6009c76789a50049009e001800701e2341400a856f1a11008e001801f195a1b9c06b8d06802b1b9c00f8cad048e003e001800701e23414068801f195a05840334007800e344c2678d1b0986346400f8cad1a1a)) (q (ReplayFast.packedGroup 6 0xe00180cd048d072e76686b913e21fe43fd81ca84b70db4692423f86a208fa02fc45900bd066e0cd868484b342b41fb805e834f069c31f821484af4034796862c82c7259c0b1896c84ab42642ef89a284a3064424883fd0a45010602087e284930e2c33740f3849e14bc07991790491093e7e4919a849b14bc5ee41e98fe60f246a187c1093100be2c5802f038d05fe169830280d701ac0f4817e849714bc49142498c7e323a001c291000508fe89f85370a52249203ec6a300f9071e1fa8632830f08fc0c340a789da071c1cb80a6848f42f402f4245881e10446af4243981a2f5c22f8bf8848325cc4b2845f12d508fe1fc80ce8343466473b41078342041a001c0030c5d086635884f5028a03ba0e5c1cb043227ba11ec23d0a7214ac4de423d937214b455b423b8476272429489c6847714dc2968b3284730e1433642378b2a1a342514225844a1b0c2948c6a81cf1bcc30480e6830b184c2d3411d824a04740c740e999b2061420a402381d2008c4c340ab815616d20fcc57d03f100ce019862e846b14cc6a840378a4e00da119c843124e077c50842318132251a117c2ef04d508b634d839b09520b8a112c6c31899087e5a7852f167108662968c0e83c3078429785371425078662785331401069e10c81a703c1086e10d89c70a6a271210dc5370a722c8a10ac2150435087610e8a050a66314a10ec52f0a6e285a10dcc190a72281210cc1a71401085e5128b350a6a2c9a0e4c98f03923132073c2f70c8e039c15a416789e2059a10ac5370a6a27da109c0770351084617a806b04e5073683981cc817702ec4e38533166901c60a2807082d7123c0714077868e05ac1088077019508163c382050c0108462f48b1a83ab07546138535189d08362f18fc2840b14ec28e41cd845e0b3c157416b82d60732101d0370a1107ae1a381ea80ef1b4c03b42018afe1232073c09701cd07ae1a8894e83b741cc274862e81cf3ea407386cc80ef01dc89c40e38d62038a0ebc88b03ae076c4cb40778d6607340f580770032051434f81cd0bc60d1c4e18b11163616842bf87b3163a0db4321899307dd07fe253869a83f707ec2d0407780ee44e20fdc69503f507f601a818f0d7505d62d383b502e907ee19983310c3e180a089c7ed0772044c2cf80ad8b0602b203bc1cd00ee13c40084077839a07ac0a286b3003200242f1807703f2167c1da83bd03f6187c0ff810483f707ec0e641f98b02035a03bc1cd03d61ac435980190012178c0fc83b5077a07f430f810d006a088c7f6848f03fe100c0fa820108b217ec2bf8076840300242f1868505f6066c17b845101c107fe8068e290be20bec17b80e083fb07340f581fb8bc6187c30d41f9905207320fac46f08d6033a0f5cc290399079e06181f083c314d44fa41dd868e2ce20ecc5270a5e31120eac52f0a6230520e6c13d039a179c0a741d386f2033a0b3c167095e12b41d980ac82cf121c0b380ad077612ca0e8c5890d32161c05684ae809f1094027842a839b073423441cb93260cd44fd40a7814e072a0e7c929095d073620b913883970f147bd40bb8a6e02ea0e4c98f0a6e28420e2cbd1075a2f7a0b0c159038a2792078c16101e22f220e3c4ed1ef507160ac853317b503be2a380ee838718ec0a841c1869a0d0c4a5415582aa28dc1a6894a837b0d0c58c40c1818207c20dbc0c303d506be0d78a36836306c419b834512bd06c6577833d129506be1058a2c835b2abc1058b1a83572c5c2988b10834b09bc7ab826a833f441c134419d855e0acc0738304824709bc13580451ead0416091810481fb048c07e41038246040a03bc12300ed003e091800e81bb048c06e40ad824602b2032c12300c9066e091886e8077048c01d418f82463f42069c12301a5062e09185e08313048c3aa418782461e520c2c1230d1d0606091848882f3048c10041758246158a0b7c12320b105b60918faa819f048c0674035824600d20b3c1231bf105961a28b1682c70eb44b241618a6e14d44f141598a6e14bc4f34157868a2c4a0aac345068624c20a9c7470f8237d42cb82750aea18ba0a8c6e304fe19b20a7c347163505361a18b1482930d1c588413f97ca09dc600413d868e2c6209cc345163904de09185c8826b0ecc256413386c20662098c5472129048e09188d3068e221a091ccdb11420cdc44341218aee17942ca404b809606c208dc53d0299044e1dc90f8822313dc354841e80ef1eac390403d80ee00f40d2819f1a41043e22783a4821337ec1b2410790aa18ec42b4105a1c2040e303856081fb1a6c2498491006903ee18885a481ef01ac0f480f681f30dc479d40f58d062d6a079d1791929035e06b8e3a81e314e429a89e481df122c26c40e587f60392074c023125a045c4ad40e58a921482055c0ab1dfa1d62070c42b2212109206fc94b162e1394589400f8906003c27880a9015a0e5c25640dd806a163484e40db9c3218b206cc699028e042a06bc50721c103467298310817f1ac47418ff8803f007c4bf811712a102ee29789ca817302e449e8345148d02e61a1834d12b502de2bf860b0b4101fe03f8a1503ae266205ac91b16b502ce25f8f8f026102be05783470ebd02c68c28b18815f26841a28b5c815b046c0918034811b164404640ab8876333a054c4f11285029e241892a812f03a421140958d62) (ReplayFast.packedGroup 6 0x1644009811901ae13dc0b3808f01d201843cc91b51805018629780a903c2323c050806108ba2632074c4f70b22059c074879912ba3292074c17d0439035e2c884f702ce04d4074852f0a52035c3dd87bd1bfa1f941148adb18da21d4245818b01e504d609a895d16c20aac57341358a5e14a456f8c9116a631c445f909709161a8c3dd853b031637f407986c681d316448da80e902ce13840d6813481d346d40d68e4281af04842cd821f04162b6a009c6d500a204240c48be3031a004c62780a98242012e3dd87bd1bfa1f9411440138292004c8da8bde8027029c27b8031002611740b086bd19b2105407490972222012a009c18d002601840ec8c5f0916062a047c145014e13dc06a80d70316023c08182630151062e0a280d706120ec4806805e81af162c06b414997c606340a48b35189e2b0c10582e906ed0526589818d02921f043f9818b031b17945ef418b82921eec6fe818b0aa646945ef418b802609b45634149824205220c4c1190da905c62ed8f07022905ae1e4831703d10146084816b02e2014408c81c50bca1d840c3c7f3100e05fe3718dfd045105f627b810d01aa098c13282b5122e06d441c417182d6164408481190ec213dc0b381711c861fcc36d91b50f821e5c2ca868d17be128c18b8b1a82e3257460241198a1e1814113811904dd05ae2c8810900d604fc1e084730486105c30680051bd9059e2f180d50009052645f8ac6826b1fcc3e081e90b3215dc5ef410b85060dfa073c591000a039a084c41720e1039e60387f30f82406c0738ab2819f033c4ae8ae881cf082c59040cf855625745b1406b834644e4234814900d6033c10c841702161b4c07340cf80d6052403b810880d704d40a284f500d6079401c80cf0446043209ac149025201dc09a8d2a82930524838816702a708ac08641499cd200ca0a0c63702a504d63fc834716262c5c29787da826309bc1398223060638c44ab40f7844e069205fc0bf06fd03ae075817c81cf032c052814e813311b404c82f501ed019603280e7031504260848130825f088c117411f882e057a08cc17110a5043e0848ecc814b18fc4c483850149042e1a3823a82130d1c05d41018142407c08081ba805f094401740ef826e042479780ee80bf017c31640a38db6028c441410182021d72084cf670c5e0a3c01a409d823e0272077c0ef031101c60388d7a81df0a3c1b140a9813e0ad2019c347000600cc58c40a784420432019c033029101c61898882806701c4019913900e206a403b8131125e14ec02a8eb680e306a405381a900e2076c03b86db0f7e02a407784171fda0db405286d3034103be3598579130a20ba054c1eb130a32a2038c1a9014e06a40ed834701de01dc69784e1028a3fb41b680a51d6e18dc29d830900e238ec087862c814f000c89c80a7015103be03b80ee81e3082c44140ef9a5e139c58940ed80d204ba073c02d030d00c6018816a80eb162403a40e38b16071a06dc4870269018e30480628007000c3798468804b30a42ff80e3044e224413780ed02fd000e89c80251cd2000a012d13901b600940d481a70251036e89c821301ce1a7c06d40e7804a069c0d440258752000c0d4821301ce04a406d86a103aa00940ee40e78d620e6c7bf82e3009206fc0f2913881b73b341a38216815b06740e64015831a04640a08dff0215000e89c8003002a06a2019c3471749007e34d80ad095d0056278826a800706a400a86b30006007c10980f1025206a43598033227100963ed87f910021ae200fc2f901ce036a00ac6b301de18741d48003004a06a410982010daa065400a801f047e07ac270869f0d721b9400b40ef83521acc17c87d301b7186c1ac4025804a1872019c2390b4a168406881090c21007e30e857f004a080400a8195048e06dc2a58573089a036a00bc4a52206005c00f8924802b15fc30e81450d6213d40778033050e095c1d8837f0029000e89c8213000627cc098cd2f02531acc22d400382520db400181a904261b4c35881450262072c0ed81a10d6a34920e5c69f039504a60d482130d6604a40d389f308b634ba0edc3470435069e11c85a4825306a410980d1127e394c09489f3028a005413084e11a5d04a6729893f01a206a40a284f5002a0982066c14509ea05f2001c0cd0006084c35989f309c634ba066c0030c3a15fc7e181a9127e03343e981450d62043434e8265048e079c11640cd8afe076c0864003800609ec13b81290fa606a41bc861d127e15fc12b898b04261a740818247008a030c2a58303019a09a48bf40cd9a561ffc3718d2f042a069c066427b8c3a24fc2bf8e5b0da618cc4c0854c84ef18740688fc3035209dc084c10d09ea099448b40038afe1874359827b06b21f4c0848e53127e000c0cac1950e9104260d4857f0d621a74084869a84f73fb40d440f18d3e03c476642778d663f0c3698610823b1a6408e84b084d7120c49780a90a0e0edc2564269864a09a20fdc61103f505de0a2817681c717fc475402189063fc40e7802101c6049a116c22d02ed099e13982e7008a169a130c14502fa0ec4022858e8473051427a81f8814b1a7c6924025814a012401240eb854603ac0bd42298c7e08e482d419da0e608a40ce425f810202f415440fd831e03f2048c085010202f4062809084bb05443f9423d875a2572066c8750479))) (q (q (ReplayFast.packedGroup 6 0x28e2050c937068a28f2016c6ab00161644016809d801a14bc00584ef0382022604e8a3a80a700ac48f8345135500b630786be801b1b3c01686ab0016164427b86bf0c1e009c0a9800c804f002c046400d8d5600b427b86bf004e00340338027005a13dc35586bf001a1644005860f0bc6014c1a182eb0d821fcc33880890ed2070c2ad838d163a0dc40508b0281131fcc044867103860ea422e89eb163a10bc2c2809f0205014e013802d00a613dc35586bf00e20032050c585014100362c8800b0c1e178c0068a5e814304342e18fc4801b002c51b86c10fe61d8c37181c314ba003413a828b01f2293a04ec3451269023e1a6894e8113350c3468d40804f00b401380530d9e002c35584f70d7e027404780730111027600585e3013a0d0c5438b1f11361fcc33e81411639027617f809d14a628dc721849b014502766d78a2d05d2297a047c06514ad023652b808986862c5a039c52f00e30d0c589406786862c7a032c52f14a50186025901a80a700b4355800b0b2213f435f86cf009e183a013c00b004d013e2418723001d011e27e81d1090a2d62021c533049500de1a68343128100b60e0800b12620d1451b402b869a0d0c4904027835e081c1048a868017002c01380930da2009c062871f00560dfc08a402b8d9e002c0138029003602f40f99075024e16440638087010200b40158d9508f600dc1e38837085209140324037804e031c2dc854f008d00561138015008609ba013c027006e013c02986cf00ce0234039818700c1019e01386cf006e013c029800b12de03cc4b940558fca206411440538da21b3c005850f09c213bc029808d00ce04e431d84c507be059440687b700aa288c2af868902b641e202ac53b0a7a3e4404440538b2225cc4b3896b12e2252c3ed863b02d61f9426283a902c60f7c212845d0492410a027c027006e013c368800b00e2014c033852f02c9014e36886ab0d9e002c2c884ef0906207c0b38021039e0ea40178055078a177c1cb87bb212237f429d91a5011e14c4029402f805e0884836832f02d201e42ae8ed5033d01c602786d100e2002c04e40718da21b3c005859109de120c40f8167075209543dd8dfd0f9e01c44b8820512dd013e36886ab0d9e1644113850f0c0a13bc0278413098605c204ec9670a5e25aa027c227022a214c1bc84c30bb6080c44c8fd91f26013c4124099868a02ea039c5e500c1014e1a28b2e806f009c36786d1001601cc04c805f00ce023403085e500a6019431f86a3068a012c06f8b17024214bc0ef83a9211e00dc22e8e550111026604c8026812b0d1459e4073804e1b3c368800b0132017c4b7806712e61794351863f12d614bc039405f89de120c01884ad039e037409b8095072e017c8484099844e143c30285850bb21772047c34516a502361a28b1e81130d1458a407192d2149c4b5406782ae259a032c05d162101861a28b1a80bb0d144b2405580ba14c402a405d8d222d3a02acb2b068a25ea029c53504790146391802f81b606041dd81250965009e005815e802b03fc209400b80161b44013400b8016031c06280bd00d6005401384f701a61192013c00b00d6235a00ac51311ad002e00586d300161b4420b8591000a014400a810900d62f940178027013201541458fbf01c60de40e9817907e2019c212402f97ca017429b853513da2f5c0f280a10e5d005600586d3082e014400581090da201ac00a80e6804f164409f8026802b01ac3688be50b220014029853717ae01744f681e5011a02740178191002a0394077405d97ca14a45f740558fe630340e18c0a80a714d41d680ce80a3002c3698050804f1644002802680a3105c00586d100d601445908ba9180e30341b8830b0d4615dc31f81b31a4a20643de87ef092e0482013c95d004e2d8a028c00b0da2042403040279c861b6c18b87bf0f2e08da009c3a710e9002e00980270d9e0424035859100a20bdc0058b2117f2014c02a813e80a701ac00986cf082e301c3518bf916420424028800b05ee009c0298055828627b408b86c10e4e2f0480240538aee01ac59080a717ae08f43f985e30f8216641898211025e09cc4ee8d7b00d212040328bee80a3004c3678417004e0514084814b00d6164418d8051180e15dc029813f07560ebc59088d111aa2fe455986a304161b0436d87570f2e0c5418c8895061e0c340868fed0db2088c0fa836d0e123ae409d85551ad9014e03586cf180e15dc5908ab304163b8a005c6cf0dfe050c00540518a5e2fe2013c10900261b3c030401380260ea402881090b22062405484f702ce01c40138053011e44f402e818702b2336422e805480bb2fcc601852f04b9014e1d4805d0a5e12745f98b171556014c174862080bb1fcc40386e31bfa08a43718747155e06b46f282e908ba078a013c4f70b22059c1d48027011e093c5ef805d0fe605445f0405d80aa117466c8160804f0ea45ef857700aa11742178b13154e022410582e9004d015631f86a300aa0172038c0a909ee16440c4816700a2102406b8c0517ee2c7c2bb852f0d4603c40478c0903421fcc03884c50f8e120405540f181e22ac2079c7f3100e17940bf40e98c7e423a06bc10917c502a60c48109015101c62bb8070815301ac2c88c0d000a01845fc8c070a5e061a039c7f300e63492030c06b17c9004e08486d500a2) (ReplayFast.packedGroup 6 0x182400182b50b02025c02985f1001d004600580050d9e02c2006c0050d9e004400c800c8023001c00282f7001a1bcc0dc86470c120ad42c0858313ba027c04b85f1006a003e342884d08b2018a006c027000b00443688005001a057c27a814503ca07e401085a0800b0044002800d0de6003c89c400d801a0042002c011000a1bcc00a800f89ea029c0074015803e0042002c0110da2002c05a80af143e086420b8c79193a14b4002818680231f5c008801502221b5200ac0070022005436a86f30d62182c8d980b70b421afc1d4858109c213bc02b83c304ce012417a87a7003a27cc00b80512085005e4f98241002e008c1e48094802f27ac22f805c802b1b54003801104621ac430591b3005e1afc0ba83a9077a13840a380411ff201bc0e981f3215a0404095918902ba04cc00e84950db61b043cb8017046a248a008c03300ca001c008817d0029008641c826502190056289907109ee00c2008c00b000e03d401e80430022008401c8285006e005401d85ee802b181407b8015013606fc02d82b4807714c431f86a302e60e1c6924039801603d424184ef103e073c28783c5072e059c2f790910c7e1a8c29d847c8043002c01e823302e6138401b850f00420a12019c6d5000e00bc01684f70a2605f4018c031006603040f3816f02da0ad2019c145107203b40bd402f8d62120c277881f054a143c01881cf20e2017c0178126804f1b3c03240258d460162008c45f179d003600586d10161001e0058007001a1acc01384f5028a00cc02782390006019c0088031004a169400c803a8067001c01380a7028a13d420b8039008e00cc0064047800e009c20b84f50062011c11c804c808f011c0064067985205140c290e3077a043411585c7020900ee18880ea804b05140fd400d801a001c36885a2801b0034012803a801f08e4018800e8077001c0068027014e13d40a282390062003c01cc1e5107205ec01c806908ca041401d83a0801f003c0a284f501f603340348035020a0e5c2d2404d814e003c27a804d122e20e40f280fa809b01a401a83b50b49009e003801f8da2057a006c00b000e1b446004007800e00342d14007803e001c1a38b16803f001c0268027185201dc006801902be053c00f86a10252043a013c007068e019c297800d004e057c8388b1280cf001c1a380270196029458d404d800e011e005813c800f00345fc800700ce1f4c614800d0032301c60589ed02be1a8c3218533003e288c02382a6800f00345908007004f003408f4007801a30345598065180e18fc35180271816001c5d4807902be27b47f6853304b5001e2bd86a30c7e0c2c0268279211a1f546968183103a001c36586c6804f08342bf806b0a5e009c5f2406b980e1a8c606863f144603a429e824304b22fba033c00d00cb002c60040538c12187c06481fc809f0d3c1b34047808e0064304861f0d62013c0868fed0446014c41d819301fa01a4323826701a20bec0f8817680a742b40fa85fb0335013e020804f028a1824034827106fe1ed2027c6090c3e1ac407e40478afe1a72013c57f2139007e0279070800f14c429380070c4630941dc811d21390036013808d001a1b3c0338a5e801b009c00686ab008e014c293852f00ca01c427e801f029901963558a5314aa13f400f4053801a009c02385fd0d56014c1a18b1b0bd6061a029c0530bc60d72029c18714b5011e013800b008b06f452c401f890a403c1db801e804f003408886cf001a002c28984f702ce41c40228c8b15b2321c351863f030e004c0e4802704490116006851320e2002c126800b001a13dc28986cf02ce2ffc0c38bfa804f0db41b890e7176d00360aa86cf001a1aac016860b004e02dc03c80410b42063c2d3817507c201140984041828e02fc7fc40278d56182c35f8027023a0efc1dc8057008204c2021c979068a2ca2006c02d0bfa003400ec16512d500360aa802d008e1aac30585a10afe1a643d1878901aa13bc021812b09c207bc028857f0b021a640068193031e169c0ba8123008a0c940ae8241208500360cb91bb003a410c6ba845d0a76137c1ee8e4f018601bc070800c808f00b430580d509de010c02380b700a301fc3ed881903ae1a8c32183870d91011e016860b01aa13bc02184e10d56011c05990950a7635d2023c02d0c16035427784e10b42010c8218d75033204ac06c81750235010e04c8042804f182c06a80270b3d00f65a68345132900b6005802d163100de272896c805b0d144b6402189de0082013c6ab03fd00360ae8240801700340358b210686002c006806b14c1003600680270057031438f879a804f1b44013800b001a02f400d806d010200a4041802d025a07cc12f802b007a094c461402d804e0034063800b0b2216e401686cf0a9e031405e80870102021404880b9060a00dc42d883f05ca1bdc2858db0804f00340058861068a20b2006c6d1004e1b3c006402d81460282006c00d0a5e00b4038800d00160192016c6ab00a21afc005800d005a16440298e69001a002c2c88343008e1e72029c5330a4e39a44d68047808e183a028c00d001600b427e807300c900b6006852f0a66149c298800b005a02740298089014602ac028808e81470d0c05440898142028c0448051890a0142055c3430155023e1a1808e81570d344a640a9869a2542051c933068a)) (q (ReplayFast.packedGroup 3 0x2bbc19f8b21067628dc30581b111121544002852f0356044c589400580022bbc19d8a370de6106458d400380022dd419b8b1e8003000401580028003000c01680930bfa0554001802d1316031404986cf018e1964014801b0c161b444b18127054a002405e8081010607b441b8d55000235ac0838d448007000c00286cf0b450016003800b000a1abc115800d00e900160058007000a187c00186110d5602b4484800d865e0a24085400b800a00343578003001e000c00584f70b45003e4bb85a2801b002c001861a8017000c0aa400580160114001c0050d9e000c00c801080070034003800505ee004437981b90c8e) (q (ReplayFast.packedGroup 2 0x1542ef818706260ea43f7847f092e022c5b6400580022bbc19d833f146e2c841b986a5000a2c6400485e30c0a2c6c31f90ed0aee13cc03e804b0bbe004c40d8025007e1f140fb820f21a21cac1c884350ee20f32004c00115de0cfc5908007836213dc03d400580022bbc19f8b21000a1b4458b40058002) (ReplayFast.packedGroup 1 0xc00081a900162c82001c6cf00060004002800b0012001a005c00107e5002600285e3000206c419b83431496182c3028b7116e61a8c2bb80610096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31800 : (runProg 6 (evenMask 217) (s31800,get4 s31800 0) p31800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h54 h58 h63 h64 h79 h82 h89 h94 h100 h107 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u90 := (R (R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94) u122 122)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31800 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5016,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,(R (R Z5696 u36 36) u100 100),Z1920,Z1920⟩,Z2697⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4248,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z5188,Z1049,Z1049⟩,⟨(R u57 Z2089 57),Z5832,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2923⟩,⟨⟨(R u65 Z418 65),Z4658,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1231,(R Z5325 u90 90),Z1231,Z1231⟩,⟨(R Z2294 u100 100),Z6884,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3386⟩,⟨⟨(R Z598 u92 92),Z4861,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z5469,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2541 121),Z7364,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z945,Z5047,Z945,Z945⟩,⟨Z1957,Z5727,Z1957,Z1957⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨Z293,(R (R Z4322 u36 36) u100 100),Z293,Z293⟩,⟨Z1082,Z5220,Z1082,Z1082⟩,⟨(R Z2159 u58 58),Z5858,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨Z479,(R Z4735 u90 90),Z479,Z479⟩,⟨(R u28 Z1349 28),(R (R (R Z5361 u36 36) u90 90) u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6918 u82 82),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3454⟩,⟨⟨Z654,Z4892,Z654,Z654⟩,⟨(R u65 Z1700 65),Z5506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2608 u82 82) u118 118) u122 122),Z7487,(R (R (R Z2608 u82 82) u118 118) u122 122),(R (R (R Z2608 u82 82) u118 118) u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4068,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z975 28),(R Z5082 u90 90),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1995 7),Z5761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 Z321 71),(R (R Z4476 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5269,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2223 107),Z6748,(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z522,(R Z4768 u90 90),Z522,Z522⟩,⟨(R u28 Z1403 28),(R Z5390 u90 90),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u63 Z2411 63),Z7056,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3521⟩,⟨⟨(R u7 Z707 7),(R Z4937 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1759 u100 100),Z5574,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2645,Z7577,Z2645,Z2645⟩,Z3780⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4128 u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1002,(R (R Z5136 u36 36) u100 100),Z1002,Z1002⟩,⟨(R Z2052 u36 36),Z5780,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2878⟩,⟨⟨(R u7 Z344 7),Z4566,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨Z2242,Z6815,Z2242,Z2242⟩,Z3328⟩,⟨⟨(R u28 Z563 28),Z4806,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1487,(R Z5409 u90 90),Z1487,Z1487⟩,⟨(R Z2478 u64 64),Z7147,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3595⟩,⟨⟨Z780,Z4976,Z780,Z780⟩,⟨Z1879,(R (R Z5668 u36 36) u100 100),Z1879,Z1879⟩,⟨Z2665,Z7702,Z2665,Z2665⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3874,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z879,Z5029,Z879,Z879⟩,⟨Z1924,(R (R Z5702 u36 36) u100 100),Z1924,Z1924⟩,Z2705⟩,⟨⟨Z247,(R (R (R Z4268 u36 36) u90 90) u100 100),Z247,Z247⟩,⟨Z1054,(R Z5197 u90 90),Z1054,Z1054⟩,⟨(R u121 Z2119 121),Z5839,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z431 65),Z4666,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z5334 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2304,Z6888,Z2304,Z2304⟩,Z3424⟩,⟨⟨Z621,Z4866,Z621,Z621⟩,⟨(R u32 Z1614 32),Z5484,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 Z2548 121),Z7387,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3978,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z954,Z5052,Z954,Z954⟩,⟨(R Z1973 u118 118),Z5734,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2761⟩,⟨⟨(R u7 Z304 7),Z4342,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5250 u36 36) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2171,Z5866,Z2171,Z2171⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z488,Z4746,Z488,Z488⟩,⟨Z1386,(R Z5367 u90 90),Z1386,Z1386⟩,⟨(R u62 Z2354 62),(R Z6932 u82 82),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3469⟩,⟨⟨(R Z676 u30 30),Z4901,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1712,(R (R Z5530 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2613,(R Z7508 u82 82),Z2613,Z2613⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z979 28),(R Z5086 u90 90),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2010 71),Z5765,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2848⟩,⟨⟨(R u71 Z328 71),(R (R Z4494 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5273,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2228 107),Z6758,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z540 u79 79),(R Z4784 u90 90),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u28 Z1409 28),(R Z5394 u90 90),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2429,Z7070,Z2429,Z2429⟩,Z3534⟩,⟨⟨(R u7 Z716 7),(R Z4944 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u100 100),(R (R Z5653 u36 36) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2651,Z7613,Z2651,Z2651⟩,Z3795⟩⟩,⟨⟨⟨Z181,Z4176,Z181,Z181⟩,⟨(R (R Z1017 u82 82) u92 92),Z5151,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,⟨Z2058,Z5786,Z2058,Z2058⟩,Z2897⟩,⟨⟨(R u71 Z364 71),Z4582,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u32 Z1197 32),Z5305,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2261,Z6822,Z2261,Z2261⟩,Z3352⟩,⟨⟨Z573,(R (R Z4841 u36 36) u100 100),Z573,Z573⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z5415 u90 90),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2489,Z7167,Z2489,Z2489⟩,Z3619⟩,⟨⟨Z802,(R (R Z4996 u36 36) u100 100),Z802,Z802⟩,⟨Z1895,(R (R Z5681 u36 36) u100 100),Z1895,Z1895⟩,⟨Z2671,Z7795,Z2671,Z2671⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,Z5036,Z887,Z887⟩,⟨Z1937,Z5710,Z1937,Z1937⟩,(R Z2717 u100 100)⟩,⟨⟨Z269,(R Z4286 u90 90),Z269,Z269⟩,⟨Z1070,(R Z5202 u90 90),Z1070,Z1070⟩,⟨(R u121 Z2126 121),Z5844,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z453,Z4700,Z453,Z453⟩,⟨(R u57 Z1248 57),(R (R (R Z5352 u36 36) u90 90) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2318 u61 61),Z6893,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3430⟩,⟨⟨Z635,Z4880,Z635,Z635⟩,⟨(R u1 Z1663 1),Z5492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z7421,Z2560,Z2560⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3988 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,Z5066,Z967,Z967⟩,⟨Z1977,Z5740,Z1977,Z1977⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u7 Z309 7),Z4364,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5255 u36 36) u100 100),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6715,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z492 u90 90),(R (R Z4756 u36 36) u100 100),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5371 u90 90),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u62 Z2362 62),(R Z6953 u82 82),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3498⟩,⟨⟨Z680,Z4915,Z680,Z680⟩,⟨(R Z1735 u36 36),Z5548,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2630,(R Z7519 u82 82),Z2630,Z2630⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4098,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,(R (R Z5127 u36 36) u100 100),Z983,Z983⟩,⟨(R u71 Z2018 71),Z5770,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2858⟩,⟨⟨Z334,(R (R Z4505 u36 36) u100 100),Z334,Z334⟩,⟨(R u71 Z1163 71),Z5286,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2234 107),Z6766,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u28 Z552 28),(R Z4791 u90 90),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5399 u90 90),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2454,Z7078,Z2454,Z2454⟩,Z3551⟩,⟨⟨(R u7 Z723 7),(R Z4948 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R Z5658 u36 36) u100 100),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2657,Z7636,Z2657,Z2657⟩,Z3803⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4208 u36 36) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1021 u92 92),Z5168,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2076,Z5820,Z2076,Z2076⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4632,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,(R Z5316 u90 90),Z1212,Z1212⟩,⟨(R u107 Z2272 107),Z6833,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3359⟩,⟨⟨Z581,(R (R Z4845 u36 36) u100 100),Z581,Z581⟩,⟨(R u63 (R u32 Z1557 32) 63),(R (R Z5448 u36 36) u100 100),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u128 Z2500 128),Z7295,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3642⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5004,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1900,(R (R Z5687 u36 36) u100 100),Z1900,Z1900⟩,⟨Z2681,Z7822,Z2681,Z2681⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,Z5040,Z940,Z940⟩,⟨(R Z1949 u54 54),Z5714,(R Z1949 u54 54),(R Z1949 u54 54)⟩,Z2735⟩,⟨⟨Z289,(R Z4302 u90 90),Z289,Z289⟩,⟨Z1075,(R Z5206 u90 90),Z1075,Z1075⟩,⟨Z2145,Z5850,Z2145,Z2145⟩,(R u121 Z2961 121)⟩,⟨⟨Z467,Z4716,Z467,Z467⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5357 u36 36) u90 90) u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2336,Z6897,Z2336,Z2336⟩,Z3446⟩,⟨⟨(R Z649 u79 79),Z4885,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u65 Z1692 65),Z5499,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7460,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4044,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z5077 u90 90),Z971,Z971⟩,⟨(R u7 Z1987 7),Z5745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2826⟩,⟨⟨(R u7 Z316 7),Z4408,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5261,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2219 107),Z6731,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z515 u43 43),Z4761,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u28 Z1398 28),(R Z5377 u90 90),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u62 Z2368 62),Z6981,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3505⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4926,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1755,Z5567,Z1755,Z1755⟩,⟨Z2640,(R Z7557 u82 82),Z2640,Z2640⟩,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z5132 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2023 71),Z5775,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2874⟩,⟨⟨(R u7 Z340 7),Z4532,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),Z5292,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2238 107),(R Z6779 u82 82),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3319⟩,⟨⟨(R u28 Z556 28),(R Z4795 u90 90),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5404 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,(R Z7084 u82 82),Z2463,Z2463⟩,Z3589⟩,⟨⟨Z771,Z4964,Z771,Z771⟩,⟨(R u107 Z1805 107),(R (R Z5664 u36 36) u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2661,Z7668,Z2661,Z2661⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4232,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5176,Z1032,Z1032⟩,⟨Z2080,Z5826,Z2080,Z2080⟩,(R u128 Z2913 128)⟩,⟨⟨Z387,Z4650,Z387,Z387⟩,⟨Z1224,(R Z5321 u90 90),Z1224,Z1224⟩,⟨Z2280,Z6866,Z2280,Z2280⟩,Z3378⟩,⟨⟨Z594,Z4853,Z594,Z594⟩,⟨Z1590,Z5457,Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z7325,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩,⟨⟨(R u1 Z817 1),Z5010,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1908,(R (R Z5691 u36 36) u100 100),Z1908,Z1908⟩,(R Z2692 u36 36),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z859 u82 82) u89 89),Z5017,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1921,(R (R Z5698 u36 36) u100 100),Z1921,Z1921⟩,Z2699⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4254 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1050,Z5190,Z1050,Z1050⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5833,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u128 Z2924 128)⟩,⟨⟨(R u65 Z422 65),Z4660,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u96 96),(R (R (R Z5328 u36 36) u90 90) u100 100),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2295,Z6885,Z2295,Z2295⟩,Z3388⟩,⟨⟨Z599,Z4862,Z599,Z599⟩,⟨(R (R Z1605 u79 79) u127 127),Z5471,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u121 Z2542 121),Z7366,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z3927 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z5048,Z948,Z948⟩,⟨Z1963,Z5728,Z1963,Z1963⟩,(R Z2745 u61 61)⟩,⟨⟨Z294,(R (R Z4324 u36 36) u100 100),Z294,Z294⟩,⟨Z1088,Z5233,Z1088,Z1088⟩,⟨(R Z2161 u58 58),Z5860,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z481,Z4741,Z481,Z481⟩,⟨Z1358,(R Z5363 u90 90),Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),Z6920,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3455⟩,⟨⟨Z657,Z4894,Z657,Z657⟩,⟨(R u65 Z1701 65),(R (R Z5522 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2610 u82 82) u122 122),(R Z7503 u82 82),(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4074 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z976,(R Z5083 u90 90),Z976,Z976⟩,⟨(R u7 Z1996 7),Z5762,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u63 Z2836 63)⟩,⟨⟨(R u71 Z322 71),(R (R Z4486 u36 36) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z5270,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2224 107),Z6749,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u107 Z523 107),Z4777,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5391 u90 90),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u63 Z2417 63),Z7059,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3524⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4940 u36 36) u90 90) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),Z5575,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2646,Z7581,Z2646,Z2646⟩,Z3783⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4136,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1003,Z5142,Z1003,Z1003⟩,⟨(R Z2053 u36 36),Z5781,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2884⟩,⟨⟨(R u71 Z361 71),Z4570,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1193 32),Z5299,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2254,Z6817,Z2254,Z2254⟩,Z3335⟩,⟨⟨Z564,Z4811,Z564,Z564⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5410 u90 90),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R Z2480 u64 64),Z7158,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3596⟩,⟨⟨Z795,(R (R Z4991 u36 36) u100 100),Z795,Z795⟩,⟨Z1888,(R (R Z5669 u36 36) u100 100),Z1888,Z1888⟩,⟨Z2666,Z7731,Z2666,Z2666⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5030,Z882,Z882⟩,⟨Z1925,(R (R Z5703 u36 36) u100 100),Z1925,Z1925⟩,Z2707⟩,⟨⟨Z265,(R Z4269 u90 90),Z265,Z265⟩,⟨Z1058,(R Z5198 u90 90),Z1058,Z1058⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5840,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z436 u89 89),Z4680,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u57 Z1242 57),(R Z5336 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z6889,Z2310,Z2310⟩,Z3425⟩,⟨⟨Z625,Z4876,Z625,Z625⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5486,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u121 Z2550 121),Z7396,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3979,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,Z5054,Z958,Z958⟩,⟨(R (R Z1974 u110 110) u118 118),Z5735,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2764⟩,⟨⟨(R u7 Z305 7),Z4344,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,(R (R Z5251 u36 36) u100 100),Z1105,Z1105⟩,⟨Z2177,Z5869,Z2177,Z2177⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z489 u90 90),Z4747,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1387,(R Z5368 u90 90),Z1387,Z1387⟩,⟨(R u62 Z2356 62),Z6934,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3488⟩,⟨⟨(R Z677 u30 30),(R Z4905 u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1720,Z5544,Z1720,Z1720⟩,⟨Z2619,(R Z7513 u82 82),Z2619,Z2619⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R (R Z5090 u36 36) u100 100),Z980,Z980⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2852⟩,⟨⟨(R u71 Z329 71),(R (R Z4495 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),Z5274,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2230 107),Z6760,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z546,(R (R (R Z4787 u36 36) u90 90) u100 100),Z546,Z546⟩,⟨(R u28 Z1410 28),(R Z5395 u90 90),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u107 Z2432 107),Z7071,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3545⟩,⟨⟨(R u7 Z719 7),(R Z4945 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R Z5655 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2652,Z7617,Z2652,Z2652⟩,Z3799⟩⟩,⟨⟨⟨Z184,Z4184,Z184,Z184⟩,⟨(R (R Z1018 u82 82) u92 92),Z5153,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,⟨Z2059,Z5817,Z2059,Z2059⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4584,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1200 32),Z5308,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6823,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3353⟩,⟨⟨Z576,(R (R Z4842 u36 36) u100 100),Z576,Z576⟩,⟨(R (R Z1499 u89 89) u125 125),Z5429,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u128 Z2497 128),Z7172,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3620⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z4998 u36 36) u100 100),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1897,(R (R Z5683 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2673,Z7809,Z2673,Z2673⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z888,Z5037,Z888,Z888⟩,⟨Z1942,Z5711,Z1942,Z1942⟩,(R Z2718 u100 100)⟩,⟨⟨Z270,(R Z4290 u90 90),Z270,Z270⟩,⟨Z1072,(R Z5203 u90 90),Z1072,Z1072⟩,⟨(R u121 Z2128 121),Z5845,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z456,Z4704,Z456,Z456⟩,⟨(R u28 Z1290 28),(R (R (R Z5353 u36 36) u90 90) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2319 u61 61),Z6894,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3441⟩,⟨⟨Z644,Z4881,Z644,Z644⟩,⟨(R u1 Z1666 1),Z5495,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z7441,Z2576,Z2576⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4002 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z968,Z5067,Z968,Z968⟩,⟨(R u7 Z1981 7),Z5741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u7 Z312 7),Z4392,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z5256 u36 36) u100 100),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6716,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3071⟩,⟨⟨Z493,Z4757,Z493,Z493⟩,⟨(R (R Z1391 u89 89) u92 92),(R Z5374 u90 90),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u62 Z2364 62),Z6964,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3500⟩,⟨⟨Z683,Z4918,Z683,Z683⟩,⟨Z1743,Z5562,Z1743,Z1743⟩,⟨Z2632,(R Z7521 u82 82),Z2632,Z2632⟩,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4106,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5128 u36 36) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2019 71),Z5771,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2863⟩,⟨⟨(R u7 Z337 7),(R (R Z4506 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5287,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2235 107),Z6767,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z553,(R Z4792 u90 90),Z553,Z553⟩,⟨Z1447,(R Z5400 u90 90),Z1447,Z1447⟩,⟨Z2456,Z7079,Z2456,Z2456⟩,Z3564⟩,⟨⟨(R u7 Z725 7),(R Z4949 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z5659 u36 36) u100 100),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2658,Z7642,Z2658,Z2658⟩,Z3805⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4224,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1022 u82 82) u92 92),Z5170,(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,⟨(R Z2077 u100 100),Z5821,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u128 Z2909 128)⟩,⟨⟨(R u71 Z369 71),Z4636,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1215,(R Z5317 u90 90),Z1215,Z1215⟩,⟨(R u107 Z2274 107),Z6834,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3372⟩,⟨⟨Z585,(R (R Z4846 u36 36) u100 100),Z585,Z585⟩,⟨(R u63 (R u32 Z1560 32) 63),(R (R Z5449 u36 36) u100 100),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R Z2502 u110 110),Z7298,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3644⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z5005,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1902,(R (R Z5688 u36 36) u100 100),Z1902,Z1902⟩,⟨(R Z2689 u36 36),Z7841,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z5042,Z941,Z941⟩,⟨(R Z1950 u54 54),Z5715,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨Z290,(R Z4306 u90 90),Z290,Z290⟩,⟨Z1076,Z5215,Z1076,Z1076⟩,⟨Z2151,Z5853,Z2151,Z2151⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z470,Z4722,Z470,Z470⟩,⟨Z1341,(R (R (R Z5358 u36 36) u90 90) u100 100),Z1341,Z1341⟩,⟨Z2339,Z6898,Z2339,Z2339⟩,Z3449⟩,⟨⟨(R Z651 u79 79),Z4887,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1694 65),Z5501,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7463,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4058 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z972 28),(R Z5078 u90 90),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1990 7),Z5747,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u63 Z2827 63)⟩,⟨⟨(R u7 Z317 7),Z4412,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),Z5264,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2220 107),Z6732,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u128 Z3102 128)⟩,⟨⟨(R Z517 u43 43),Z4762,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5378 u90 90),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2401,Z6983,Z2401,Z2401⟩,Z3506⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4927,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1756,Z5568,Z1756,Z1756⟩,⟨Z2642,(R Z7561 u82 82),Z2642,Z2642⟩,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4116,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z988 28),(R (R Z5133 u36 36) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2024,Z5776,Z2024,Z2024⟩,(R Z2875 u127 127)⟩,⟨⟨(R u7 Z341 7),Z4536,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1172 71),Z5293,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2239 107),Z6780,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3321⟩,⟨⟨(R u28 Z558 28),(R Z4796 u90 90),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5405 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2472,Z7106,Z2472,Z2472⟩,Z3591⟩,⟨⟨(R u32 Z774 32),Z4972,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u107 Z1808 107),(R (R Z5665 u36 36) u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2662,Z7672,Z2662,Z2662⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4236,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5181,Z1044,Z1044⟩,⟨(R Z2081 u100 100),Z5828,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2914⟩,⟨⟨(R u1 Z389 1),Z4652,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1227,(R Z5322 u90 90),Z1227,Z1227⟩,⟨Z2281,Z6868,Z2281,Z2281⟩,Z3382⟩,⟨⟨(R Z595 u92 92),Z4854,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5462,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 Z2518 57),Z7334,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3651⟩,⟨⟨(R u1 Z823 1),Z5013,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1911,(R (R Z5693 u36 36) u100 100),Z1911,Z1911⟩,Z2693,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z875,Z5018,Z875,Z875⟩,⟨Z1922,(R (R Z5699 u36 36) u100 100),Z1922,Z1922⟩,Z2701⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4260 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R Z5193 u90 90),Z1051,Z1051⟩,⟨(R u121 Z2115 121),Z5835,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R Z2927 u118 118)⟩,⟨⟨(R u65 Z424 65),Z4662,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1233 u96 96),(R Z5330 u90 90),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2297,Z6886,Z2297,Z2297⟩,Z3390⟩,⟨⟨Z609,Z4864,Z609,Z609⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5481,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u121 Z2544 121),Z7367,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3974,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z950,Z5049,Z950,Z950⟩,⟨(R (R Z1971 u110 110) u118 118),Z5730,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2757⟩,⟨⟨Z295,Z4330,Z295,Z295⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5247 u36 36) u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2162 u58 58),Z5863,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z484,Z4743,Z484,Z484⟩,⟨Z1384,(R Z5365 u90 90),Z1384,Z1384⟩,⟨(R Z2347 u125 125),Z6923,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3456⟩,⟨⟨Z663,Z4898,Z663,Z663⟩,⟨(R u65 Z1703 65),(R (R Z5528 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z7505 u82 82),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4076 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z977,(R Z5084 u90 90),Z977,Z977⟩,⟨(R u7 Z1997 7),Z5763,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u63 Z2839 63)⟩,⟨⟨(R u71 Z325 71),(R (R Z4487 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5271,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2225 107),Z6752,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u107 Z529 107),Z4780,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5392 u90 90),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2423 u43 43),Z7066,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3528⟩,⟨⟨(R u7 Z713 7),(R Z4941 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1761 u100 100),Z5582,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2647,Z7602,Z2647,Z2647⟩,Z3787⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4168,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1006,Z5149,Z1006,Z1006⟩,⟨Z2054,Z5783,Z2054,Z2054⟩,Z2885⟩,⟨⟨(R u71 Z362 71),Z4574,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,Z5301,Z1195,Z1195⟩,⟨Z2255,Z6818,Z2255,Z2255⟩,Z3337⟩,⟨⟨(R u28 Z565 28),(R (R Z4838 u36 36) u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5412 u90 90),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2485,Z7163,Z2485,Z2485⟩,Z3613⟩,⟨⟨Z797,(R (R Z4992 u36 36) u100 100),Z797,Z797⟩,⟨Z1893,(R (R Z5670 u36 36) u100 100),Z1893,Z1893⟩,⟨Z2667,Z7779,Z2667,Z2667⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z884,Z5032,Z884,Z884⟩,⟨Z1928,(R (R Z5705 u36 36) u100 100),Z1928,Z1928⟩,(R Z2713 u100 100)⟩,⟨⟨Z267,(R Z4274 u90 90),Z267,Z267⟩,⟨Z1060,(R Z5200 u90 90),Z1060,Z1060⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5841,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z2945 57)⟩,⟨⟨Z440,Z4688,Z440,Z440⟩,⟨(R u57 Z1244 57),(R Z5337 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2313,Z6890,Z2313,Z2313⟩,Z3427⟩,⟨⟨Z631,Z4877,Z631,Z631⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5490,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 Z2551 121),(R Z7407 u82 82),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3980,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,(R (R Z5061 u36 36) u100 100),Z964,Z964⟩,⟨(R (R Z1975 u110 110) u118 118),Z5736,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z306 7),Z4357,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5252 u36 36) u100 100),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6713,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R Z490 u90 90),Z4748,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5369 u90 90),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u62 Z2358 62),Z6937,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3489⟩,⟨⟨(R Z678 u30 30),Z4913,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1729,Z5545,Z1729,Z1729⟩,⟨Z2620,(R Z7516 u82 82),Z2620,Z2620⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4094,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z981 28),Z5100,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2013 71),Z5768,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2854⟩,⟨⟨(R u71 Z332 71),(R (R Z4496 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5275,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2232 107),Z6761,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u28 Z549 28),(R Z4788 u90 90),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5397 u90 90),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u107 Z2438 107),Z7073,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3546⟩,⟨⟨(R u7 Z720 7),(R Z4946 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5656 u36 36) u100 100),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2655,Z7622,Z2655,Z2655⟩,Z3800⟩⟩,⟨⟨⟨Z188,(R Z4189 u90 90),Z188,Z188⟩,⟨(R Z1019 u82 82),Z5165,(R Z1019 u82 82),(R Z1019 u82 82)⟩,⟨Z2071,Z5818,Z2071,Z2071⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4624,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1205,Z5310,Z1205,Z1205⟩,⟨(R u107 Z2269 107),Z6826,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3355⟩,⟨⟨Z577,(R (R Z4843 u36 36) u100 100),Z577,Z577⟩,⟨Z1553,(R (R Z5444 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2498,(R Z7210 u82 82),Z2498,Z2498⟩,Z3633⟩,⟨⟨(R Z806 u79 79),(R (R Z5000 u36 36) u100 100),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1898,(R (R Z5684 u36 36) u100 100),Z1898,Z1898⟩,⟨Z2677,Z7810,Z2677,Z2677⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,Z5038,Z917,Z917⟩,⟨(R Z1945 u54 54),Z5712,(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z2719⟩,⟨⟨Z287,(R Z4292 u90 90),Z287,Z287⟩,⟨Z1073,(R Z5204 u90 90),Z1073,Z1073⟩,⟨Z2136,Z5847,Z2136,Z2136⟩,(R u121 Z2955 121)⟩,⟨⟨Z458,Z4712,Z458,Z458⟩,⟨(R u28 Z1291 28),(R (R (R Z5355 u36 36) u90 90) u100 100),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2320 u61 61),Z6895,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3443⟩,⟨⟨(R Z646 u79 79),Z4883,(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u1 Z1672 1),Z5496,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7442,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4004 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z969,Z5071,Z969,Z969⟩,⟨(R u7 Z1984 7),Z5743,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2771 u125 125)⟩,⟨⟨(R u7 Z314 7),Z4396,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5258,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨(R u107 Z2216 107),Z6725,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u28 Z3081 28)⟩,⟨⟨Z499,Z4758,Z499,Z499⟩,⟨(R Z1393 u89 89),(R Z5375 u90 90),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u62 Z2365 62),Z6973,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3501⟩,⟨⟨Z689,Z4919,Z689,Z689⟩,⟨Z1744,Z5563,Z1744,Z1744⟩,⟨Z2634,(R Z7538 u82 82),Z2634,Z2634⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4108,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z985 28),(R (R Z5130 u36 36) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2021 71),Z5772,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2872 u127 127)⟩,⟨⟨(R u7 Z338 7),(R (R Z4507 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),Z5289,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2236 107),Z6772,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,⟨⟨(R u28 Z554 28),(R Z4793 u90 90),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1461,(R Z5401 u90 90),Z1461,Z1461⟩,⟨Z2459,Z7080,Z2459,Z2459⟩,Z3566⟩,⟨⟨Z758,(R Z4950 u90 90),Z758,Z758⟩,⟨(R Z1791 u43 43),(R (R Z5660 u36 36) u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2659,Z7659,Z2659,Z2659⟩,Z3806⟩⟩,⟨⟨⟨(R Z192 u100 100),Z4226,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1023,Z5173,Z1023,Z1023⟩,⟨(R Z2078 u100 100),Z5824,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2910⟩,⟨⟨(R u71 Z370 71),Z4640,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1220,(R Z5319 u90 90),Z1220,Z1220⟩,⟨(R u107 Z2275 107),Z6855,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3373⟩,⟨⟨Z590,(R (R Z4847 u36 36) u100 100),Z590,Z590⟩,⟨(R u63 (R u32 Z1563 32) 63),(R (R Z5451 u36 36) u100 100),(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2507,(R Z7308 u82 82),Z2507,Z2507⟩,Z3645⟩,⟨⟨Z811,Z5007,Z811,Z811⟩,⟨Z1903,(R (R Z5689 u36 36) u100 100),Z1903,Z1903⟩,(R Z2690 u36 36),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z942,Z5044,Z942,Z942⟩,⟨Z1951,Z5725,Z1951,Z1951⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨Z291,(R Z4308 u90 90),Z291,Z291⟩,⟨Z1077,Z5218,Z1077,Z1077⟩,⟨Z2154,Z5855,Z2154,Z2154⟩,Z3018⟩,⟨⟨Z473,Z4724,Z473,Z473⟩,⟨(R u28 Z1346 28),(R (R (R Z5359 u36 36) u90 90) u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6899,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3451⟩,⟨⟨Z652,Z4889,Z652,Z652⟩,⟨(R u65 Z1695 65),Z5503,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,Z7464,Z2589,Z2589⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4060 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5080 u90 90),Z973,Z973⟩,⟨(R u7 Z1992 7),Z5748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2829⟩,⟨⟨(R u71 Z318 71),Z4416,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),Z5265,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2221 107),Z6733,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u128 Z3114 128)⟩,⟨⟨(R Z518 u43 43),Z4765,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5379 u90 90),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u63 Z2404 63),Z7038,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3517⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4929,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1757,Z5569,Z1757,Z1757⟩,⟨Z2643,(R Z7563 u82 82),Z2643,Z2643⟩,Z3776⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,⟨Z989,(R (R Z5134 u36 36) u100 100),Z989,Z989⟩,⟨Z2030,Z5777,Z2030,Z2030⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z342 7),Z4544,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1174 71),Z5294,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2240 107),Z6791,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3322⟩,⟨⟨(R u28 Z560 28),(R Z4797 u90 90),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5406 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2475 u64 64),Z7144,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3593⟩,⟨⟨(R u32 Z775 32),Z4973,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨(R Z1814 u100 100),(R (R Z5666 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2663,Z7677,Z2663,Z2663⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4240,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z5184,Z1046,Z1046⟩,⟨(R Z2082 u100 100),Z5829,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u128 Z2921 128)⟩,⟨⟨(R u1 Z398 1),Z4654,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1229 u96 96),(R Z5323 u90 90),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2284,Z6869,Z2284,Z2284⟩,Z3384⟩,⟨⟨(R Z596 u92 92),Z4856,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5466,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2535 121),Z7342,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3661⟩,⟨⟨(R u65 Z849 65),Z5014,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R (R Z5694 u36 36) u100 100),Z1914,Z1914⟩,Z2694,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,Z5019,Z877,Z877⟩,⟨Z1923,(R (R Z5700 u36 36) u100 100),Z1923,Z1923⟩,Z2703⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4266 u36 36) u90 90) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,(R (R (R Z5196 u36 36) u90 90) u100 100),Z1053,Z1053⟩,⟨(R u121 Z2117 121),Z5838,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z428 65),Z4664,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1234 u96 96),(R Z5333 u90 90),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2299,(R Z6887 u82 82),Z2299,Z2299⟩,Z3422⟩,⟨⟨Z615,Z4865,Z615,Z615⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5483,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u121 Z2547 121),Z7369,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z952,Z5051,Z952,Z952⟩,⟨(R Z1972 u110 110),Z5733,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2758⟩,⟨⟨Z296,Z4340,Z296,Z296⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5248 u36 36) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2164,Z5864,Z2164,Z2164⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z487 u90 90),Z4745,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1385,(R Z5366 u90 90),Z1385,Z1385⟩,⟨(R u62 Z2351 62),Z6931,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3458⟩,⟨⟨(R Z675 u30 30),Z4899,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5529 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2612 u82 82) u118 118) u122 122),(R Z7506 u82 82),(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R (R Z2612 u82 82) u118 118) u122 122)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4082,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z978 28),(R Z5085 u90 90),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2007 71),Z5764,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u63 Z2840 63)⟩,⟨⟨(R u71 Z326 71),(R (R Z4488 u36 36) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),Z5272,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2226 107),Z6756,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u107 Z535 107),Z4782,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5393 u90 90),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u107 Z2428 107),(R Z7068 u82 82),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3531⟩,⟨⟨(R u7 Z714 7),(R Z4942 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1762 u100 100),Z5584,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2649,Z7612,Z2649,Z2649⟩,Z3789⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4172,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1015,Z5150,Z1015,Z1015⟩,⟨(R Z2055 u36 36),Z5784,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2888⟩,⟨⟨(R u71 Z363 71),Z4578,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1196 32),Z5304,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2258,Z6820,Z2258,Z2258⟩,Z3351⟩,⟨⟨(R u28 Z566 28),(R (R Z4839 u36 36) u100 100),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5413 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2487,Z7164,Z2487,Z2487⟩,Z3615⟩,⟨⟨Z799,(R (R Z4995 u36 36) u100 100),Z799,Z799⟩,⟨Z1894,(R (R Z5680 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2668,Z7786,Z2668,Z2668⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z885,Z5034,Z885,Z885⟩,⟨Z1931,Z5709,Z1931,Z1931⟩,(R Z2715 u100 100)⟩,⟨⟨Z268,(R Z4276 u90 90),Z268,Z268⟩,⟨Z1067,(R Z5201 u90 90),Z1067,Z1067⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5843,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u57 Z2946 57)⟩,⟨⟨Z452,Z4696,Z452,Z452⟩,⟨(R u57 Z1245 57),(R Z5338 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2316 u61 61),Z6892,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3428⟩,⟨⟨Z632,Z4879,Z632,Z632⟩,⟨Z1659,Z5491,Z1659,Z1659⟩,⟨Z2556,Z7412,Z2556,Z2556⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3986 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,Z5063,Z966,Z966⟩,⟨(R (R Z1976 u110 110) u118 118),Z5739,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u7 Z308 7),Z4362,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R Z5253 u36 36) u100 100),(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6714,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z491 u90 90),Z4749,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5370 u90 90),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u62 Z2360 62),(R Z6950 u82 82),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3491⟩,⟨⟨Z679,Z4914,Z679,Z679⟩,⟨Z1732,Z5547,Z1732,Z1732⟩,⟨Z2623,(R Z7518 u82 82),Z2623,Z2623⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4096,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,(R (R Z5103 u36 36) u100 100),Z982,Z982⟩,⟨(R u71 Z2016 71),Z5769,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2857⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4500 u36 36) u100 100),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1161 71),Z5285,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2233 107),Z6764,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z551,(R Z4789 u90 90),Z551,Z551⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5398 u90 90),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R (R Z2451 u79 79) u127 127),Z7077,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3550⟩,⟨⟨(R u7 Z722 7),(R Z4947 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),(R (R Z5657 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2656,Z7634,Z2656,Z2656⟩,Z3801⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4190 u90 90),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5167,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2072,Z5819,Z2072,Z2072⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4628,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1209,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1209,Z1209⟩,⟨(R u107 Z2271 107),Z6828,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3357⟩,⟨⟨Z579,(R (R Z4844 u36 36) u100 100),Z579,Z579⟩,⟨(R u32 Z1554 32),(R (R Z5446 u36 36) u100 100),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u128 Z2499 128),(R Z7293 u82 82),(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3635⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5002,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1899,(R (R Z5685 u36 36) u100 100),Z1899,Z1899⟩,⟨Z2679,Z7812,Z2679,Z2679⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z938,Z5039,Z938,Z938⟩,⟨(R Z1948 u54 54),Z5713,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2731⟩,⟨⟨Z288,(R Z4298 u90 90),Z288,Z288⟩,⟨Z1074,(R Z5205 u90 90),Z1074,Z1074⟩,⟨Z2141,Z5848,Z2141,Z2141⟩,(R u121 Z2956 121)⟩,⟨⟨Z459,Z4714,Z459,Z459⟩,⟨(R u28 Z1302 28),(R (R (R Z5356 u36 36) u90 90) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2334,Z6896,Z2334,Z2334⟩,Z3445⟩,⟨⟨(R Z647 u79 79),Z4884,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u65 Z1689 65),Z5497,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7458,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3710⟩⟩,⟨⟨⟨Z35,Z4012,Z35,Z35⟩,⟨Z970,(R (R (R Z5076 u36 36) u90 90) u100 100),Z970,Z970⟩,⟨(R u7 Z1986 7),Z5744,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2825⟩,⟨⟨(R u7 Z315 7),Z4400,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5260,Z1129,Z1129⟩,⟨(R u107 Z2217 107),Z6728,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u28 Z3091 28)⟩,⟨⟨Z514,Z4760,Z514,Z514⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5376 u90 90),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u62 Z2367 62),Z6975,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3503⟩,⟨⟨(R Z699 u94 94),(R Z4921 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1746,Z5566,Z1746,Z1746⟩,⟨Z2635,(R Z7553 u82 82),Z2635,Z2635⟩,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,(R (R Z5131 u36 36) u100 100),Z986,Z986⟩,⟨(R u71 Z2022 71),Z5774,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2873 u127 127)⟩,⟨⟨(R u7 Z339 7),(R (R Z4508 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),Z5290,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2237 107),Z6773,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3318⟩,⟨⟨Z555,(R Z4794 u90 90),Z555,Z555⟩,⟨Z1464,(R Z5403 u90 90),Z1464,Z1464⟩,⟨Z2461,Z7081,Z2461,Z2461⟩,Z3570⟩,⟨⟨(R u32 Z770 32),Z4963,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1803,(R (R Z5661 u36 36) u100 100),Z1803,Z1803⟩,⟨Z2660,Z7667,Z2660,Z2660⟩,Z3808⟩⟩,⟨⟨⟨Z194,Z4228,Z194,Z194⟩,⟨Z1027,Z5174,Z1027,Z1027⟩,⟨(R Z2079 u100 100),Z5825,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2911⟩,⟨⟨Z386,Z4644,Z386,Z386⟩,⟨Z1221,(R Z5320 u90 90),Z1221,Z1221⟩,⟨(R u107 Z2278 107),Z6863,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3375⟩,⟨⟨(R Z593 u92 92),Z4851,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u63 Z1566 63),(R (R Z5452 u36 36) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2509 57),(R Z7309 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩,⟨⟨(R u1 Z814 1),Z5009,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1905,(R (R Z5690 u36 36) u100 100),Z1905,Z1905⟩,(R Z2691 u36 36),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z5045,Z943,Z943⟩,⟨Z1954,Z5726,Z1954,Z1954⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨Z292,Z4316,Z292,Z292⟩,⟨Z1079,Z5219,Z1079,Z1079⟩,⟨(R Z2157 u58 58),Z5857,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z477,Z4733,Z477,Z477⟩,⟨(R u28 Z1347 28),(R (R (R Z5360 u36 36) u90 90) u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6900,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3452⟩,⟨⟨Z653,Z4891,Z653,Z653⟩,⟨(R u65 Z1698 65),Z5504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7465,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z974,(R Z5081 u90 90),Z974,Z974⟩,⟨(R u7 Z1993 7),Z5750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z319 71),(R (R Z4474 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),Z5266,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2222 107),Z6744,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R Z519 u43 43),Z4766,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5380 u90 90),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2405,(R Z7054 u82 82),Z2405,Z2405⟩,Z3519⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4935,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1758,Z5572,Z1758,Z1758⟩,⟨Z2644,Z7571,Z2644,Z2644⟩,Z3778⟩⟩,⟨⟨⟨Z162,(R Z4126 u90 90),Z162,Z162⟩,⟨(R u28 Z990 28),(R (R Z5135 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2044,Z5779,Z2044,Z2044⟩,(R Z2877 u127 127)⟩,⟨⟨(R u7 Z343 7),Z4562,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1175 71),Z5295,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2241 107),Z6812,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3326⟩,⟨⟨(R u28 Z562 28),(R (R Z4801 u36 36) u100 100),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5408 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2477 u64 64),Z7146,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3594⟩,⟨⟨(R u32 Z777 32),Z4975,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1871,(R (R Z5667 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2664,Z7681,Z2664,Z2664⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4244,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z5185,Z1047,Z1047⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,(R u128 Z2922 128)⟩,⟨⟨(R u65 Z415 65),Z4656,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1230 u96 96),(R Z5324 u90 90),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2287,Z6871,Z2287,Z2287⟩,Z3385⟩,⟨⟨(R Z597 u92 92),Z4860,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z5468,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2538 121),Z7352,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3663⟩,⟨⟨(R u65 Z853 65),Z5015,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R (R Z5695 u36 36) u100 100),Z1919,Z1919⟩,Z2696,Z3862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31800 ok31800)
