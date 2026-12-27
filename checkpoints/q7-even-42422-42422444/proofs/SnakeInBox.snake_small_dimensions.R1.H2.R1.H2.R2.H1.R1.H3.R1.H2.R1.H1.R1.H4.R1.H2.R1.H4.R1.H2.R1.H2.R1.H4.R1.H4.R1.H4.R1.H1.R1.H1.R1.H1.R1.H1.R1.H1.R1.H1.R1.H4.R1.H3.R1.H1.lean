import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s40360 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 8191327234213792120864) (lf 90117)) (node (lf 125355869642884) (lf 1026943867054456856) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750412365) (lf 128649974579252) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676909) (lf 134700107628564) (lf 15906676909) (lf 15906676909))) (node (node (lf 95117487743109) (lf 136348502523944) (lf 8560199086184591867974) (lf 95117487743109)) (node (lf 4228243495) (lf 1144000075715379228) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769417) (lf 8412697187890150195264) (lf 66526963769417) (lf 66526963769417)) (node (lf 1693419988264583272) (lf 1044916486538067988) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1220629) (lf 1053958868151468043) (lf 1220629) (lf 1220629)) (node (lf 17114341567) (lf 125351036878888) (lf 17114341567) (lf 17114341567)) (node (lf 53332690018337) (lf 1117004865827684428) (lf 53332690018337) (lf 53332690018337)) (node (lf 3383707) (lf 1071953477465129008) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 123151745089560) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 864785692227010604) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 1144034160575987798) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408193) (lf 7453376395475658784780) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3359103) (lf 8191327236412815376420) (lf 1335435)) (node (lf 1333091880732508196) (lf 774704900767809564) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 123159329734800) (lf 1008922871206674484) (lf 123159329734800) (lf 123159329734800)) (node (lf 1144045712696983726) (lf 1103509461987557396) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 647179) (lf 11543085067) (lf 647179) (lf 647179)) (node (lf 35737416605713) (lf 116558702215196) (lf 35737416605713) (lf 35737416605713)) (node (lf 104576584825608357357895706) (lf 112155958018120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9187586568371679461560) (lf 909811796251590682) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1237015) (lf 139646433148939) (lf 1237015) (lf 1237015)) (node (lf 175926222913568) (lf 1053954470104891432) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709622460577) (lf 125358016593996) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227927) (lf 1044943974328762438) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 112155286732824) (lf 1318945) (lf 1318945)) (node (lf 129206375243971) (lf 9150503889449974857772) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755045) (lf 17046683734) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457357) (lf 7305631310497920057364) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155205) (lf 9060286488) (lf 909828291207708714) (lf 1155205)) (node (lf 26941055131685) (lf 774704903586414620) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308438262509879316) (lf 1035947767908483124) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 811059) (lf 1044953869060997208) (lf 811059) (lf 811059))) (node (node (lf 7600842271574581133446) (lf 105562176667712) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11363716796102272647188) (lf 8486511165991677591580) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321749) (lf 139646433149000) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902529086) (lf 765702105733611556) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10404098780955983101962) (lf 1144037459715145824) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1630403) (lf 136347495612456) (lf 1630403) (lf 1630403)) (node (lf 15772475619) (lf 14227783764) (lf 15772475619) (lf 15772475619)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837821505680) (lf 116553870278680) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14027432139) (lf 1144008871808516140) (lf 14027432139) (lf 14027432139)) (node (lf 16644907236) (lf 136354072559706) (lf 16644907236) (lf 16644907236)) (node (lf 3440987) (lf 7969885233938512265236) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9664798852) (lf 1008892084880637963) (lf 909831590682116158) (lf 9664798852)) (node (lf 130303739125925) (lf 10469408796) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287348821) (lf 15704342580) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007253) (lf 999876092217769996) (lf 2007253) (lf 2007253))) (node (node (lf 14027071633) (lf 1138760) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 94562832187432) (lf 16644571321) (lf 16644571321)) (node (lf 105785658228184424395685918) (lf 1144042956669141064) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17249067233) (lf 972868788104658982) (lf 17249067233) (lf 17249067233))) (node (node (lf 10478164982626875818004) (lf 85765396856856) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125358554316994) (lf 17046683688) (lf 125358554316994) (lf 125358554316994)) (node (lf 15638241445) (lf 125358553464916) (lf 15638241445) (lf 15638241445)) (node (lf 3522861) (lf 8560036924712169029644) (lf 3522861) (lf 3522861))) (node (node (lf 15235113123) (lf 1035944469373550616) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 126455380754476) (lf 7449731147) (lf 7449731147)) (node (lf 129207851638955) (lf 9371981942711529554020) (lf 129207851638955) (lf 129207851638955)) (node (lf 3506533) (lf 972878684917268506) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3473785) (lf 828755800930730020) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1144037459110920216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750395921) (lf 954875276826345524) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324327) (lf 134703463071814) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293049477) (lf 94567060275244) (lf 8560262136579375169606) (lf 95118293049477)) (node (lf 11879702695) (lf 8265060165114212745244) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930389) (lf 123158187999296) (lf 136904298930389) (lf 136904298930389)) (node (lf 141303956299993) (lf 747680010642702358) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 46732801155093) (lf 119855827861590) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564847) (lf 954868679756480552) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517712) (lf 8486484170782192386124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293453) (lf 114361558433872) (lf 3293453) (lf 3293453))) (node (node (lf 6375596055) (lf 94561490010136) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874311) (lf 105564659515436) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 15033172054) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522881) (lf 7969903243938975268876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597603) (lf 3473791) (lf 828759099599880230) (lf 1597603)) (node (lf 10994466657705893576714) (lf 954848888546983964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6107619411) (lf 14227767348) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 792723702625468452) (lf 974965) (lf 974965))) (node (node (lf 1302673) (lf 9060401204) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 1008892084881113116) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066907) (lf 981901273039798344) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007707) (lf 738678308946083872) (lf 1007707) (lf 1007707))) (node (node (lf 10256777031044749778950) (lf 14630469639) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106115691323553) (lf 981901273039798312) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976446263456) (lf 9150621000632472748108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424537) (lf 972891877848842320) (lf 3424537) (lf 3424537))) (node (node (lf 53330676293661) (lf 125351036878872) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314768067) (lf 8265096202707324796972) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500754985) (lf 123159932829786) (lf 66527500754985) (lf 66527500754985)) (node (lf 3342673) (lf 8781370836397368541204) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 125353386082328) (lf 1044936280029069354) (lf 1105927)) (node (lf 59926672416805) (lf 8486276978811053899804) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916693) (lf 1144034160575987764) (lf 14295916693) (lf 14295916693)) (node (lf 2007267) (lf 693631317556019212) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 12886007872) (lf 5435957261) (lf 5435957261)) (node (lf 16577454265) (lf 8486529180390187106332) (lf 16577454265) (lf 16577454265)) (node (lf 6241820701) (lf 1144034160575987784) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953151) (lf 891802895300214820) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 120407060603027) (lf 15301640203) (lf 120407060603027) (lf 120407060603027)) (node (lf 13624729795) (lf 14630469672) (lf 13624729795) (lf 13624729795)) (node (lf 15772442787) (lf 8412697198885266473044) (lf 15772442787) (lf 15772442787)) (node (lf 3227943) (lf 8781343810401557757964) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453062800) (lf 128649974579224) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 130305886871693) (lf 119858310889516) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288176133265261609034) (lf 125359358771296) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 8781623037976501747732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 352267) (lf 94560953106443) (lf 972886383511928902) (lf 352267)) (node (lf 130304007577741) (lf 8412580074508629049372) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287348809) (lf 17046683700) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 693635715602530324) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 112155958018059) (lf 1543675923) (lf 1543675923)) (node (lf 12752076954) (lf 1008900880973791272) (lf 12752076954) (lf 12752076954)) (node (lf 140202833862863) (lf 954875276960628812) (lf 140202833862863) (lf 140202833862863)) (node (lf 17248821441) (lf 101166479376426) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223397525) (lf 85767678558232) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026937276964814980) (lf 918828887084269612) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 61029942616135) (lf 9150621005030519259220) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309873) (lf 7453250294686092181516) (lf 3309873) (lf 3309873))) (node (node (lf 29140078370853) (lf 1144030862041055256) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027448523) (lf 9371999926323713490988) (lf 14027448523) (lf 14027448523)) (node (lf 1062978719843958954) (lf 136354743648356) (lf 1062978719843958954) (lf 1062978719843958954)) (node (lf 3391851) (lf 7453250305681208459296) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 7305703376888051138596) (lf 1138821)) (node (lf 127005338427555) (lf 1144039658134208536) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396644407632502259728) (lf 1026932871938015284) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140203773485287) (lf 792710508485935116) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 6346382602072256233604) (lf 954857684640038923) (lf 8781695123058330501190) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 9150503880653881835548) (lf 12819226795) (lf 12819226795)) (node (lf 16644776148) (lf 9371972915721065496640) (lf 16644776148) (lf 16644776148)) (node (lf 136905775325369) (lf 936831194992607254) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670547) (lf 125351037157387) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325151) (lf 12885426216) (lf 17114325151) (lf 17114325151)) (node (lf 12986944727638820388896) (lf 9371927886321861476428) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260687) (lf 130854232850542) (lf 3260687) (lf 3260687))) (node (node (lf 12819112095) (lf 954857684640038936) (lf 12819112095) (lf 12819112095)) (node (lf 1477237858288402505) (lf 11543314476) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 135805189808295) (lf 15301640278) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260743) (lf 8560262104693537964044) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 9060024331) (lf 1071957877524906022) (lf 2483134469)) (node (lf 11611234467) (lf 1053928081825529884) (lf 11611234467) (lf 11611234467)) (node (lf 14698569923) (lf 123151745466420) (lf 14698569923) (lf 14698569923)) (node (lf 1007735) (lf 1044925281758674980) (lf 1007735) (lf 1007735))) (node (node (lf 1433739) (lf 123154362794036) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 1144000075715493916) (lf 97318457409680) (lf 97318457409680)) (node (lf 122060489244826) (lf 1144030862041055304) (lf 122060489244826) (lf 122060489244826)) (node (lf 1711434936395595868) (lf 891800696276959264) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 48929945346069) (lf 1144034161180262490) (lf 48929945346069) (lf 48929945346069)) (node (lf 141300197695665) (lf 1053958868151468072) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859683) (lf 136353133035596) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 1044953869933412440) (lf 3277083) (lf 3277083))) (node (node (lf 87046201075363972919820304) (lf 139646432870424) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8634058123378647646346) (lf 116559775957036) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 57731139051561) (lf 8634103167064992415834) (lf 57731139051561) (lf 57731139051561)) (node (lf 3473749) (lf 7969786154746709934100) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 1138712) (lf 972878686393663536) (lf 1122439)) (node (lf 11068532859376786292772) (lf 864776894657495068) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232775720983) (lf 1117015860944044084) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 765688911594078220) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 9060401224) (lf 9731940489) (lf 9731940489)) (node (lf 12819161239) (lf 126454307012636) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701915) (lf 1117015860944044104) (lf 69825498701915) (lf 69825498701915)) (node (lf 140204310257855) (lf 999889286357303332) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698111123) (lf 15704580202) (lf 14698111123) (lf 14698111123)) (node (lf 15235375299) (lf 15301640232) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304280612) (lf 9150566961834990714964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457321) (lf 8560009903114404757516) (lf 3457321) (lf 3457321))) (node (node (lf 2886000675) (lf 954875276826345496) (lf 2886000675) (lf 2886000675)) (node (lf 15906480269) (lf 8634085127377715462188) (lf 15906480269) (lf 15906480269)) (node (lf 109412288176132714901618730) (lf 9371981940512506298464) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3440993) (lf 8191147084731138834454) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1400971) (lf 116553870016523) (lf 1071967774337515594) (lf 1400971)) (node (lf 1062946280693907596) (lf 9371810766343270563868) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106505241) (lf 8633995066380284166208) (lf 48934106505241) (lf 48934106505241)) (node (lf 17114800375) (lf 792714907404861460) (lf 17114800375) (lf 17114800375))) (node (node (lf 3422740499) (lf 1026932871938015243) (lf 3422740499) (lf 3422740499)) (node (lf 69823350956079) (lf 1144008871808172072) (lf 69823350956079) (lf 69823350956079)) (node (lf 1144037465621479630) (lf 8486457149184428113996) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227907) (lf 101166882029616) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 1053928081825431576) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 47834058006599) (lf 1008900880973856812) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 136353669906516) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 7453277316283856453644) (lf 3473717) (lf 3473717))) (node (node (lf 88255274378863047984037892) (lf 128649974693912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893198023) (lf 918839882200645684) (lf 13893198023) (lf 13893198023)) (node (lf 7315742765) (lf 139653412798566) (lf 7315742765) (lf 7315742765)) (node (lf 3539307) (lf 909828290536620064) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1044936279626416164) (lf 1204359)) (node (lf 26940786663461) (lf 1144042956669141016) (lf 26940786663461) (lf 26940786663461)) (node (lf 1008921229322190992) (lf 1117004865827602484) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773485231) (lf 1103492969312894996) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980775231620) (lf 1008900883591462956) (lf 8560289168072744091736) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 8265096193911231774748) (lf 16040583343) (lf 16040583343)) (node (lf 51133398278219) (lf 136352327729216) (lf 51133398278219) (lf 51133398278219)) (node (lf 136904835801273) (lf 1071939183813967894) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 116558702747794) (lf 704523) (lf 116558702747794) (lf 116558702747794)) (node (lf 35738356162593) (lf 954875276826345512) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 9150593979034708475980) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195157) (lf 909835985507401798) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 11543085080) (lf 14966579355) (lf 14966579355)) (node (lf 99740291179273090748661770) (lf 8265060173910305767468) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076843046387410583718) (lf 15704342614) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490121) (lf 7674521155976508391444) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11074084997) (lf 1105931) (lf 8781587019075087368230) (lf 11074084997)) (node (lf 15772016811) (lf 7084324429206577840156) (lf 15772016811) (lf 15772016811)) (node (lf 51133264076821) (lf 136347495612468) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007715) (lf 134705745166440) (lf 1007715) (lf 1007715))) (node (node (lf 1695879) (lf 425991) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 119857237147676) (lf 3557187619) (lf 3557187619)) (node (lf 6510321755) (lf 126450683002952) (lf 6510321755) (lf 6510321755)) (node (lf 17181868268) (lf 999887087334047776) (lf 17181868268) (lf 17181868268))) (node (node (lf 1261056275853262868) (lf 1035951068658057312) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1153027620231119008) (lf 119852807929896) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504023779) (lf 1008922871206690900) (lf 15504023779) (lf 15504023779)) (node (lf 3473693) (lf 828743704692031500) (lf 3473693) (lf 3473693))) (node (node (lf 123705863938193) (lf 1035933474257109016) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535388921869) (lf 1026915279752052780) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093924) (lf 126458467762266) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424599) (lf 972878684514615316) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79174032212100) (lf 918820090991050763) (lf 7674701315354766327856) (lf 79174032212100)) (node (lf 97318390292645) (lf 981870486713958428) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426780905495) (lf 1117018059967332404) (lf 65426780905495) (lf 65426780905495)) (node (lf 958549) (lf 891789701160681484) (lf 958549) (lf 958549))) (node (node (lf 10805715081) (lf 128651921014856) (lf 10805715081) (lf 10805715081)) (node (lf 135252682408086) (lf 139648446742556) (lf 135252682408086) (lf 135252682408086)) (node (lf 69825364451415) (lf 1144039658134208584) (lf 69825364451415) (lf 69825364451415)) (node (lf 1153061708849987774) (lf 792724803009511462) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 18143888236557) (lf 16644137080) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369674957) (lf 15435874344) (lf 15369674957) (lf 15369674957)) (node (lf 15638241507) (lf 123159530176596) (lf 15638241507) (lf 15638241507)) (node (lf 3391789) (lf 8560027917512914272268) (lf 3391789) (lf 3391789))) (node (node (lf 11476967587) (lf 116554004594712) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 8634103141776224976940) (lf 6376005711) (lf 6376005711)) (node (lf 130307900137643) (lf 136354475212896) (lf 130307900137643) (lf 130307900137643)) (node (lf 3375461) (lf 8560009910810986151962) (lf 3375461) (lf 3375461)))) (node (node (node (lf 80999653353768227677749252) (lf 123151745089547) (lf 1071975470918910040) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1008892084880998428) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332377) (lf 8634031095177303195712) (lf 53332287332377) (lf 53332287332377)) (node (lf 2089207) (lf 909808497716707348) (lf 2089207) (lf 2089207))) (node (node (lf 14161191059) (lf 1144026463994478603) (lf 14161191059) (lf 14161191059)) (node (lf 1432213954964602910) (lf 116553870114856) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 1144037465621381278) (lf 9371900864724097204300) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 936845488643768368) (lf 3350935) (lf 3350935))) (node (node (lf 87971467526284) (lf 94560953106456) (lf 87971467526284) (lf 87971467526284)) (node (lf 98530627489893313900199942) (lf 1144008871808237612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777123) (lf 1026940568519524438) (lf 131407277777123) (lf 131407277777123)) (node (lf 3277119) (lf 972878683977744396) (lf 3277119) (lf 3277119))) (node (node (lf 125355869642914) (lf 1008926169741606936) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 112155286896692) (lf 16040714439) (lf 16040714439)) (node (lf 15906726117) (lf 9372063010803357253738) (lf 15906726117) (lf 15906726117)) (node (lf 3482023) (lf 8781541979780278698016) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155659) (lf 3408249) (lf 8560262115688654241824) (lf 155659)) (node (lf 1368103) (lf 1035951066443415576) (lf 1368103) (lf 1368103)) (node (lf 53331750412361) (lf 589876) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906480301) (lf 81372988268564) (lf 15906480301) (lf 15906480301))) (node (node (lf 95118293082253) (lf 139647037456424) (lf 8781560015069509140550) (lf 95118293082253)) (node (lf 7449468967) (lf 7822338307344378200092) (lf 7449468967) (lf 7449468967)) (node (lf 53332287234073) (lf 119859653066816) (lf 53332287234073) (lf 53332287234073)) (node (lf 1693419988264583256) (lf 1071938084302340116) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 29139004465171) (lf 14228185172) (lf 29139004465171) (lf 29139004465171)) (node (lf 17114341567) (lf 426024) (lf 17114341567) (lf 17114341567)) (node (lf 53332689952801) (lf 1144026463994560588) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178765) (lf 104465953783870) (lf 3178765) (lf 3178765))) (node (node (lf 2080595991) (lf 125351036780568) (lf 2080595991) (lf 2080595991)) (node (lf 126457193447558) (lf 8265006130714777223212) (lf 126457193447558) (lf 126457193447558)) (node (lf 135805324288199) (lf 1026943867054456918) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440961) (lf 8560181039900245147660) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3383707) (lf 8560262117887677497380) (lf 1597579)) (node (lf 1333122667058085924) (lf 85765396955164) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1728595) (lf 1026937269984591924) (lf 1728595) (lf 1728595)) (node (lf 1076488969238724782) (lf 1103512760522489876) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 81605370723245044590002182) (lf 9060286516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 9150539909450900865052) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584816600607743361050) (lf 1008918473160097864) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 9445854496202495295672) (lf 936833394015862810) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 47830836387863) (lf 1008926169741606923) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691389105) (lf 13690830888) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345441441) (lf 9150611993433217990732) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277079) (lf 1071965572093034566) (lf 3277079) (lf 3277079))) (node (node (lf 35736342732825) (lf 5771788312) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314784459) (lf 9371864818334892130348) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273498697) (lf 1144050653250650198) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490125) (lf 7674566191972782178324) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 112155286503435) (lf 936849888971980842) (lf 11074183301)) (node (lf 26941055131661) (lf 8043555121041219354652) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544308438262711230484) (lf 1053962166686400564) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 679987) (lf 1103509466953613406) (lf 679987) (lf 679987))) (node (node (lf 1187857) (lf 1008911878707740736) (lf 1187857) (lf 1187857)) (node (lf 1387172460461588500) (lf 123155772080156) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321741) (lf 1008926169741606984) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544902398014) (lf 792723703497883684) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404368998033136959498) (lf 1144037459110920203) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1663171) (lf 1008926169741606952) (lf 1663171) (lf 1663171)) (node (lf 15504007363) (lf 1117009263874195540) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 828747003226963980) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453079196) (lf 5771952152) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 114912724082829) (lf 8412697176895033917484) (lf 114912724082829) (lf 114912724082829)) (node (lf 1925227) (lf 139652607492186) (lf 1925227) (lf 1925227)) (node (lf 3473755) (lf 8560181044298291658772) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1138699) (lf 1026906483658555403) (lf 936853188446388286) (lf 1138699)) (node (lf 130303739125901) (lf 1116978477548339228) (lf 130303739125901) (lf 130303739125901)) (node (lf 48934106603593) (lf 1117021358502264884) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023543) (lf 1044912088491556876) (lf 2023543) (lf 2023543))) (node (node (lf 14027202705) (lf 136348502523976) (lf 14027202705) (lf 14027202705)) (node (lf 12819194011) (lf 918828887084204072) (lf 12819194011) (lf 12819194011)) (node (lf 123710025195727) (lf 16643981384) (lf 123710025195727) (lf 123710025195727)) (node (lf 17249067201) (lf 1044926382142717990) (lf 17249067201) (lf 17249067201))) (node (node (lf 10478164982626875817996) (lf 85766739034136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 116561924341892) (lf 1144050653250650152) (lf 116561924341892) (lf 116561924341892)) (node (lf 15906676901) (lf 9371972926716181774420) (lf 15906676901) (lf 15906676901)) (node (lf 3178801) (lf 8781397853597086302220) (lf 3178801) (lf 3178801))) (node (node (lf 1017906985415508131) (lf 1053958868151468056) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 6375989319) (lf 9371981911925203976236) (lf 6375989319) (lf 6375989319)) (node (lf 1071986469458690250) (lf 128658162139236) (lf 1071986469458690250) (lf 1071986469458690250)) (node (lf 3539301) (lf 7969732118148251156512) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3506553) (lf 7969759141945038684196) (lf 548899)) (node (lf 10847144907794660253702) (lf 1035953265466703896) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 53331750363153) (lf 112155958018100) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324303) (lf 134704134160464) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112710479093893) (lf 94562832187403) (lf 8781623065464292442182) (lf 112710479093893)) (node (lf 12819243183) (lf 8412634117704157593628) (lf 12819243183) (lf 12819243183)) (node (lf 136354476007636) (lf 9371954901322555981888) (lf 136354476007636) (lf 136354476007636)) (node (lf 141303956299961) (lf 792716006916489238) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 29139004465157) (lf 123154362794070) (lf 29139004465157) (lf 29139004465157)) (node (lf 1564831) (lf 981890277923356712) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600517664) (lf 8634058123372137234508) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162383) (lf 118759604944984) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 864785690750451736) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745223) (lf 954857684640268332) (lf 57730333745223) (lf 57730333745223)) (node (lf 127008828350631) (lf 1117015860944044118) (lf 127008828350631) (lf 127008828350631)) (node (lf 3547567) (lf 8191264172823892541452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 891813892429758502) (lf 7158066364012550996100)) (node (lf 96218878664867) (lf 1008892084880736284) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698586323) (lf 1117009263874179124) (lf 14698586323) (lf 14698586323)) (node (lf 1007733) (lf 1103486373316771876) (lf 1007733) (lf 1007733))) (node (node (lf 1433745) (lf 5771788299) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1026906483659030556) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 1008922871206674504) (lf 122610245001371) (lf 122610245001371)) (node (lf 1007725) (lf 747685508200841248) (lf 1007725) (lf 1007725))) (node (node (lf 10256777031044682629126) (lf 14630838362) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 141300197744817) (lf 1008922871206674472) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564909216) (lf 128656551526476) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3490073) (lf 999913475613114448) (lf 3490073) (lf 3490073))) (node (node (lf 53328528744465) (lf 126450682724376) (lf 53328528744465) (lf 53328528744465)) (node (lf 8043708269824413548682) (lf 8412670155297269645356) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731273269289) (lf 9150593986731289870426) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375445) (lf 828752501322055700) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 126452897726488) (lf 7674755355251759988778) (lf 188423)) (node (lf 59926672416781) (lf 94568469331996) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564368533) (lf 1026943867054456884) (lf 14564368533) (lf 14564368533)) (node (lf 2007251) (lf 720652915320291340) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 12885426187) (lf 3288604689) (lf 3288604689)) (node (lf 12416508055) (lf 125354795368476) (lf 12416508055) (lf 12416508055)) (node (lf 6241755165) (lf 1035951066443415624) (lf 6241755165) (lf 6241755165)) (node (lf 141304358887647) (lf 909817293809729572) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14698127515) (lf 1117018060974129252) (lf 14698127515) (lf 14698127515)) (node (lf 14161600707) (lf 1026943867054456872) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 8486484175180238897236) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 6272613637970259607564) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 589848) (lf 1335331) (lf 1335331)) (node (lf 15906513101) (lf 9150566939844758159404) (lf 15906513101) (lf 15906513101)) (node (lf 109412288176133265261609002) (lf 9371972933313251541088) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 8560289130689348747284) (lf 3342687) (lf 3342687)))) (node (node (node (lf 614411) (lf 3489988619) (lf 999907981276201030) (lf 614411)) (node (lf 130303739076749) (lf 8486367050803601473564) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 1144050653250650164) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 720657313366802452) (lf 8523800679) (lf 8523800679))) (node (node (lf 1812111379) (lf 981896874993221643) (lf 1812111379) (lf 1812111379)) (node (lf 1392794) (lf 1026915279751708712) (lf 1392794) (lf 1392794)) (node (lf 140202833862815) (lf 8043735291414593568844) (lf 140202833862815) (lf 140202833862815)) (node (lf 1157564758855778496) (lf 891806193835098154) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88521223397517) (lf 1008892084880637976) (lf 88521223397517) (lf 88521223397517)) (node (lf 125358554316932) (lf 954857684640104492) (lf 125358554316932) (lf 125358554316932)) (node (lf 61029942616103) (lf 128657088397396) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326257) (lf 7969759128750899150860) (lf 3326257) (lf 3326257))) (node (node (lf 55528357437477) (lf 119852807929880) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448519) (lf 136350985551916) (lf 14027448519) (lf 14027448519)) (node (lf 1941613) (lf 139653278580836) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 8560054950105794822176) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 7969786163542802956324) (lf 1204357)) (node (lf 15503515811) (lf 15435874328) (lf 15503515811) (lf 15503515811)) (node (lf 123709085573325) (lf 1035940071326974004) (lf 123709085573325) (lf 123709085573325)) (node (lf 131407411994831) (lf 936825696562053132) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7526974222789667537028) (lf 94567060389932) (lf 8191291228506517274698) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 9371864809538799108124) (lf 16040452267) (lf 16040452267)) (node (lf 16644833497) (lf 8634112159970596012096) (lf 16644833497) (lf 16644833497)) (node (lf 141303956185305) (lf 972859992011636758) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 117108525670533) (lf 126452897726550) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114325167) (lf 116553870278696) (lf 17114325167) (lf 17114325167)) (node (lf 123710025179345) (lf 8412724216084984234060) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293455) (lf 891817188951375934) (lf 3293455) (lf 3293455))) (node (node (lf 14966595743) (lf 94563771711512) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 7822338316140471222316) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 1144039658134208598) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293511) (lf 8560289126291302236172) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 105562176487435) (lf 7674737338654227218470) (lf 2483200005)) (node (lf 129204227498147) (lf 10469310492) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 125351037157428) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 1103512761596231716) (lf 974947) (lf 974947))) (node (node (lf 1695883) (lf 123154631229492) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 8265123215508996046876) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060489179290) (lf 119852807929928) (lf 122060489179290) (lf 122060489179290)) (node (lf 2105589) (lf 909815094786474016) (lf 2105589) (lf 2105589))) (node (node (lf 48930482233367) (lf 1144034160575987723) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197695649) (lf 14227767336) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913040483) (lf 139651667968076) (lf 6913040483) (lf 6913040483)) (node (lf 3375389) (lf 1071975467697684568) (lf 3375389) (lf 3375389))) (node (node (lf 106113677910173) (lf 954868679756480536) (lf 106113677910173) (lf 106113677910173)) (node (lf 8634058124478159274122) (lf 9150539918246993887276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 66527500509225) (lf 125358956118106) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490133) (lf 8560081965106489327636) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 136348502523928) (lf 1044936280431722544) (lf 1237127)) (node (lf 11068532859376786292748) (lf 85766739230748) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 48934106488855) (lf 1144037459110920244) (lf 48934106488855) (lf 48934106488855)) (node (lf 135256306630866) (lf 792710509358350348) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 10805715085) (lf 119852807815179) (lf 10805715085) (lf 10805715085)) (node (lf 16577454231) (lf 128653330300956) (lf 16577454231) (lf 16577454231)) (node (lf 69825498701911) (lf 1144037459110920264) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 1044925282631090212) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8043492070650799079562) (lf 15704342539) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295867587) (lf 1117018059967332392) (lf 14295867587) (lf 14295867587)) (node (lf 13134604255219359170596) (lf 9371927890719907987540) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3522857) (lf 6272631652368769122316) (lf 3522857) (lf 3522857))) (node (node (lf 3422871587) (lf 1053954470104891416) (lf 3422871587) (lf 3422871587)) (node (lf 1062963875027697804) (lf 123156845821996) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 131407546245347) (lf 128657893703776) (lf 131407546245347) (lf 131407546245347)) (node (lf 3490145) (lf 972878684648833046) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1663115) (lf 9060401192) (lf 1071971072872398928) (lf 1663115)) (node (lf 1062944631225090188) (lf 918820090991411228) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882073) (lf 112163071557696) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 101165002981396) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 1053954470104891403) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956063) (lf 105557411659816) (lf 69823350956063) (lf 69823350956063)) (node (lf 1008928926708908190) (lf 8634031101774372962380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3252619) (lf 855780695350951984) (lf 3252619) (lf 3252619))) (node (node (lf 87971467575444) (lf 10469212184) (lf 87971467575444) (lf 87971467575444)) (node (lf 56630151028807) (lf 1053936877918650412) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427854647335) (lf 139652204838996) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506485) (lf 7969786150348663422988) (lf 3506485) (lf 3506485))) (node (node (lf 125905692565667) (lf 704536) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 1026926274868150324) (lf 14966972619) (lf 14966972619)) (node (lf 7315693645) (lf 9372063008604333998182) (lf 7315693645) (lf 7315693645)) (node (lf 3211631) (lf 999900283084193824) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 8560181053094384680996) (lf 1335431)) (node (lf 57727112241189) (lf 16643981336) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912791199888) (lf 1144026463994478644) (lf 114912791199888) (lf 114912791199888)) (node (lf 140203773452495) (lf 1103496267847827476) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 139275) (lf 1008900880973791243) (lf 139275) (lf 139275)) (node (lf 1450033) (lf 8412670146501176623132) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 139650862661696) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302812360920) (lf 720660611901685786) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 116558232961156) (lf 1138774) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926223028272) (lf 1008918473160097832) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 9371954907919625748556) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227925) (lf 936857583271673926) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 1116987273641295896) (lf 12819095703) (lf 12819095703)) (node (lf 120410416455883) (lf 8412634126500250615852) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076870068535266164902) (lf 1117021358502264918) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195211) (lf 8781325800401094754324) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1122437) (lf 9060024344) (lf 8560289140584953397286) (lf 1122437)) (node (lf 15771984035) (lf 774704902646890524) (lf 15771984035) (lf 15771984035)) (node (lf 12544308438262711230546) (lf 139646433148980) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1007699) (lf 1103509464806129726) (lf 1007699) (lf 1007699))) (node (node (lf 1433759) (lf 425995) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 9150566931048665137180) (lf 3557187603) (lf 3557187603)) (node (lf 6241869909) (lf 128649974693960) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 1044923083607834656) (lf 2089087) (lf 2089087))) (node (node (lf 1261056276323049494) (lf 15033491552) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 1153027620231053472) (lf 123151745466408) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15772459235) (lf 1026937269984608340) (lf 15772459235) (lf 15772459235)) (node (lf 3490077) (lf 6272568601973985820684) (lf 3490077) (lf 3490077))) (node (node (lf 123708011454621) (lf 1053947873035026456) (lf 123708011454621) (lf 123708011454621)) (node (lf 12249124504285802504266) (lf 1053936877918928940) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 15638249700) (lf 128657491050586) (lf 15638249700) (lf 15638249700)) (node (lf 3490135) (lf 1044936278552674324) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79174032212100) (lf 954848888546885643) (lf 8191210149419573297200) (lf 79174032212100)) (node (lf 97318390292621) (lf 1008892084880834588) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 1144039658134208564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958517) (lf 909804099670196236) (lf 958517) (lf 958517))) (node (node (lf 11879456905) (lf 589831) (lf 11879456905) (lf 11879456905)) (node (lf 135252279607446) (lf 9372062967922403770396) (lf 135252279607446) (lf 135252279607446)) (node (lf 69825364451407) (lf 15435874376) (lf 69825364451407) (lf 69825364451407)) (node (lf 1153061708313116862) (lf 101166210940966) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 15944730714125) (lf 17046683659) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295867525) (lf 15704342568) (lf 14295867525) (lf 14295867525)) (node (lf 15369789605) (lf 9150593983432754987092) (lf 15369789605) (lf 15369789605)) (node (lf 3440941) (lf 6272640659568023879692) (lf 3440941) (lf 3440941))) (node (node (lf 15235063971) (lf 981901273039798296) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 125355869110316) (lf 7449747535) (lf 7449747535)) (node (lf 131407411962059) (lf 139653010145376) (lf 131407411962059) (lf 131407411962059)) (node (lf 3391845) (lf 7453232287984164061210) (lf 3391845) (lf 3391845)))) (node (node (node (lf 81000833945388945089052676) (lf 1105960) (lf 1071984267011932264) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 1026906483658915868) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 116561118134336) (lf 66526426865737) (lf 66526426865737)) (node (lf 2023655) (lf 936830095480979476) (lf 2023655) (lf 2023655))) (node (node (lf 10403111059) (lf 981901273039798283) (lf 10403111059) (lf 10403111059)) (node (lf 1581247) (lf 5771788328) (lf 1581247) (lf 1581247)) (node (lf 1144036915530023070) (lf 1008918473160179788) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3416479) (lf 972874285662797872) (lf 3416479) (lf 3416479))) (node (node (lf 2214846491) (lf 3489988632) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 864785691287486508) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 1053962166686400598) (lf 128108608643271) (lf 128108608643271)) (node (lf 3309887) (lf 999900281742016524) (lf 3309887) (lf 3309887))) (node (node (lf 1026915284114751620) (lf 14630469656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 116553870278708) (lf 16040845519) (lf 16040845519)) (node (lf 15906726093) (lf 139654620758136) (lf 15906726093) (lf 15906726093)) (node (lf 3359091) (lf 7674755349754201849888) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 286731) (lf 3424633) (lf 8560289137286418513952) (lf 286731)) (node (lf 56627600613411) (lf 15033171992) (lf 56627600613411) (lf 56627600613411)) (node (lf 53331750395977) (lf 136347495497780) (lf 53331750395977) (lf 53331750395977)) (node (lf 1067481769849749676) (lf 134700241846294) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112710479126669) (lf 139646432772107) (lf 8560226107782356140102) (lf 112710479126669)) (node (lf 7449600047) (lf 918820091662532636) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 8412724209487914467392) (lf 66526963769369) (lf 66526963769369)) (node (lf 1693419988130267224) (lf 720658412878430230) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 29139004497941) (lf 14227767307) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200686117039) (lf 136347495333928) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332555800609) (lf 8265123241897275113548) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195149) (lf 108864000294982) (lf 3195149) (lf 3195149))) (node (node (lf 4228112411) (lf 327704) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177349128326) (lf 8412580083304722071596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805324288167) (lf 1035951066443415638) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473729) (lf 8781541968785162420236) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335443) (lf 3408255) (lf 8560289139485441769508) (lf 1335443)) (node (lf 1333122667527872548) (lf 864776894657396764) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 5839167571) (lf 1035944469373550644) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696787118) (lf 972865488697360416) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1187979) (lf 112155286732811) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 9371900838335818137628) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825607806998102042) (lf 1026932871938015304) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1040507) (lf 972862191034892314) (lf 1040507) (lf 1040507))) (node (node (lf 10256524826167014998022) (lf 1026940568519524363) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691389089) (lf 1117004865827602472) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345375905) (lf 9371972922318135263308) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326231) (lf 972888579313958986) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777241) (lf 119852807651352) (lf 53328528777241) (lf 53328528777241)) (node (lf 129206509461699) (lf 954857684774584364) (lf 129206509461699) (lf 129206509461699)) (node (lf 57731273498665) (lf 8412724223781565628506) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178833) (lf 7969714097152671875092) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1220741) (lf 9060401176) (lf 972878685991010346) (lf 1220741)) (node (lf 24741897609229) (lf 8264916049926136627228) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368595) (lf 14630469684) (lf 14564368595) (lf 14564368595)) (node (lf 111830139851395718072385586) (lf 666609719791747084) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214731789) (lf 1026926277217255488) (lf 2214731789) (lf 2214731789)) (node (lf 12819308711) (lf 9150593952646429409308) (lf 12819308711) (lf 12819308711)) (node (lf 6510321693) (lf 1026940568519524424) (lf 6510321693) (lf 6510321693)) (node (lf 14093884496544365527102) (lf 101166076723236) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10671595675) (lf 15301640199) (lf 10671595675) (lf 10671595675)) (node (lf 1728707) (lf 1026940568519524392) (lf 1728707) (lf 1728707)) (node (lf 15504007331) (lf 1144030862041071700) (lf 15504007331) (lf 15504007331)) (node (lf 3309861) (lf 7305604284502109274124) (lf 3309861) (lf 3309861))) (node (node (lf 8265006124671624773776) (lf 119852807815192) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15906480331) (lf 8486484153190006341676) (lf 15906480331) (lf 15906480331)) (node (lf 61030211084363) (lf 9372063002007264231514) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490139) (lf 7969903248337021779988) (lf 3490139) (lf 3490139)))) (node (node (node (lf 106507) (lf 10469212171) (lf 972881985465417790) (lf 106507)) (node (lf 97318390243469) (lf 1144000075715215388) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426882133) (lf 1144042956669141044) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523817079) (lf 1071933686255829004) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252833928) (lf 954875276826345483) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1556650) (lf 94563771711528) (lf 1556650) (lf 1556650)) (node (lf 140202833862875) (lf 17046683720) (lf 140202833862875) (lf 140202833862875)) (node (lf 17249018081) (lf 1071947979906990118) (lf 17249018081) (lf 17249018081))) (node (node (lf 10478164980977407000588) (lf 918820090991050776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125358017364100) (lf 864785690750517292) (lf 125358017364100) (lf 125358017364100)) (node (lf 9003074085041039229092) (lf 8634112170965712289876) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211569) (lf 828755799320117260) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 14227767320) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 128654404042796) (lf 7449731143) (lf 7449731143)) (node (lf 1071986469458690218) (lf 9150639028225121796196) (lf 1071986469458690218) (lf 1071986469458690218)) (node (lf 3457383) (lf 8560027928508030550048) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 8560054952304818077732) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 15301640216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396576851988690042896) (lf 981896874993221684) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826438324271) (lf 134704671031384) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835717) (lf 918828891043889196) (lf 8560289158177139441734) (lf 112711552835717)) (node (lf 16040468655) (lf 8633995046589074866204) (lf 16040468655) (lf 16040468655)) (node (lf 15034163412) (lf 8486529200181396406336) (lf 15034163412) (lf 15034163412)) (node (lf 136905775456473) (lf 101165137199126) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46732801187861) (lf 123151745466379) (lf 46732801187861) (lf 46732801187861)) (node (lf 2089151) (lf 1008911876090232872) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600452128) (lf 119860458373196) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211535) (lf 122058139828318) (lf 3211535) (lf 3211535))) (node (node (lf 10805829787) (lf 94562832187416) (lf 10805829787) (lf 10805829787)) (node (lf 57730333810761) (lf 94563771940908) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726941351) (lf 1144037459110920278) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211591) (lf 8560199054298754662412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3539327) (lf 972878685722574886) (lf 1089541)) (node (lf 11745468587) (lf 1026906483658653724) (lf 11745468587) (lf 11745468587)) (node (lf 14295916739) (lf 1144030862041055284) (lf 14295916739) (lf 14295916739)) (node (lf 958563) (lf 1103503965503078436) (lf 958563) (lf 958563))) (node (node (lf 1695889) (lf 119855827861556) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 10469687324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 120410684874907) (lf 1026937269984591944) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007709) (lf 792721504474628128) (lf 1007709) (lf 1007709))) (node (node (lf 86871553228934) (lf 14630469643) (lf 86871553228934) (lf 86871553228934)) (node (lf 141300197744801) (lf 1026937269984591912) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564843680) (lf 9150639015030982262860) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522841) (lf 1044949471886901328) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293657) (lf 426008) (lf 53330676293657) (lf 53330676293657)) (node (lf 8634004080183119200394) (lf 8486457131592242069548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500738633) (lf 9371954915616207143002) (lf 66527500738633) (lf 66527500738633)) (node (lf 3391829) (lf 8560027921910960783380) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 1105944) (lf 891813893100847152) (lf 319495)) (node (lf 59926403915789) (lf 9150359765465805717532) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098997070630109332) (lf 1053965465221333044) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2023651) (lf 738667313829806092) (lf 2023651) (lf 2023651))) (node (node (lf 5436088337) (lf 1144019866924613643) (lf 5436088337) (lf 5436088337)) (node (lf 16577405095) (lf 9371972895929856196636) (lf 16577405095) (lf 16577405095)) (node (lf 1826911) (lf 1053965465221333064) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 936838891574001700) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10671579283) (lf 1144039658134208523) (lf 10671579283) (lf 10671579283)) (node (lf 15235342531) (lf 15033172008) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971941) (lf 8634058127770183745620) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408169) (lf 828750301761896460) (lf 3408169) (lf 3408169))) (node (node (lf 2617548835) (lf 136347495497752) (lf 2617548835) (lf 2617548835)) (node (lf 14027432077) (lf 9371927868729675431980) (lf 14027432077) (lf 14027432077)) (node (lf 109412288176133265261412394) (lf 8634112177562782056544) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375457) (lf 8560027923010472411158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155211) (lf 105562176487464) (lf 1044943977549987910) (lf 1155211)) (node (lf 792728653582860428) (lf 8633941003393546321948) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287348761) (lf 1053947873035092032) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800663) (lf 738671711876317204) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570207763) (lf 1008918475777507404) (lf 5570207763) (lf 5570207763)) (node (lf 12752076954) (lf 11543085096) (lf 12752076954) (lf 12752076954)) (node (lf 140202699612367) (lf 8265096220299510841420) (lf 140202699612367) (lf 140202699612367)) (node (lf 3187075) (lf 936842190108885034) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 1026906483658555416) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 94563771777068) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 9150639019429028773972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 8191120057635816423436) (lf 3391797) (lf 3391797))) (node (node (lf 55528894308389) (lf 123151745466392) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966989007) (lf 139649520484396) (lf 14966989007) (lf 14966989007)) (node (lf 7315742821) (lf 128658296356966) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 8560081971703559094304) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 8560081973902582349860) (lf 1335429)) (node (lf 15503581351) (lf 1144040757645852696) (lf 15503581351) (lf 15503581351)) (node (lf 123709085556881) (lf 1053954470104891444) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407411994799) (lf 1103472078591655956) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7527046280383705464964) (lf 94563771711499) (lf 8191327260602071187536) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 954848888681562140) (lf 12819226791) (lf 12819226791)) (node (lf 136354476007636) (lf 126456722931776) (lf 136354476007636) (lf 136354476007636)) (node (lf 141303956185273) (lf 999881589775908886) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85771907383428) (lf 128649974693899) (lf 85771907383428) (lf 85771907383428)) (node (lf 17114325151) (lf 5771952168) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490649) (lf 8634085144969901506636) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326223) (lf 972881982244192318) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 1008900880973791256) (lf 10671579287) (lf 10671579287)) (node (lf 58829979623499) (lf 918828887755554860) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394278) (lf 15435874390) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408201) (lf 8781695091172493295628) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9463472261) (lf 112159246352395) (lf 7969885243834116915238) (lf 9463472261)) (node (lf 15772000427) (lf 1116978477548240924) (lf 15772000427) (lf 15772000427)) (node (lf 981901281160872082) (lf 128649974693940) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 974931) (lf 1103509463195516966) (lf 974931) (lf 974931))) (node (node (lf 1302663) (lf 125351036878859) (lf 1302663) (lf 1302663)) (node (lf 105564995960976) (lf 8412697168098940895260) (lf 105564995960976) (lf 105564995960976)) (node (lf 120410617757850) (lf 123151745466440) (lf 120410617757850) (lf 120410617757850)) (node (lf 2105581) (lf 936836692550746144) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233365) (lf 1026943869403299936) (lf 48930482233365) (lf 48930482233365)) (node (lf 141300197630113) (lf 1117009263874179112) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181475939) (lf 9372062994310682837068) (lf 7181475939) (lf 7181475939)) (node (lf 3391773) (lf 1044957168468295774) (lf 3391773) (lf 3391773))) (node (node (lf 123705863954589) (lf 105558888153112) (lf 123705863954589) (lf 123705863954589)) (node (lf 1679437) (lf 9371900847131911159852) (lf 1679437) (lf 1679437)) (node (lf 136904835916005) (lf 9371972930014716657754) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539285) (lf 891813891221798932) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 139646432641035) (lf 1071957878195994672) (lf 1368199)) (node (lf 11068532857727317475340) (lf 918820090991247388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 47834326425623) (lf 1053967664244621364) (lf 47834326425623) (lf 47834326425623)) (node (lf 991349) (lf 101164466110476) (lf 991349) (lf 991349))) (node (node (lf 11879456909) (lf 123154362794056) (lf 11879456909) (lf 11879456909)) (node (lf 104465954029718) (lf 9371999917527620468764) (lf 104465954029718) (lf 104465954029718)) (node (lf 69825498701903) (lf 1053967664244621384) (lf 69825498701903) (lf 69825498701903)) (node (lf 1153061708850118878) (lf 1071946880395362340) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1286173) (lf 16644104312) (lf 1286173) (lf 1286173)) (node (lf 15369609411) (lf 1144039658134208552) (lf 15369609411) (lf 15369609411)) (node (lf 13134604257418382426148) (lf 8412724220483030745172) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3309867) (lf 7453223273088327909388) (lf 3309867) (lf 3309867))) (node (node (lf 6644097059) (lf 13690830872) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 9371954890327439704108) (lf 5436465227) (lf 5436465227)) (node (lf 131407546245291) (lf 9150639026026098540640) (lf 131407546245291) (lf 131407546245291)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155085) (lf 119852807553035) (lf 999917876880851032) (lf 1155085)) (node (lf 1062946280693858444) (lf 954848888547246108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287332425) (lf 9371864829330008408128) (lf 53332287332425) (lf 53332287332425)) (node (lf 2040055) (lf 855765302188163092) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 13691314252) (lf 10134659219) (lf 10134659219)) (node (lf 1432179870104141854) (lf 4832264232) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1144037465621479582) (lf 116561923440716) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3318163) (lf 891809492369981488) (lf 3318163) (lf 3318163))) (node (node (lf 87971467575436) (lf 1116978477548142616) (lf 87971467575436) (lf 87971467575436)) (node (lf 56630687899719) (lf 11543150636) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798918) (lf 9372062998708729348180) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522869) (lf 8191147079233580695564) (lf 3522869) (lf 3522869))) (node (node (lf 125905692565637) (lf 136347495612440) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 12885426228) (lf 16040714443) (lf 16040714443)) (node (lf 7315693613) (lf 136355146301546) (lf 7315693613) (lf 7315693613)) (node (lf 3285391) (lf 1044936279357980704) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 8560199067492894195748) (lf 1597575)) (node (lf 57727649128487) (lf 17046683672) (lf 57727649128487) (lf 57727649128487)) (node (lf 1008921229322190992) (lf 116554004594740) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140203773452463) (lf 1103500665894404116) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 253963) (lf 1026915279751708683) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 8486457122796149047324) (lf 35737416622125) (lf 35737416622125)) (node (lf 104576584825608357357961290) (lf 9372062987713613070400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445854497302812360888) (lf 101165405634586) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 954848892909928580) (lf 136348502523990) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028256) (lf 1026932871938015272) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490593) (lf 8486529206778466173004) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162391) (lf 972886380290703430) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 1144008871808172056) (lf 14966579351) (lf 14966579351)) (node (lf 129206509478091) (lf 8633995055385167888428) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870067985174806694) (lf 1144042956669141078) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342667) (lf 828747003763834900) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 2684551179) (lf 7969786166841337839658) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 7527046286976412385308) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400632852) (lf 1008926169741606964) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007667) (lf 1071967769841221706) (lf 1007667) (lf 1007667))) (node (node (lf 1695903) (lf 1138740) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703204) (lf 9371927859933582409756) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869901) (lf 704584) (lf 6241869901) (lf 6241869901)) (node (lf 69826438225983) (lf 1071944681372106784) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261056276323049492) (lf 15033171979) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 1153027619828400288) (lf 125351037157416) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789635) (lf 1035944469373567060) (lf 15369789635) (lf 15369789635)) (node (lf 3522845) (lf 7453160222693544607756) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454609) (lf 12885426200) (lf 123708011454609) (lf 123708011454609)) (node (lf 12249124504285601153036) (lf 11543429164) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 136355080093924) (lf 9150639022727563657306) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359067) (lf 7969849205141493235732) (lf 3359067) (lf 3359067)))) (node (node (node (lf 79174032212100) (lf 85770967367708) (lf 8781623053369664536624) (lf 79174032212100)) (node (lf 130304007577771) (lf 1026906483658752028) (lf 130304007577771) (lf 130304007577771)) (node (lf 103367511432038939215151126) (lf 15435874356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2040053) (lf 936825697434468364) (lf 2040053) (lf 2040053))) (node (node (lf 14026940553) (lf 1105992) (lf 14026940553) (lf 14026940553)) (node (lf 135252682260630) (lf 94561490010152) (lf 135252682260630) (lf 135252682260630)) (node (lf 69825364418591) (lf 15704342600) (lf 69825364418591) (lf 69825364418591)) (node (lf 1148553160883421374) (lf 891803994811842598) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 18143888187405) (lf 85764591550488) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369609349) (lf 1117021358502264872) (lf 15369609349) (lf 15369609349)) (node (lf 15906709733) (lf 9371954912317672259668) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 7305658327697637818380) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 1008922871206674456) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 9150611975841031946284) (lf 5302214727) (lf 5302214727)) (node (lf 131407411962027) (lf 9372063005305799114848) (lf 131407411962027) (lf 131407411962027)) (node (lf 3424613) (lf 7453250302382673575962) (lf 3424613) (lf 3424613)))) (node (node (node (lf 81000834017446539126980612) (lf 327691) (lf 7674755370644922777670) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1053928081825792028) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 981890277923536960) (lf 48933972287513) (lf 48933972287513)) (node (lf 2039929) (lf 972858892500008980) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1026937269984591883) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 119852807651368) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1053954470104973388) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 999895883427070000) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 105557411561496) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768159698950) (lf 7527136367765052981292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 14630469718) (lf 128108608643239) (lf 128108608643239)) (node (lf 3350935) (lf 1044936278015803404) (lf 3350935) (lf 3350935))) (node (node (lf 125355399856260) (lf 1117012562409111576) (lf 125355399856260) (lf 125355399856260)) (node (lf 8781650092566125297862) (lf 5771952180) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726061) (lf 134704670924888) (lf 15906726061) (lf 15906726061)) (node (lf 3506547) (lf 8560199065293870940192) (lf 3506547) (lf 3506547)))))) (node (node (node (node (node (lf 548875) (lf 3449251) (lf 828753601907441700) (lf 548875)) (node (lf 10846892702916925472774) (lf 1117015860944044056) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388905489) (lf 139646433034292) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 16443179144) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 94561490010123) (lf 8781587036667273412678) (lf 112711552868493)) (node (lf 11879702699) (lf 8043699236229295472668) (lf 11879702699) (lf 11879702699)) (node (lf 66526426767385) (lf 8486511185782886891584) (lf 66526426767385) (lf 66526426767385)) (node (lf 141303956300009) (lf 738672811387944982) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 46731190542357) (lf 1144030862041055243) (lf 46731190542357) (lf 46731190542357)) (node (lf 140200686117023) (lf 139646432870440) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332555735073) (lf 8412697194487219961932) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 111063023550538) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 136347495235608) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 8633941012189639344172) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108608413863) (lf 1053965465221333078) (lf 128108608413863) (lf 128108608413863)) (node (lf 3506497) (lf 7674755338759085572108) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597587) (lf 3441023) (lf 8781695104366632828964) (lf 1597587)) (node (lf 1400875) (lf 918820090991149084) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 1053958868151468084) (lf 6107603027) (lf 6107603027)) (node (lf 1144045712428351662) (lf 1103509462792863776) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1187975) (lf 116553870114827) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 981870486714236956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066955) (lf 13690830920) (lf 122610245066955) (lf 122610245066955)) (node (lf 1007723) (lf 1044919785072951322) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 1053962166686400523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197744825) (lf 116554004594728) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564909264) (lf 126457528238156) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3408153) (lf 1044946173352017994) (lf 3408153) (lf 3408153))) (node (node (lf 35736342732817) (lf 123151745187864) (lf 35736342732817) (lf 35736342732817)) (node (lf 129207314800843) (lf 8043735273822407524396) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755017) (lf 8634085152666482901082) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244369) (lf 8560009907512451268628) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1351813) (lf 123154362794008) (lf 999900283755282474) (lf 1351813)) (node (lf 26941055082509) (lf 8412490002516081475612) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 1117012562409111604) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023669) (lf 675616919046504460) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1035933476472012864) (lf 3288473613) (lf 3288473613)) (node (lf 12819308695) (lf 9371954881531346681884) (lf 12819308695) (lf 12819308695)) (node (lf 6241820749) (lf 14630469704) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953199) (lf 855774098281185316) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10537361555) (lf 15301927012) (lf 10537361555) (lf 10537361555)) (node (lf 1859779) (lf 1035947767908483112) (lf 1859779) (lf 1859779)) (node (lf 15772442819) (lf 8265123246295321624660) (lf 15772442819) (lf 15772442819)) (node (lf 3211559) (lf 7453178237092054122508) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880453079184) (lf 123151745351704) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13758980237) (lf 8634058105779951190060) (lf 13758980237) (lf 13758980237)) (node (lf 61030076604459) (lf 8486529217773582450784) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 8191327227616722354196) (lf 3277151) (lf 3277151)))) (node (node (node (lf 221195) (lf 1144000075715018763) (lf 936857586492899398) (lf 221195)) (node (lf 130304007577765) (lf 864776896133988380) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106603545) (lf 16643981364) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147495) (lf 675621317093015572) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 112159246434380) (lf 1204243) (lf 1204243)) (node (lf 1556634) (lf 981879282806915112) (lf 1556634) (lf 1556634)) (node (lf 123710025195679) (lf 1144050653250650184) (lf 123710025195679) (lf 123710025195679)) (node (lf 17249018049) (lf 792727002032767018) (lf 17249018049) (lf 17249018049))) (node (node (lf 10478164982626875768844) (lf 954848888546885656) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 125358554235012) (lf 94562832252972) (lf 125358554235012) (lf 125358554235012)) (node (lf 1892455) (lf 126458065109076) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 7305676342096147333132) (lf 3260721) (lf 3260721))) (node (node (lf 55528894275619) (lf 1117009263874179096) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449862223) (lf 9150638997438796218412) (lf 7449862223) (lf 7449862223)) (node (lf 1071986469458493610) (lf 9371999957110039068772) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3359083) (lf 828755800662294560) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 828759099465662500) (lf 1106053)) (node (lf 11745419427) (lf 1117018059967332376) (lf 11745419427) (lf 11745419427)) (node (lf 12396644407632502292496) (lf 1008918473160097844) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13503584176538181550126) (lf 134705744773224) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 112711552966797) (lf 918828887084204043) (lf 8781650087062056714310) (lf 112711552966797)) (node (lf 11745452199) (lf 112160655638556) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007636) (lf 125357211287616) (lf 136354476007636) (lf 136354476007636)) (node (lf 136905775456441) (lf 891795198718820374) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 83418980732527781374738436) (lf 125353386082390) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17114325167) (lf 1026926274868150312) (lf 17114325167) (lf 17114325167)) (node (lf 12986944728738332016672) (lf 9150566957436944203852) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244303) (lf 127555697967208) (lf 3244303) (lf 3244303))) (node (node (lf 10805829783) (lf 918828887084204056) (lf 10805829783) (lf 10805829783)) (node (lf 1477237858288345158) (lf 1053936877918814252) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 131407143297191) (lf 1053967664244621398) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 8781559983183671934988) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 9059893259) (lf 1044936279760633894) (lf 1409392645)) (node (lf 129204361732267) (lf 1035913683047612444) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916691) (lf 119852807929908) (lf 14295916691) (lf 14295916691)) (node (lf 958547) (lf 1103509463061299236) (lf 958547) (lf 958547))) (node (node (lf 1302667) (lf 119852807651339) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 1116978477548617756) (lf 105564995961004) (lf 105564995961004)) (node (lf 122060489244874) (lf 14227767368) (lf 122060489244874) (lf 122060489244874)) (node (lf 893021) (lf 101165808287776) (lf 893021) (lf 893021))) (node (node (lf 18143619768341) (lf 14630871130) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288670369) (lf 1035944469373550632) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153045214162190496) (lf 9371999943915899535436) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244315) (lf 999917873659625560) (lf 3244315) (lf 3244315))) (node (node (lf 87046200935750735069642768) (lf 136347495333912) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8634058124478226456714) (lf 8634031084182186917932) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 66527500738601) (lf 8486529214475047567450) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424597) (lf 828759098391920660) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 196619) (lf 909828291610361904) (lf 581639)) (node (lf 11068262641749675245580) (lf 9371720694350722990108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232775721031) (lf 15033172020) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 747674513084563468) (lf 2023635) (lf 2023635))) (node (node (lf 5436219409) (lf 116557292929096) (lf 5436219409) (lf 5436219409)) (node (lf 16577405079) (lf 8634112140179386712092) (lf 16577405079) (lf 16577405079)) (node (lf 53332690034775) (lf 15033172040) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204310388959) (lf 972867688593031204) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14698143899) (lf 15435874315) (lf 14698143899) (lf 14698143899)) (node (lf 14161633475) (lf 1117015860944044072) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418583777378) (lf 119860995244116) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3424553) (lf 7453205258689818394636) (lf 3424553) (lf 3424553))) (node (node (lf 2885984291) (lf 139646433034264) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323533) (lf 8412724198492798189612) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288167125515646877738) (lf 126458870415456) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3408225) (lf 7010555464011580047382) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1269899) (lf 112155286634507) (lf 1071965575314260038) (lf 1269899)) (node (lf 1062946280693907620) (lf 105563585773596) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882121) (lf 12885491776) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798679) (lf 747678911131074580) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 1008918473160097803) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1116987273641295912) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 8412670172889455689804) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195139) (lf 1044928581165973546) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 1035913683047514136) (lf 88521223348365) (lf 88521223348365)) (node (lf 47833655337027) (lf 981879282806980652) (lf 47833655337027) (lf 47833655337027)) (node (lf 56631493189671) (lf 9371999948313946046548) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424565) (lf 8560054939110678544396) (lf 3424565) (lf 3424565))) (node (node (lf 55528894341157) (lf 125351037157400) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040730831) (lf 9372062976718496792620) (lf 16040730831) (lf 16040730831)) (node (lf 7315742797) (lf 136354877866086) (lf 7315742797) (lf 7315742797)) (node (lf 3506539) (lf 891813892027105312) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 972878685588357156) (lf 1597573)) (node (lf 1035923583015338118) (lf 15704342552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123159329751244) (lf 13690830900) (lf 123159329751244) (lf 123159329751244)) (node (lf 140203773485263) (lf 1103486372243030036) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7527046286980976582794) (lf 981879282806915083) (lf 8781695128555888640080) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 8043735265026314502172) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 128655746220096) (lf 1794139) (lf 1794139)) (node (lf 141303956054201) (lf 1044917586049695766) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 954848892909928580) (lf 1106006) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 589864) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 123158993305676) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178773) (lf 1044939576282251326) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 1053936877918584856) (lf 12819095707) (lf 12819095707)) (node (lf 99739700883462732043010058) (lf 8043699245025388494892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8781695141208057757862) (lf 1144040757645852758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457353) (lf 7305586274501646270484) (lf 3457353) (lf 3457353)))) (node (node (node (lf 10000343173) (lf 9060401163) (lf 8560226090190170095654) (lf 10000343173)) (node (lf 11745452195) (lf 774704901304713244) (lf 11745452195) (lf 11745452195)) (node (lf 1744981) (lf 704564) (lf 1744981) (lf 1744981)) (node (lf 974899) (lf 1103509463866605616) (lf 974899) (lf 974899))) (node (node (lf 1433735) (lf 126452897726516) (lf 1433735) (lf 1433735)) (node (lf 105564995944592) (lf 8634058096983858167836) (lf 105564995944592) (lf 105564995944592)) (node (lf 999919527894007962) (lf 125351037157448) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2007277) (lf 972865489569775648) (lf 2007277) (lf 2007277))) (node (node (lf 10330573015638421454868) (lf 1026943867054456843) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1153027620231119024) (lf 1144030862041055272) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181492323) (lf 981901273039814740) (lf 7181492323) (lf 7181492323)) (node (lf 3440925) (lf 1071984263790706792) (lf 3440925) (lf 3440925))) (node (node (lf 106113677893777) (lf 1026926274868150296) (lf 106113677893777) (lf 106113677893777)) (node (lf 51132727140427) (lf 981879282807259180) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080093924) (lf 8634112174264247173210) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359063) (lf 936849887495585812) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1630343) (lf 774704900767711243) (lf 7305766433879904206896) (lf 1630343)) (node (lf 11068532859376786243596) (lf 954848888547082268) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232641372183) (lf 15301640244) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 855760904141651980) (lf 958565) (lf 958565))) (node (node (lf 14026940557) (lf 126452897726536) (lf 14026940557) (lf 14026940557)) (node (lf 135252682408102) (lf 136349911810076) (lf 135252682408102) (lf 135252682408102)) (node (lf 69825498701855) (lf 15301640264) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153061708850118846) (lf 765703205245239334) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 18143888236565) (lf 16643981323) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674947) (lf 1053968763756265512) (lf 15369674947) (lf 15369674947)) (node (lf 13134604257418583777316) (lf 8486511196778003169364) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3375405) (lf 7969732107153134878732) (lf 3375405) (lf 3375405))) (node (node (lf 11208532131) (lf 1144026463994478616) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 8486529189186280128556) (lf 5436465223) (lf 5436465223)) (node (lf 130307900334283) (lf 9371999954911015813216) (lf 130307900334283) (lf 130307900334283)) (node (lf 3539297) (lf 7674566195271317061658) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42334217805837) (lf 123154362794024) (lf 1044953873154637912) (lf 42334217805837)) (node (lf 3288719403) (lf 981870486714122268) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 954868679890862144) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783975) (lf 891794099207192596) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 13690830859) (lf 10403094675) (lf 10403094675)) (node (lf 1432213955031851054) (lf 112155286732840) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 9371954918371161129118) (lf 9150539935839179931724) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326211) (lf 909823890879496240) (lf 3326211) (lf 3326211))) (node (node (lf 86321998758028) (lf 1144000075715018776) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687883331) (lf 1116987273641361452) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 1008926169741606998) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244351) (lf 8560081960708442816524) (lf 3244351) (lf 3244351))) (node (node (lf 94569074278532) (lf 139646433148952) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 1144019866924613684) (lf 14966972615) (lf 14966972615)) (node (lf 7315497005) (lf 139653681234026) (lf 7315497005) (lf 7315497005)) (node (lf 3309935) (lf 8560181050895361425440) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 8560226089090658467876) (lf 1204363)) (node (lf 57727649128485) (lf 1144050653250650136) (lf 57727649128485) (lf 57727649128485)) (node (lf 123159329751184) (lf 981901273039798324) (lf 123159329751184) (lf 123159329751184)) (node (lf 1144045712696983758) (lf 1103503964429336596) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 385035) (lf 1053936879865249836) (lf 385035) (lf 385035)) (node (lf 35737416605737) (lf 8634031075386093895708) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357961242) (lf 954875276826345544) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812229816) (lf 891797397742075930) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 116558702747780) (lf 139647037456470) (lf 116558702747780) (lf 116558702747780)) (node (lf 1441187619047604256) (lf 1035940071326973992) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345441489) (lf 8634103159368411021388) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211543) (lf 999907978054975558) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 4832264216) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 112161729380396) (lf 120410282221763) (lf 120410282221763)) (node (lf 1908841) (lf 16643981398) (lf 1908841) (lf 1908841)) (node (lf 3391821) (lf 828750302298767380) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 94567060045848) (lf 8560081977201117233194) (lf 11074117765)) (node (lf 1417261) (lf 7822194192156302082076) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486623764) (lf 1026940568519524404) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811091) (lf 1103509466550960216) (lf 811091) (lf 811091))) (node (node (lf 1695919) (lf 105562176553024) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703188) (lf 8412724189696705167388) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869853) (lf 136347495612488) (lf 6241869853) (lf 6241869853)) (node (lf 14093884496544902529118) (lf 747687707224096804) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1269787) (lf 1117015861950873696) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 704552) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1053958868151484500) (lf 15369789603) (lf 15369789603)) (node (lf 3178785) (lf 6125012663782550487052) (lf 3178785) (lf 3178785))) (node (node (lf 864779649745649808) (lf 1144019866924613656) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12249124504285802504204) (lf 1116987273641639980) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16644907238) (lf 9371999951612480929882) (lf 16644907238) (lf 16644907238)) (node (lf 3391835) (lf 8781505944386189901844) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9195012228) (lf 981870486713761803) (lf 8560289146082511536176) (lf 9195012228)) (node (lf 95119232770189) (lf 1035913683047710748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 1117019159478976564) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 972854494453497868) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 589835) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 864785690750451752) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 1117021358502264904) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17249067257) (lf 936839991085629478) (lf 17249067257) (lf 17249067257))) (node (node (lf 10477894764999764770828) (lf 774704900767711256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369674885) (lf 16643981352) (lf 15369674885) (lf 15369674885)) (node (lf 130307766132901) (lf 8634103163766457532500) (lf 130307766132901) (lf 130307766132901)) (node (lf 3506477) (lf 7453232280287582666764) (lf 3506477) (lf 3506477))) (node (node (lf 15235080355) (lf 1026937269984591896) (lf 15235080355) (lf 15235080355)) (node (lf 6375989323) (lf 9371972904725949218860) (lf 6375989323) (lf 6375989323)) (node (lf 131407411765419) (lf 126459138850916) (lf 131407411765419) (lf 131407411765419)) (node (lf 3457381) (lf 909828290133966874) (lf 3457381) (lf 3457381)))) (node (node (node (lf 86321394720901) (lf 1138728) (lf 8191264204709729747014) (lf 86321394720901)) (node (lf 3154468903) (lf 10469572636) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 12885606464) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872496543863466164312) (lf 999880490264281108) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14161240211) (lf 1035944471588290644) (lf 14161240211) (lf 14161240211)) (node (lf 12953575583) (lf 123151745187880) (lf 12953575583) (lf 12953575583)) (node (lf 53332690051161) (lf 13690912844) (lf 53332690051161) (lf 53332690051161)) (node (lf 3514795) (lf 1044931879700856880) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 116553870016536) (lf 4228128799) (lf 4228128799)) (node (lf 113263053914246) (lf 7822284272944942678060) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407277777095) (lf 1117012562409111638) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375425) (lf 7453340366678639755276) (lf 3375425) (lf 3375425))) (node (node (lf 1026915284114751620) (lf 1144034160575987736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 119852807815220) (lf 1712209) (lf 1712209)) (node (lf 15906676941) (lf 81372988219412) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 8191291205416773091360) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p40360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48160138368a40703dc015520183da43128ffc18f018147f605480ad09f547ee01c90e2a3bb0fdc2ce4711817a4772051c7110145016601a805100b147e601c81c88de300343788078a3ef038c8c1c3ed01811fde00686f18de21c1a385d18300f9018601d80608ddb028c376870a8e27028c38987c90fee1af4307515f84fe457a3cdc8110f3547d6038828701810ebe03983ae8ed3028c3b48126876701cc1d9519796b22d6c3048b60830b06140339196a3e702b405f82b0a3e30a5c31251ef87da13ea8f6c0ad056947ae14c8624a3d30a4c31246f18ffe1bc28f3c44b0929479605480bb05610be635e82f88ef3028c38887f50ef20bd28f1c0a30e221fd43bc82f8a3c3115c8c551df8e16028a100c2010411477605d8624a3b70bbc16e51d98fea1de28ebc7210e5d45b600680a322da1bba3aac7c90ea94756029812d03360b5a8e9c0f5239d474605f841ea39f014c0ce812ca393014c07a91c8a39b076413851cb80a647260c7812ca38f0c8c15a5183a306028a8e2c03f04be470e0ec81f68e1b1c3405151c1a35a0c828dfc0d5055946f633e82e0a377011c0fb51b9897210a4267849ea36f133c6e551b3817646ca114c0690451468632a91a0a25f0a7c190474fa25e1d3a8dac7210e8146ce05482b4a36315840fe405d80a200dc02e51af81be0ad21bfc05707d60d041bf47098eaa1f2438451ad900a1e0a37cc6f90f5146ae028803b00b946a68d4810502122a7a8d4c9e3021a25c28d3c681234b1ac4401881710291d463fc87508dff1bfc3d951a38842142a8d0c6650d01467e41287bf902e1efa402c8071009467638980a2a3371eec3ea882a8f5b205c3d646c38cda134c36146fb8df61ac28ccc3ef0c49208641188212289465e077918aa32b0fbc0605193815a18928c8c07306860eca8c7c03922191d263ff874880bf014401b805ea31b012c092518b8096028c3b4812a8ecb196c15e91430d011c1638287650549462601b81c8a30f204438247638ec60a92387c7010d851bce32a87012289082e051870f0de61d24105433d83760cf28c2c0a300f6460e385880f0e051c56063824705491be605186f90e291e4e38780a28f1f1ffc3c7474b8e961f243c95181867e115c1be517f942628748bec609142d45ee01c90e0a2f301e415191778e0a1d964088764a2eb01cc1f480c0a2e71da405146f58dea028a390c7ff0e411da639087ff0e1d1bd6388858302490a9e0518713054e1bd43b4471d901e1c728b8c1ed16e91cc63fa8730a2df060c092516d90221c328b5c73f035d016606880588e33204438c51698dea1d2a8b3c03500b1459641287e9902e1fa28b1c28b22c3035415842018e96028c37a871283f307e400a8200a2bf0744103476381461d8c407870aa2bb014401d805ea2b7112c08d51598cca1b048abd0b10cfd455602b83410705454e00b802903ed016e01d805aa2a319ac360870190421c04409c8130d61453e1fb84faa1671994859514d83be194a37fc6ff1015452e33086b8a29313140d2850aa28f199c2d3867ea28b1994898514390061db640b876c8dfb201437e878306351e9614d831a8ddb1bb43d2840ca28319bc1ba845aa26702fc27c450d8d6214348998814a27f19d432e86e705be1a7a89ec787063944ee87c802aa27306b418e51378a1244d63d69133902e1f3a898c6a50d8544be37e8782a1f70afc3b7c6b121f61dba341c6550d05422e234837521151ebe40387ae8f7b1ef44118732a25b19c436b472b8dfe1caa895c4711e3944a63d5912790461ef2892c45b0f561ede41187b6a247201c3b75121810a06e40ba511f83c20a4c11e511d851e08f288dc5090843201440387d0882f105c0568420a2331b7c34e51178cb2118c212843aa22b004c0138362a2270764175511185ce0bac03881d9052208f2887c30105cd4436028805ea1af0d2486b510b80e60fc41a483b2a213442479483891e391a8e37286a2a2130e34796838b1e35441e08a802503f9441605480ad09e5440e37186b8a20302b405e81c0871b0e341c38f208e47015c1bf45838fea1c8a2bdc57b0b06194a87fc0b3017200aa87ec6b10fba43ee4038818a1f3076c32950f780ae0fc41bf50f58d321252879c3fb018143c607c8434a1df0fb4876c19309e543ae33986a08393036487041c3839202a40e150e98cba1a8a873c65d0ce21a7a872c51b07da107a871c05100bb036c02e50e180a2017286fc0df0565437606f832f0569436e33886770b6d43661468626a1af01cc1f883aa8a4b149435c45198a321ae286ac3ed083e02a427b50d38dd21ae2868c0730686434227ac3eb0703015c1a0838089e313d405e84f080b7014406e805aa1a30f041f483aaa13b1ac418d8815102e1e0237dc8190dfa1dbc40a86fb10064272867c64b0d71433625e86a9072a17bc865c49d21931ac43de88231025431e35485ef072a1732862c6550d021544861c8030fb7205c3ed50c18d5212f42fb90bf84a242f6358875d0ff2206a85dc64b2173180c35c50b78d5212f41ca84a2a16b12e424f50b38d021b04858c801215f208c41050ad8caa19a42398682a15703fc0a950a9a14a3564853c4651b11429623584771a81428e32a85b309021a12850c42d085e00aa84fc655213b1a0c31b82bca13712e435484cf0852127233fc6550cfd) (q (ReplayFast.packedGroup 6 0x4bfe215844ca5fb17b495152fb8c82153a97cc7ad0fb6153c31f843aa5ef131c1de52f589b21292979c08f25e3052c0bb52ed8cca14ec1d184af25da178a977c4d308d6142a976c607099a1afa975c7fd0fca173a974c6510aca011c1a28362a5cf1f243ab52e5846a0baa968c46525a210f2971c53b0bc54b860dd8338a5bf0bbc17352dd874612ba96dc73b10314b663e78508a5af052c25852d58a7e00aa969c4d109414b463d992cf90161a0a966c7af08794b2e3328682a593197c91552c7900a10f431a8682a5874b0c15f52c58a7e14f4015529b898a4a6a961c6370d054b061ff8508a57f11dc21d52bd885612ba949c4bb25254aee8d6831ca57306e40da80c0a56f04340b252b58ec20952959c465253d4ac63f287fca55f0bbc18e52ad846a1792955c6b10c621a0a954d1a50cfd4a9e11a82e4a54b076411e52a380d601a494a52a18db21b5c172829307f6188a94fd1a50d054a7636882e6a537019c03281a902c54a668dc87c1252f201434152958a6a173a949c42709454a4603680d301814a3e00981f6a51b0104049505b808607f27e7c18b03123f3a7e8d05b030e3f428c1c19301c2460a38ec71d0e054a2e32f81fca51315042f1528784f60c643bc5285806a024a941c06f09d21394060801902a54a0625490aaa4b717e492d527f856202fc20d527d81c60ac2914c549245149ee24b84f2a4f30fb427c507da4f20f641f1907ca4f3424c1eb907e869b0d341a58652a4ef44241b15275866a1ae2939c0e3056949c628d81c6a4df009408a526d8bf617a2935c749040d49a614682aca3ff014c8ff5267817606fa194c329051646ba932c191037d0bfe17f80c0a1e7067c87952638c4e1894930c5410bd11fe602887f8a4bf011c1b1437ba2120d9a005c20900160dea92ac3fb24a943ce14c90f2a4bb0fdc1c0525b8a7617a238dc71b0e0d49661a0925787ee1c8a92ac6d32489494e7c0856d1f1949461b385ff07a5493e01481fca49b1a642e0524b84d61ae2193c3270d7149261a08722a48f00a41b251b58d321242280c50108a206bc8da81268e2f1c7438b516b8f1645aa922c2990c4d490e88981f68e7f1cfc0d85241a1f207fa91fc3f9070148f62fe826ea4771e2435852398bf61ae291bd0fd0aa948d601281fea46715841b346458f761912918d1270939488e1648652a3bf15840fc518181ae0f3404a51798bfa09c28b3c6b122b31e2418e5109868e441e1a28652a1cf00fc13583d1012942d636f90e6a16712f43ea4823806e438240fc8190fa6142240ac2790432031c0188247102920760708418903703d409647058e0a01e240bc03d02de488a3a5c74b06f5205603291788e1701943854201809a0802105c04d04151c3e352870e830b0a040c2481187be4602379c6a50de5203e35290b2900f167c88447ff8086441a092c17d02491fe606d91668feb010c0fb47ed8d4a45622e8c6a70ba1173635385cc8b9f1a9c2e745cb8d4e172a2e4c6a70b91129635484a489431aa4250449d8d5212722a9c6570aa5155632b85548283019c0a04207809a081a03ec06500f9050e033814286f7013c1bd407980ca01e21ccc06b07310de6027837886fb013c1be420d809a0832104c04d041104ae025812a824f012c0934129809604a21cbc06b072d01ee032807a8583196c16042bf8cb60afa161c65b058510fe32c843e8887196422144418cb2110221ec65908790af632d82bc8d03195434046bf8d4a1afa251c6a90945127e354849e8fcf1aa485a46858caa1a1221dc65908751b0635286c08d8b1a9436245578cae155a2a7c6570a9d154632b85508f73201c3dc4729900e1ca23eec8070fb91f5640b88148f3f205c3cf4759902e1d6239ac8170e691c6e3ff871a8f17203c8ef47898f161e223bac78b0ee91d863c587608ea71e2c3a9473d8f161cf2396c78b0e591f4e3ea87d28f8b1f543e247bb8faa1eea3d9c7d50f651e8e3ea87a28f331f543cc473b8faa1cea3f2c7f90fd91f7e3fc87e48f431fe43d047978ff21e5a3e5c7f90fbd1bde41186f68f93208c3f3477d8efa1f2a3d4c77d0f511d163e487448f8f1fd43e347438fea1d0a377c8110ddd1ac640f86b0903320743584815902a1ac23fec81b0d611fee40c86b08c8b1ff432246f78ff61912006c6f700191bbe377800ca2bf01348af516f81de012c8b751b98d5246e2361c6a50d85447e038911ea23b01c488e51198cba4462351c65d0d4543ae32e90eaa1cb038487243ab80e60eaa04cc06d0131025603680948acb197c2b243ad80e60eb21d8c0730761085e02a8216847b01c411e469b8cba1a6a226c6610899024e0368092812301b4048409780da025a096c05302591a7632e869c8d431974350469f8cba1a7a855c06f2155054e03781528707015c1c150f7869243da917c03b039148b637086b8a45717fc35c52298a8e00aa913c3cd083548963b8875d8ff21d720fdc3330d7217fc0fd522381a6488603680930122070490e81bea43f180c13742a384f6032c18c82a2a43b1ba485c50ef8a3643ba90dc521038548660c9851703810e1602b8384a42f064c27d52158d32124a909c5172423064c27c520fa20213e2906c0e108351dee3e4877a976f134c5db479d8efa1e72905c065018e091c0188078824b03a40978124a41309cc903c0d50569) (ReplayFast.packedGroup 6 0x14475b893b035a2322a28c0511e5d513e212843aa89b015c02a805128970e1c76e544984323beaa23d3b105792316462884100a25054794490b9d1604c473848419082511c485848311a1511e236847111a92106423884108d22112a20c0b9016a5102a22c05700a601447978e9508a63c7aa21c453122d510633884f8a86b3c2c0998e8c918b02e405a88c509f250d2a1ed43d1ce6014c028943f825e3a32a1ec0511d5d50ee748812f1cf550e62fc83aca86f0b7c0e3543580a25054795543380a6014474a8eb9025e39faa18c877035a21b2992d3250f9950be18d942d8f1220b2a15c2191dfd50a630181fea843052c0b9541f8eda0afa45fc8d5108206b445f4935921606b446048c5a83e1a6416f86710172029ca149421118a24d420f884100ae01540288f1b1e5a3b7c2b685b110962126a0e8848926b015c02a8051035a2354a0a8f1b1e5a24d476f48c58172029c45f841f00ae01540288f1b1e5a231476f5421816a029c0e380b9083e5082462c56d0b62231ca0e88c4926b15b42d88939283a24d2a14c0b5014e071c028883b10ee21b40d694151d69509e05b80a705695096180833aa8470154029830d05b950860288eb4a83f02e4053841f00a23c22a0ec05700aa506e29c8598a833003c00d81fca82f15c477a46458cde19148a054158172029c20f541382124c82100c2790401504632881e2a81f0654096540d85060822a05c0bd015a071aa04c6130a82164aa03c3c7280b0d0c1d554038cf21b5a776c23f048608f477641438936050a17cc18b050a0be29a2c27726895006025818923394ffe1a88652a7fb029c0528343008a00aa9fdd2bb0d094fe60de84150a594fde1fa85db06a20eb29f7c6e10cd2198c9f78d7d09ca0c3436c53f5872612ca9f7c30d27dd4fce95c852ca7df19a431a86630cce365437086d90dae13ac27486070c3a18446cc84971236245c17282e7044e04fc9f78cff216e431c9f8c7e50f854fbe060841527de08f4043860323220f4a9f7c0250426308e09682dc935326a4611896d02122a6a611c105021a277a4d4c9a914ba041c61147bd90061f6c2a741638f7a058a9f6c6670cfd4fae226842d06c94fa633a85bb0d354c36986843f0c7e190c2aa93b1057d4c363d887b50f961dd498653e78c820b029f2c5350a9d4f8e31a863727294f8633c938986064e229efc19126814f76332867ea633130498c53db82ea05cc01e8094a60f15940239306877f1ff43d083bea7b3448c3ee92fb057d4f5e25c84d109394f56301808f04e148160099204a7a717d40f5829f04ad4f460208098a4c301cc0389260a79f1b9c34e53cd8caa1204262929ea09341247be824320a54f2e3db845ca4a301cc0368023002249429e4c4c9020e4e629e3c1eb0aad4f16039806f096545b619f916ca7874d0c28553c1804600441b353bf8f6610ea9dec4c7253d4eee1ca909aa77313cc36d4f9d8c0e1b0279ccf9f1f3a056479c53b7857e1dd44068682a58f040496353b580da01c4138826d0c024e029d9c55127631f2c3b853ab80da01bc9d553af8a6a15429d6c07300de139425953ab837605d2963c4c10caa11dc40c87fb0f664b1a9d4c3950b914e9e036801f002201bc9cf53a5872a12729d1c4792743109c21e539f823605da9cec10102ed4e6e039806f27194e66212846708794e5e1ca85cea72b10f49c9c2bf27231dd43da538f80da01bc0ba538d885612d29c5c011004207da9c4c6e30db14a2e036801100e20084881928b04e54e1e3fe87cb0a9d4e163f285caa70709c405880a505694e06008802103f94dfe95885caa6fb107c1e9537b89a2127a9bcc0b1014a0ac2966d2cd0ff54dde982843aa6eb195433f88030fb61f5431c8550a6e70a3c0ee8216a6e30a249b1536f80820252126c65b0eda1f5412682c2a2a31a942f8860922a14db6359936b83c2194a9b4c65303c20baa9b3c7bf0f9e142a9b2c06904ee46729b1c1d7042d107627c80a908394d8606f82ad865e0ab29afc0c70196392a9aec66b0d814d6e06f9359832203029abc3c50d714d5606f9353832603029a8c28705614d3e1f5841aa0af0cbc192905686ef03bc0c1804b0e1a1e4c8c586ef0e920ddc106509f863a1e043c1876d100a427a410c82110014d368618680a33f14d42aa4e65808e0dea378d341018201bc17545c7809601ac2e38e651e463b9474180c7005e090c19f81d101d21bc23ced19f093d00363ce800ca69709041145349877201ea9a2c24326894d1e021811aa68b01e438482288283060c0778140a6871f4c40c534180e20a44060533f8bf617923b4c04b0ed146c602391b0a67b011c015533b8dc21b5299cc543266f19ec3295311817e02b410b801521c145ce1f89310825305f48b98128a66b172c999c2ef2663089c172532f84d20ade06a8094855f0adc05582aea65b448c3c1532b85f60b9226dc4db0c161afa994c08f02f14c9e6338b030b5e315a992d0af0d7d4c8e2998550a6431094230843ca633109498c531f89a61b0c98ec50b26371f4c415531988c21b0c21e87af104d4c5e2d7867e823f1b9c35c4119823e004c08c531589c60eb2989c48925fd4c461a48384a61f1f743f5530d85820dae320855486c30d8400b836aa617035c04a530980820f1c983c34306c54c163d98818a6071344980c4b90a15))) (q (ReplayFast.packedGroup 6 0xf34290856d1cf239147358811067e03143c687910f1e1e6c3e387930732138414185c30d761894741488381e2116441c888303aa103c079845708be167c34c83910f2e20247ccc685123903cea35805301e63e62207c1d5081d43d6a3988f5a84e1be619886b8881f014405c80a723cd0756078845907c6220c41c805107123a048a1835903aa13f487a41d580a245a41ac81d500a6399c0c483b50092103c0668e6b21ea148c47a440f8df2103a8b4c06500d639141e38e78a2871164441838900a23a04926883888b3015c02884591ced3b5e191942688b3116441c4e0b8dfe1a126ffd46b01e5252e3ba82c29127147c35c488390720144441844b1ce5220e00780510032046c739487b8cd21a0a103c1cd0432081a41fc68122860afa41cc0f100ae014c02888391e3a15cc749483981e2015c029805110723a3c22889169073113c48b48338ae6399a385c0b728d65054939812921a5115602b8051100e11541c38f2c8ae7115c48b445580ae01444038f3083a717d40f782c32762155a094c0b9014e252a078c57308aa03c402b805100363b5c40391470252074c790946f1d921c2c374942710f63bd2385c05100ae006ca378ec900a63a3c7048f1b016e012400e800f0a5e1ae42ae90dd06ca3bd41da935707a2180c06782791e3239641ea8031048e0dce41c870a8253451c02b8051100e37fc05b805500a6012400e800f003604a47068e931dc23ca479883d728de3b3c0e688330a5e1ae42ae90dd06ca3bec1da83d10c06033c13c82191cbe00c41238373107320fc0918892906701540288ee1039a014c74980490dd21474a138eb71df605f406682790432081c3a488390f2504a68a3805700a2201c6ff805500a6006c1c38edf1d223cb4229946f1d9a382c37486e10dca1474a138eb51df204cc10c88831102032c02486652342200485786bf22620f9418c883302513bb641091a09c17014470580b7003a003c00d852f0d72157486e83651df20f4430185fb11263bb472e514780ae014481acf051e160e1c7844ed78172029c76b841a86e71c2c03e83730e0e1d24104487b843221ea76bc4550ae637fc1e5946b0a3139fe338869a9ceb0154028827904ee3b5a734c243048e3b02701c6110dad37fea22891692970f2c20d491f84861c2a46bc14b05cd1bde25d93a08ae71164078456f803a003c1b385ff06c5116600c800f22b511568a3893a86fb18dc15f41d380ae015481a944d206503c6078805700a239da079c51f01e60f2c35c40f38172029c20d40f180a239fc078886d1082124c73e40f180a2015473780531cce39cc05c804928f639ac0be947d1cfa144c73d88d707ae0e24066869901e20dd422a845901e607540e9806500d6019c7228e791cd212aca0341d580a2015473780b7014e0a0413c8e75238e39c20e9c17d233a45a410640f380a239f473986991c0601547378dff039a07540798e6d0fb220042b085530cfe252a079c1d503a61bda078c0511c06015473780531cce37fc0248837123a520448f82810f26462c3c7800901e203cc1be85730ade51fa48fc0511d0637fc48f54818ae20a0c3c9878f06fa00248c5547f8cfe1bdc400547d8266114c422547b8a2e146c73e83871cf5247e73a880f0da6247aa3cc6ff0cfd479e20f8e7a8b071e443c785830f26000c093514789fa21b48f3886d128e02e40538051083e124c794484b8a6a17b42a8484990a61a0c8a386850cc6212c2cf85ad109151de29c8564a85750ac77154758f32202aa39c0b7014e170430082b0a8e314cc2a7546f8ac2416a2cdc76d0585165e2cd864d0b2d51b605a80a7038d51ae00e800f0cc2197c1b35233803a003c91954698ac2506238dc15d0e35519e321863708b523d632f86b90bfe23d2a32c55d0d71518e29a87bd0d09518633286bea8630e8c2f14129850204a24a3c86d128e479e24084691239251e02b890300a250c478e490390da0e1c1c489550d0a200c3d689471206130488b8916928f251c436840511ea25461ac85c0928f21b44aa8389070e1a1440587d310061f6c20288f5016a029c0288f0f1e6224d48f38e8128c20d644a3884d025e517428581c70d5e0ccc2a7914b0a6a2542a30c05107120e1c798886d0915517e32782dc872f0cfc1cb5459900639263b682bc82b339247358e4502b239a2724ce491c96056c74d4e4982ba055c72454418fb607bc2fa8556a86321b424948c9816a029c0e3943c8e3701ec38d810e906b0144032806b106a39541e38f0690db2324436868d0d32015402982da9273015c0288f0507123c3a46bc05700a23a041c48e76918b109421f87ad0f9e22fe260850a90db21b405a945b014e071c05c8051117e3ae4a2084f900a23aec02b8eb100aa3aac2b680531272235a45fc86d28b622fa436c0b528b6213446280b900ae01540299459288213e443689398b361b4c16e493580ae014c0288e9707123a3a436c0b5014e071c43689352862517249ac0b5014e071ca2e81ad126a231c49c545d80ae014475d83891d61231e02b805128b921b602b805110da2304463945d8b560dd479049518bf6254288cc67122314f1e2fa93c6a87b0144a1e545b80a623249e786990d1a015416d53cf8cea0b7c9e7545980ae0144a2bcf1f28ab0e2479a54538c021ae2464c841227e213405a80a7038e) (q (ReplayFast.packedGroup 6 0x3a409183d708b2101c08081af016a029c0e287210e4a068470680551dc2012437a8189128e21b4461893f21ea22c443b8efb0432427a392c05500a23b8405b82790817437477d440780a2383420584070192033c4768e5f1df60f4447a41af80a202d40538459038a1c8470680551dc201241778281030e06bc37a80cf11ea3bea390c06500ce397c0b58ea488b301540288ee100920cbc1928efb1e2a09e40678187105e1bd2079c123024e02e405380f3083d0c7e3e9878681e7014428d80f31e5d048e02880f1025e3adc706807b020202d40538123038e0ccc19286b9035f015402981ae824703c4080807b00a204bc75b8e0d00aa014c0918333064a1ae40d7c56f28be1132091c12700a203c403d812f1d6e06bc79483d708aa015477080b7016a029c024801d001e06fc0aa820d21ba157477d836504f2033c1da83d1122e397c0918065005e4612106c12700a2383435c851d0ae63cba0d7c0511c1a04a4292941480f703c402881af00f608340988f0a841b014c0288e8c80f701440298e8d01e204040d7943d024e02d4053805100f6115c7868517038e516c249407b80a206bc0788e07020250f41418f09127201ec46485230d7215bc2ae84890b8101ee02a8051035e03c476d8101287a0a0c784831f1d8a073449c8721003a003c22c807b06ca15741064459835e03c4080943d0376217408288a880f706bc07883b5106a03a4080943d024e02d40538051009207040aa820d07a20f1472a8f07019201ec19f87f6863f01440d780f108b23954032872100aa3b6c22f8101287a068409380b5014e012400e800f07ae0e2449c80c90ac248cc1b283b50e4a23240df85170912055478688c1123a01ec0c486850e0620343c5878904f20a0418f4725801e007449c856106ca006ca14820d80aa01440d780f11c0e0404a1e8053041a1ae222cc05500a206bc0788e07020250f405a80a700a61162390c05500a206bc0788e07020250f405a80a700a600bc0198e551d8a116687386b90a46071c106c32d05a906be02880531d1a049c07981af00a2049c3908f090712451c02a80531e1a145c481886d127e0b541778eed12821b4416d41af80a21c84784812707ae03c40298e8d00923abc41780cd041a204402880531d1a05f402a8edb00921d043c981af050209fc0ab8f0308b23ba2390c0b9014e107c390812700a2148428d8f0b1e1a113c422472180a2014c74681271d5e51f44228f0b08ae144c78647078782106a087c0a7003a003c049836302aa043a2e3d26b0e0d138605a80a7001e4882201c3d106c90f3ea3685230d71043e21b810e841b13f420141858cd2116c3dd92ce828702e40539226824f015c02880f100a638247828e8f01d2050c1068f1d030a3ac4097817d024e1c843a084e10b8e3c6c39280c5079d1c9627e805100ae014c747817d025e38240d7815d079f0f3c72c45c789fa014402b80531d1e05f4074812f024e1c843a087250efa382405a80a70032003c06681af02aa05740ab8e591d3e024c04881530c06125c35c85151e3e0f6426f44038a06251a156c15d0559074603481d10ddd0ab6062807a830b015c028820d1e3a014c74780e90b8e0614a0a8f1a830b51b4028805700a63a3c1928f13030e015476e832f1dea09e415680cf0806462c0c280651d3e05ac72c4403880624ea2e3c05700a2083478e80531d1e20cc07482ad08a306ec17042ad80aa015c0288edd00a63a3c05a80a7243206fc0e08f1f065e14840c48ef51e3609e406783d9106e462a106c05100ae014c74781311089050e078805100ae014c7478f0509c21e4478d81431e3a04c41c6845108de3c7c156820c87ab00bc0ad810e841b14bc02a805700a23b740298e8f1c12040405c80b7016a029c007801b0d7243742b7855d1dea4bfc22693eb04f213ec85d85fb26ae0f44106823d1e3239640c381831dd63c4c74f82430da64a0c44f81550b8d0ab634a8852841b014402b8f1b1c12040405b8049001e006c29786b921ba15bc2ae8ef5089a4fac06790bb076a17ec9ab83d1047a3c6472c8eeb07aa00bc48f414380a2015c3c88f1b09c203c40298e8f01d23c14704801d001e213409781231d62148c28b8f1f10661ae40a186030c020d920a1c3d900aa015c0288edd016e029c156814304f20a0477a90570565050e41c805500ae014476e80b70092006c05187930e6247643a4820d1dd608f42ec85d51e323c8c0a182f91d3e0b8c7894839816e015c028801b00d201ac7758f190bb208f2156c0b7014e015c02880cf055a3bd2106c1d104fe457c10685670b7e231a419c05100ae148c70484890ade1ae2408c72102491e46270805100ae014c74780f10f223ac43cdc12f10991c6e01780c50e351e46028805700a63a3c28d85211e3e114478e44e180a2015c07884e11e091e363c6850312751e364a3893a871f19fca3a838e89c3014402b80531d1e02d405388411e3a124c43694151e361384a1b8eb089c304bc281884688b30b8c74e43cf8a3e1ae405c80a7079e106a207c27904fe3b9a1ccc24700f90a0e290941483ab202434240f388ae2112078c839001e0074079805106c6112c22c80f100a620ca079c8390032003c8ad80f108b220e40ea840f01e6220c22b818909fa0ed41f180b9016e015402880491cf639bc8b48e810782) (ReplayFast.packedGroup 6 0xdce33786690cda37ca141c0e301be14a213fc67b0a72164a114c0db0569082e796838d1e6108260689284840310ac25841fb8ca644240e6c5450055062633291570d7d050e0ee911c82770fcc25584f6825317ec2a383a10bc5049e0938129146e07b4523412983d207ac52e4127944228b40f78a2281e3187c05f862081db08d413740b98082024205ac46708da11cc6ad40a380c2443405680170e4501ee2f9854e8093199c29987bd0d0100762f990c4801f15c4a064001824e0004007805300a201547498e89070e0e2c7488e9702521c2c7459415003a3a5422794691d0e0864439401d80a601447028518801f014c028800100f602d40538055003a003c02480a31c0a3a2474282830dfa51b40e08e91062e0cbc0aa89351d1651a474386b9102a15742018e46814701440008053009250543c68e90809337fc000805300a23a4449a804928d23a1a024c05300020144748807b024e51ac49a869901e243d474580cf07120f5c02a8e8908be012401981cd043220ec440883110e609e41ba836f0cd20804104867f0e8e200440586ef0f6e1cac076813b03021172000c1fb000201ec105869901e2049c05181430172167c22f83910f2e2024424414380f6082c00082830d32167c051845f024e01441c887971012050c28b8f2b08ae3e620a1d46b050651a40288ecd00aa3b7c34c80b5014e007400786fd28da070435c90f5062e05542ae8ef9102a0d941e88e5c824712ec213843a81731a6407481010172029c02a80511d563ad40a181231c963ab4017935f0312125420c83b506b2171a0c4c05100aa3aac13c80650a2650cc0c483e323c1082e051800100f6049c07881fb109a08a4105805104fe0dcc0948eb50926145c2b98f2a84ff02e4053805104fe1bf42034373a8d61ae2114c01d001e0d9c114941d0d22124213fc51f0a463ad2114c05500a208a413f856d1dbe0a0c755427f91fe042445b420b8d22122443684570416243c11485b110e508a60288f2d05063aea105c0b9014e01540288359283a10644898f2d0ada3b7a0fdc79b01e1074635f81afa1621a0a051c0f10f36049c1c483d7000201ec05181af03a24854a2e41d1a8d6029c028801d001e51b437e81d106ca1ae42ae8601012a398a0e8c325065e51ac02a8051001e006c35c83d1078a17fc3018e4f1cc6394c72b8e5b03f61a642db80cf04f2061c0358e4d0ace086410541af8146049c1c4946b000201ec0788051035e148c0e882291cc613841e881bb079d08a6a3586990d7207c62ae85c083a300042918127071251ac028801d001e0d940e887191cc50746053800f09c202540dd8601079d06be1eb946b014e0154028801d001e3aaca2e8e4b0d3243d475680cf04f206bc1b280950a9615742b0823f1d521ae401981cd043214540f88eb90e8a115c41b9400835f517434c85c106b21242051c127000203c4074807b00a200bc0648455014608a424481af28ba3acc1dc895100a20154755946b003a003c1b2855d0ac23aa422c88f51d5906bea35801d001e148c28b81af06ca51941c480511e4e51541dc845711cd06be28b80c900ea01941c483d707fe02dc02a80510092006c1da83d30c0617ec11e81af1dc63c9c7779455067e09fc0e881890e1906be03280b700aa0144024946921ba0dcc76c8efd1dee3b9c2078189067e06ba1b9c051009239d47348372845351ac00e800f003608a4a3686fd065e1ae41bb8365076a180c0fd924d01920e2402a80511dc63bfc22c8ed286ef03241c4805500a215742b18ee31e4e3bfc76983b908b108a600e800f28ba1a6411483650aba137a114c3590e3d028e000807b08aa51ac051837704520d6435c86970dfa1c7e2e0945c8453028c11446fd866651b226fc00f003a0d9403a946b00a251742b090f51d5209d475682471132101444643778172007400783c528720d92051c12700020324032838907ae51ac05c805500a2012400e84fd06ee5174771851728aa062422b94811e6e1bf41d583ad092e177c26f8eef0f8e09fc0514377800251ac1bb85230dfa1c6600e946b001e51941b24377800203c4093807b08aa122400e80b928d60144007871906ca0eac2ae85611d520ddc28a85731d710dde093805100aa3aac0e680c901e200bc03283d707fe01ec296856f09563ab474d827906ed1c6602880551d56115424480c9005e51ac1da83c506b215bc75685c7a8321164754456f8df20b8222cc1cd04f208642e3839888ab46d4a35856f003a01d422a800f06c61164a2e86fd8a464d5a22cc4950d2e1ae222ac3ff003a003c1b1856f07a5102e37e8684880f107c75a4371a6861442114c127045223b44738457128d08a6202893a841b12ac0a941af83a21c320bec2290eaa4d92091c0b9016e029c34c927328e6107c2e0810f8cbe434a079c4350ca500060009443024d0006093812300020dc442240018246014407880011d6e01ec417817d00a203a402480f30dea03340628f290286397a079c05500a23b8413c82811df63b5c78a4001824601ec09380f100a203cc79483d70e4a08340008187035e3c52000c0e900a201248c686f50e3e019403580010e32397c79283c7021d083602880b7019e102a0d7c07b0592508c0d780f1020202e405a818928a208342b792ff09f506be03d812701e611540288f2901e2)))) (q (q (ReplayFast.packedGroup 6 0x520633886d4a8fb1a9c5c9947d175951fe01f8098a8fb17bca3d53ff869e4ffa4a5c94b0d6151ee3fe87e528d951d623284771b0551ce0f782c2973717b45cd546d8a6e18242e447918be217bc5b4478d8f1a1e4438f814b273d51ae86784b09a3f0bec1734b9d9a3e17d42f98b9c9a3f2f642fb8d1e973717c42f78b9a8f1b0094013878c877b0ef440c546988ee51960869168a8bb5174a328a8309862a62a32c4c5099633b2a2ec4c709821324544545b807e024aa2ccaa3099633daa2ac1a922cd51463f087e30eea1ecca1ed43d0581513623b9168a7db16849f6544587d2149a8b4d3e322d1510e3328669156150f632184409a4717bc2f68d22a87301ec86193dca86f16844a0543388660544258542987d20eb2a13c07504e9508e3b987750f661ac431d8440a83b17cc0245419861a505633c86d8a8272204220540f8cb64a7a77ec5ef1df9231626988c4a81b134c9e1434986920fc41d65401a28a4fae8ac882ca74706340c882e8a7430c2c172539985d64d96172819702a5235600088d49e931a9c29a85ed1e8b43f42a84f3f80ca019c7a48f45223e019c032894f26e615c479f49039176240c4a4535f8ce616729adc1a9034628026bdcda708d635ea9a2cef70d054d0e03990a1089a0d0c088802a8fdb3c0c3f6532189b2127298bc5ad18054c1633684d90e1d4bd698d8508a5db01cc1a1802a923f247c53452eb835225c2901c073089a0d0c90152e389a635e294bc665252d4b4e3f587dd27c94b4607b8114a59f195432b8c58a57f1b7c46352b58002238a46cc00111b121263348848863f0c7c19052a38f7e4b6294ac027002e046a90ac477242a1a12942c1a106394a0e32e86e50d7147068e08682a50311ac69d524d8cd2364a919c5ed2529489e32182bc95fb201498b8afca44305140ba521986a20eca8f3c30d23cd485640187ad257d48060708174a3cf19e436e51d98f661f82317d1d90c5a18bc2e791e1a7e2128a8ecc813128e449c3aa51c78cee16728dac1e103b21592702ce05104d361e2328d86a34b119423d8cbca33f119461b518d85b246160ca80fb02a545a6341888390061db43d68882a2bf038420f515ba8b21a12473c30111cd26de35289b6a2af0bbc360514790061a021bec7d50ff6200c891837d0d01450e177912d827e0b9a88fc5b50a72422a88ec1a902cd43d608682c2a1cf4c1422050b18d323aba845c6730b25415e89182c29fa3182466d4fcf8c12373a7ccc6091acd3c6626884d31a6d3c4e086810912ed22a623c88a89e07182462e4efd8a6e251a77bc59b1005201e21393d68417201c1054eeb884e3bac9494eefa15e1b0a775d12908753ba630481889daf011c0fe4ecb8b5e480270fc4251c3d1f3689387cc9d2b005c0fe4e83831a0cea73fc477088539e6155827491cf1b8c473411f8cba047a73ac0bb038d39a621086849caf0dd42ba45d18a6e18242e84e55a7ba19fc3348c3a917f1b0c98d88be9c971c8c2ce4e23816e00aa70fc10d1c2f19a49684e0d88ea118465d41af835e1b0a704cc650d8630d2703c7e510521b02702c805234137fe56b810d1ae137ce89182be948f387c70b86bd1c45288632a86591855270e0c680c0936f1f5440191a092c30424086896a92a311846cd49478d4e4baa4a0c6a50faa200c9ee493f8002228a49dc665218924e614382b4926b200c33f491f834a26da48ec10d122f110c489d3910585233e00088ce921f195c43e49038cb621f247fc1a902c123d623a846117f923b60d6896091cf1b6c36c8677080d232608681a91f49231e33886d8918703dc08e48c18352326245bc47508ee118465f48a988ea11844e1489f8bda372244cc609211522362f68d6090fb1a9c2f6887c910710f4440c643057d21f629a92ea90ef1a94439c665253d21768d2868490a711dc2308c38909b1a943538c64909311ac94f484798ae17b463048458bf64bb2280c1810a0101262d08048883b031c9a243d587da1072076c5fd01d903ae07583d4873300c41cc48418982504a41dc4bb274520e62f693e4906f0a2c9ad483588524bd2419c4b925a520c67e78fd0901f1954407413b833204ea106c19904190ab601782ac905f17b48cf481581f6503a408c4c126410496025812489bf1b8c26f47f78bf24b8a3e3c6df1cfd1ef60cc92808f47177488f479b8dbe44b23afc4b9098623aa3a0c5d90792098c38fc7410f220252310c71f0bf2252445d862100ca01ac2f580690bfa22840f782550ebe0ef63d183bc8f2f0d0c1d64793875e0eb41a792d68f23005400b878d847a02fc1d6477d8d6a1b5436d864f05c612c23aac63f09451d1e0a584b28e8b052c1754741815602b411e802907591c7e4a9871f11751cc61fd872585260302390cecb04323bda38fc65b0e3e1a9c2f588a10ffa0194034875d04aa07a443e471f8d4e17ac300894925624a8a38cc1ef04a91c2e0a582008dfb16d434e82c50b29188631085ff11ed18864a485eb00ca01a431088f70bf6254c45092a303de4ad43f846218c0623da30fc1092731171e244869e8ae719b435f44e186021b5a26fc303280511662d281eb0bea4c8a22ac025002607f2207c53b0bf21592203c3f50526177c31144038dc21b621e7c04302390dde25d8376871b0e346f185f31a550e362f785ed1a410dde26484c7150d) (q (ReplayFast.packedGroup 6 0x37dc2f88beca5470db49519578aa7f552c8dc52a39bee0d646888dc30cb61a9c3fe87a106b234cc1ca83bb080a3392650c4cf2546426a1b6c35906da0efeaa985ef0be22e7a1b6d5790cb632841df836d2a7e35f42348cc6aa7f528c26186a510321f4ca9b850909a635f2a9bc405198d528e1ac8d0c86db196c25c86a50ff6204ca8e87b9215e0e541b68359194e11a41ac8cfe86db1344a6683591a62349c67f866d08521afc22d860706da447a286c48329450efe1ac95792a7e36ec352865b09a21ac44098775224e54dcad183bf0a1a01d40d0817502f204fc08088819102127aad1c40519b954de1ac8d2a99430d64abc95371942343426186a50cb620643e995a3198e10142408508ab47134cad0865b098621daad0c4811965567e29b8609266a4d72650c4b90cb654741ca887708d6120465055378cca1a9432d953f0ff62014a9b8682ab3b36ec2f88bc8ab3737d42f88beaab3356642f785f1174156665f385f71a59565e2da86a0ab2b55f43615593aaa617bc6865093880a424aac8c1b7067553b61ca94ecaaf355e46d4558f8c9e111434d558d85de50bea1786c098470bec6115579aaf2374aac5c1e9057955e61ac95788ae713642b9557997a6345c1ca84bd2af156262f88bd2ab0f1364a3055858426560e2cc85952b030fe4391557f833e0b9a8f8c5390b6a47c2abec2ef2aed547625c86a71026449c3fe87e509a220cc9eb813f0c7e18d42e7870f044e5472abdd0f903ed47c688f859907ea47c2990c429264155e6353865b0be2204c89387fd0fca197c6d48ddb28da373c29c867b0ca636242119320aaef19d4a9742538eb61e0c18d832105de06841728179044e01d41295057a0ae1d6aabac4d91b1136fe35286a91b7d55ce0bb81730e3e0e6c948557180e60fc41a4939f01814e7632d87fb0ffa448c3ae82c104aa01d49ce556f820255b60d08172aad704fcab4c30d05cd559e1139565861a0b92a65c6a92995558e3ea95618f020c820b3c1a92a72059a7d4c1c31f51231623088c4aabf1d14a4f878caa5f0b9c1728145028e54baaaec4c109723532aadc67703f50596a9c8164a9134cac17d9488aab30414161555789a64522aaac2470585554e69585f717c955460d293c2aa9f0d0c1d854818dbe5202aa6cde30b5a3372aa5c13f1a3d239e47394b8aa93378c2fa8be4a76f19a4a074dad9b5a18c431e93b6aa8f4684aa2d0c51006190472454478c6e511aaa1c7c50be62062aa0cef70d0954fe26184b91a1554f60d28160aa772fa42fa8de6aa73196c39b873d22461ac431e82be91ff131447f553788d6120465d551b83d2546a971c4d125c554d626184b91a0d54ce0f781ed15d154c626894ccaa5f050c611552d8cf61514329552b83de07b4577552989b213446c5552782860b92a90c6510c9e54826f9c2eb05ce0a4411e4dad8caa37ca688cdad0972130c68855258caa4a7a6d6cd1b097a36b2a91c4050a11344e68984bd1b49360633286691b015486109859caa3f089c4a352a98caa4aa2a8ec2ef05d1546e3329344aa331f742aa5517a5fe54561a19513808a0d926f9d40f0ff618dc6f955118d06079477b4709a1ee165a03ec70900f92d2e0f48b4aaa1f529c417550d83d62bfa9d9d3b30585542e18482e4958b542c54884c31589542e26584c51a31541ea8384c3098a2a2aa84c4cb1455541e68984cb157d541633d81faaa07540c60784cb14b5540e26184c514a9297660884cb14b9540626887c1104e20cca7fd143228953f66a584bd19e153ee304946d22ca4d72a7ccd53097a33e25d6c65d0cea194a5d4cbb517522e2c5d68899174953de32d87d4953353dc25c84bf153153de6a384c5152d53d684d8d42a9e720643e2909b1a894d362f6934d27c953c62148d42a9df426c60e54eda8da4594a6654eb8bea1f52775c4bb1dd553a69f293bfa77e1f8256fc1ef03da2b7aa6ec4c929b9539e25d84c71a0d539687e93e4a9c712eca5254e1821210f237dd4e10cb236fc6328be91bf2375c35485f503de11dc37d54c58eea5312a70c4bb0982369aa6fc5f326ed537625d84c11565536e25d84c71a2153663ee8782a9af011c1b354d58be22062a69c13f29a3089c17554cf90565336304866b0d7d532e2139376a99313646c154c783d64312a62c637057930f625d84c11879530e25d84c709823412a60c4651b1952fe0849168a97b07bc7a44793820e26c23bec7450f260fd43be54bb844e48caa5cc30105c952de3fd912328e552d699582fb0cea0b7ca4454b383da2bc2a58c30b268152be26986bea95b050c99554a986ea169c23794a8a957053c18884b10c9e1b62a54c68310121f7c2ba52af83424aba777c2e70d060bbc77788009caf14dc3048e56a5ab15941ae92d48f4b0bbc3d254a7a7620b0aa52c6a50cca503a59bc5af166d528e0d68370a943134c387549fa8660e6c0a5874505ce0a441e3835d047a05d49cf801b27bd527633d82daa9371e24897549988ea118466048bf89a622faa4bc48d0d3552562568652a6ef19649bb54878cb2521c40c549398a230e43618c6a92c704244b1549185de1c3aa47c683100652363ed882ea8d7052ca35539f810a4e7aa45d32d058552260a182d6a90f1ecc30f5393a726187aa42c13f02c11cb63da872d0279520e635860918bd269e0d481a3134d) (ReplayFast.packedGroup 6 0x3762ab6c3f3075953ce46a814b2ad253caa3cc66928f2445aaafcd5929eb131c68b54f391aa052c364836d23e21334a7a88d705de53cc1df8d470de635caa7acced1a2e131c6ed8b9902964b7c37954f388ee13048b4810129df580499ac04102ed47c60a5955f0965351e2618cf491ab1b241b687a111aa28843c88d47188e0db460f94ed256630ba6eac8771891351e1b688d51a8e30ac3648c1918a228842138c6323e243326a3c6c911aa0db45108d4729da0db43d08dd5266a1e44604839510321f14a774dd586da4cd46134d77827e55b26a3c36d0f4230843c894ed19f74acc6184951821220ea46ac6c919f63704ada95990cb60db43d088190f8a351c2138d7712a2375446a9569027e56da46acdd506da1e84ada865b2b3220643e2956b11a937561b687a11a8e35dc4a884270cb6375423095b52b3220643e28d01072a201c6d14dd59a323774a9490cc92a325446ea4b5d97ce0b9c17791310c6e2d7415e4d779a8e0db43d0959929952d760f48b5c9a8f0db43d095b50cb6566440c87c51ab635b467b839529e933ee3648cfb06da1e84ac98d471aee11dcac9865b06da1e846dd86a72bee4a7aa68c1d92b6135de1b68d4e9a8f369c1b68d470cb64acc6bb54c388fe52fa67dc6c9298633ec99ac47706da1e841df94ca99f733ec6e98b99084e1aa432d836d0f4220643e28d172ad642da77ed4d11df94ace33492b29b0f133436c4cfb86da1e84354865b173220643e28d87084e33ec1ca90b7027e0bac11389470c8237cc00a90fb0202580267dcd1b294a119467d5151a2a2182429b93349b0f375c1b687a11732361ca5254c3a98653cc676836d2c121aa432d87a12ad2559409f822710321f148dc95f91a7d53cea618ced06da5824354865b0f4257c41ca94f30cb65472af8c6a90cb635bc33284d110321c3c3e282ef05ce04fc8dc8d3ea9870db467a52d9835a0c82676c36d1ab11e86a618cec8777109c20283bb02460e543d695f125b10eee202843b07761e843d8560b88ea532a88dd11b0d055826b0485f70bde2ebab04ccf30be22e4aafdd569028a051cafd5603a192580ab03c4272c0e10f409f8101182b37cc00a96008f231e4460a8b72ac0f2f449498c1b072a3192b02c36d1851580e21387e691ab346446a8dab216e3752b00c17302ee034c04a55ff884e42daafec01500520d8aafdd32b028619e46114da78d521a9c6d355f9872a18ba676cced098612e46754ced99da12f46a355f78c6a4ddaafad0a722221592af9c65f0a724cda64fcc9f098632aa6dfc6a71b7d4aae9558775057a18f431b929ea6f71334a664bd1884e4dea5cccbd10bde17c45cc4bd19a2a17dc5e855c78a7e14f4ae755a5a14e17fc2b283552226573aaadcd6b0be22ec2a4fc6a90d4e35326aecd5d090a27a29bec4bb1b51382e705843ea14f14fc6f95093898212ec6d54e7f823657726a1c29f063523566d584271ab51b26964836d0d92052c46890930d9b1b3417348d1a93e1d1a364d2c90bfe0db432f835506ba424c46a90f111c62344ae786c9004a46d4aad85be91c701b403980a501664df246ac36d1a86234605a88d9127e000446786a711aa234444488e3098219a42f8940e9a87571c849836d06ba0d54ae78679016d301621293768d93573c17286c9016d22de2608e7e80af009408d4019816e573c00c843500ad02de01284352545015e32f92a303f643fc02a8057016e18942ce40b5980a22dcadd89e7016a350a602d5a5214e3012af1c4b91aa1424e2ff909306ba0d5468f932b194205140a38143184619ecaf185bf2369578eaf195ceab4b34e46ad846f1955424e37592c8994301bc0108df2980b33442318d8a9167134c2688d7c916304b416a436d980a0d5c1ac95a506be0db432f88b30dbe19c435c855d0f8e563c22f92a3194222c2459c359180a105c1df95a506da13c48498c4e916322cc45895ce980b0d64ad2836d189e301465055a588561c2c0a584b507e65692af8cc6509a2310a602cc05090211a461c4c05980a11ac5fe55ef988e11ac61755ed8ce20c049c4879b07f656bc2794ca1abae30dc60b8c4518c2300c1ca8405194157ae1d795e987e60fd4a4054ed8d521a9c62151f1899e30e2885c3f309f1424eaf394ed212619cc88591f0a127305c6228c6118060e5484955e7abca31242678c3aa9db30dc60b8c4518c231a462e84cf29d9579626984d1185d4eee61b8c17188a4eec63055e3816e08f2af0cc4f2bbf121423589a2abbb56e4173819102e54586172833b050e4582aedcb030b66300aaecc65510b930562fb8c14abaf130c25c8c0cabab01bc03882e8aba70fec876436dab560db2ae8c0a5015e071c9c755cf805657360a38df2ab5755a40a395aaab97572c23984871969572e4e3846f13d956aeab495ab028a04b246ec00111b957265e591b9177d571e037806d02ed571629f81e2ab873f8c18c9012ab83052cab455bfa3e60cea87dc65b21f556f61808338ab7711ac24289f2ab7305cc0bb80d3038d56de85b91b91a0156d635486a71b794aae40692aaab67035c20f55b1850e08f2ad7c1992afd56b614986d6ab570c3433c952705b91e8e17287a30ca556a64099127216d0db61b6842b0e16052cad3c4b507e655fc27c55a586b21e5aabcc3952a394a8e32f853f0ca50db61b692a32aa7))) (q (ReplayFast.packedGroup 6 0x2fe61f983ae87770eec46a4b9987d20eba451c39325250eee00c836d1732228c2da801906da0eec9648693189e30a46348c61055e03c47818c0308ea41745ba8bf5053e2c0a451c019189e00641b68c29077636fc00c8c450982109c451847508761eac8938bf909a22f44436813f258d2fe6aa994ca9147130432c801911462d9c6038c01258e17c4268813f2c050eee1dd801917f2303a706d127093d2fe61b683bb003230241dd8019181a19641b687a1077636fc00c8bf908ea1e444098819224e1eccb034bf980322fe21ddc01906da0eea6a5c46308fa27b21ddcc4f076a0eea5ccc6e72592313c60b83bb8f221e845cc8c03185211d41dd4b998f42312460f8bff080a11d461795e5226e445a02bc01500ad1d863e087af02450066a798019279e1b2400c86e725921d8432d836d0b6a2e640a5910f23e213346a5814b221e383426183bf0d4e1f54412814b221e3c6445495f1080a3394a668cda9e3335cca668d669c1b130cad183bf1bee35ac66e86a508ea57c26a5c65b077e34ac3538d3319ea349ca6684c10e012e661b686e725921e842da95ed077e196c6df87d5104a2e646a5865b1e323834663957919c9383623a8e0c9e3335ccabc8d4e9c1b101432d86b10eea1f543e785091c1a532c9bb8bc91692190cac54e0d9e3235ca6a5cd6b19ba582c6dd4b999a5634cc68695311a4d2cbe0a58b98938b118465e49319a8211a46574909880a32ba00cc6c92abe006244cc4cd05de4afa286c4050a19006600c80b782961b241b690a717322eb200cc89900322cbc3b0865b0d9224246df83bf06da1e8440987c910321f143ea8825016e04fc4988dc32b3e36e2498cda72a3a13445e88395299a33c2484c5ff165e22643b086c906da57d409f95f919420d742ff8dbf06da24246a58d5312621304ae389c49a9712e46b99499299524262ff95f5027e32841ae8dbf0cb60db4706910b10261f246a589c51212571a4e2c65b0ff61ebc35887750aca2eb40f28423287a4ddc08484751389352e5d391511a95442e1b68e7f8982353a706cca10972134440c886d0f8a571c24f84231759369e8dc8d032bfe3512597c8990ec22cbc3644ccb887a55bc9e140198d9219cc1b680190a722eb4339836d25d21ad4a4b4cb98286305616282e48033328429c835d06aa0062597c36d2aba36fc32d8c15077e02dc40c813f165d30562ff95f5027e0db4aae8c152ab6554cace8bd10f821ebc7068122982b55746df8819165f1f146b58dbb17a237da44cc899182a2cba5d4d10b09692cbe1b688990f42332c36485b50ec2196caba86a7077e20643e28b2f175234ccaff8dc2975356945da4b2f8d4e20643e28b2f2c125832597d5a528fa2e4c1ca8ba69133332c36485b501e21d841b692c90d26369c4688b2f24ba554c2f88b91177a22645f04b2f829655fc26690a725921a4c2ff86a70b6a03c41b68bad05d60b9c21184a7044e0bbc92e84f907da0f4c03a8b2f1ae61304a4c9376965f1a9c32d8b2f09824ddc387847508c219ac65c4b2f97523e6436288250eb21fa412a85cb03d214dc5974da78d924b2434a8693199616d43b0836d1cfe04fc6d34e7f86ba0db473f8df2921321b426989089b4f369cafcc6af2ab6554cace85f117a213445f094cf8f8a533a6d3c6a70cb657e426088190f8a369c5f6960d89822f445e44da78cb60abcb048c9b16c2369c67256098d4e130440987c910321f148a88bd11b7157e632d9393176256966b986a710261f248a88d66a72712e46a74ccba726332c60ac14b214e0db43648bad1be610cc00a811b1829332e9c983bf0ec2196c1b68d6b199655d609f9574ab33005473fc0251cfd55d685386c906da55d29c9c76106da1b2496486951ad61a4c9c955759be62eb4ab3c025005210d29c9c2af17ca325c5ad8cdd1b4f0a7c23a9050999736fc26088190f8a37dc2608bd11b751d863648ccb0ec2443c0a595ec99db04249c9476199961d843644b99886637cc00a8e7e8ec31b7c9648b990cb60db46e986a719da1ac43b08da6aabf0c34abb4da799122f4c5a681e9053e559c1284ccb8d9252d46654ceda592557a665cddb19962e646d3865b06da1a946e98ced0faa1e04aba91f119122f4cacc81a1225e2d32abac36d2aea356205bc6751be600a405b55758cb636a468b84272aea43329bed4cd1b9d33b61b6955e9997376c2ff8da72bea1b246d3865b1996374c35395890faa20942da8fcf05ce0bbc9ae8dce99971b246d3836d1ba633b49be88d1099a376c66592c8a58f17fc1ae88e32b49332e2ff86af214e19d45d682eb05ce57d4211822702860bbc2da869505b63f3c09086c5104a209c3f487b90b9618cc29b8d851996118c22e4da7a58e33b46e9865b0296369cac488190f8a04fc6d48ddb084e55d424f52c782964df467646c9a9e6319c46a814b2ad21b22610c4c309823022364cc2106da23540a586c929e628848f884cd109a0efc61492c7109a30a4260847727855666abf93db19f702b427c4c2186da1b24a798c4d0d4e308460784c714420efc67d55938faa209435f52c783424b1c0b954f391aa052ca7995932ad25662af8c7d50f9e052c1b88509034213340ba82eb0e3e12caaccc6c92b322352adbc6a50d4e37e2accc36d1ae2052c1738df305de0054b0081011bf64c646cf5593a9e6) (q (ReplayFast.packedGroup 6 0x20943f284cd1c124fd49194c638df6332c6224c498cae07bc5aec36b0ff5254626693c286d71f74891836b057923564a884b90d52125c416961f2b9a195c46a95fb2656347c0a1813f028a308c33d8b5d09a2312440c87c52b921f9c0f7863f246d31262688c631872317ca6791b896bb12e43548657271a368a46ac95109721aa424b882d2c3e195c46a87fb1026449c5ae84d12b2a089c624813f2b921f9c0f7863f2a31312632b86a90faa209417382ef260a44c45df863727392d76416895109721aa4b0f8b5d027e20b425c86a92c3e195c4099127237256ac6d14b5d8cae55a41738c9d05de1ac43c49139143d235625c86a92c3e195c6318b77187223543e291b92b4a04fcab48c6a92a325440a58b5c92a325444168c491b81332e0a58c4985ce1984215870b2a621b449b44bcd88d6525a5dac46b2b412d764168dc0966f011c920487d8b5e531a37dc9510caa56ac416887d1b7e354c59b86fb0bda1ff43e59617179a58546244b379aa619545da8d6f185a2cdca5e487d92a21954ad580191ae6130423b887d17d254ecacc8c6490fb2544ad58d7308ee13040a582eb044e195435385ed0ff621f43d78393096a1d1c21184cd1995254641680191bd220b46ec882d17d62d74b0e84c1105a587c32b95ab2b6e43f44a894831b7a204c893954b17a1520e416961f12a25734adb85352656050ca498d1f028a04fc99582270982311c5e887c30fca172ca4196218cf6308aa49c1ef0cae13041dd49518982195cadb8c6b1b8a1fec3d78951143d43f60a58d1e96bb20b4b0f86572b5656dc87e8b5d17de2f2cad28bbe96bb20b4b0f86572b5656dcb0e84c11026449c35887750faa209487e94931bf2318c6de84d117a204fc5ae5493905a5874b0f95ab21fa37ec32b95b70982204c3fe87cb224e524c09f8bd12c2a311aa49c82d2b56587487e8dfb2c3e56dc32b84c105d6089c3ea882505ce0bbc3618d7f09a21c3c31b939d2925587e2fa85ed17cd58764168d70ac3700646e45619905a37a2b0ac1ef105d1f2609f822711aa204c3e287c9093e58542e5561788ee1304a65559983de4aaa0eac7cb03a94b4e9699598ac2b133430386dc82fb09dc0be550d8bda2bfca8696138b5e5822b08c2270c0e172ab07d48f2c1b10e4a87560b905a3762128c22704a1582633f90c3275d4a7e32b929eac0f534c85b5491ab220302918c2270b9d1f6691887d8905b524400c882d1b9155e61778b2eaa1b07bca865527aa4e0b5a416d4b510592cbe336842909b21e74898482da922557c597957705de32246d48ddb189e2f4c0f78d890cda10a426c9131104a209c416876d0f721e24502831d058655e4097845cab9b0094ae656059b5212ec6ac56038dbe231c96384f2abff022c0bc4b2fa96a2cba7e7cfcf1bb545960f79164a92352d4a484d53898212e46a955f9899e3682afac13f02e552ce98e9130a46b010c91a5165a9662de2362d59922ca1b12af8c1ef053e0942ad2c4b91026449c3ea88250d86450c8dc559589a212e417282eb05de04fc38786350fcd55e609a82c2a9230064a489549aa9217c42f68bdaa92355e409f955f165e36fc00c94912b2a4b8c6d98d910cda46e43e2882b2afb55f489855959b2636d48dc84b90f8a206432d8c5aa64b4c942855491ab4a195cabc813f2abe2cbcaca9491097227ec6be81ad2aee0bbc9f586c2a92336fc4099127116657c43f38635292255daaf8c9fb1afa57b60d6846d2785565663f8c8323721f144159594ab4b55e432b813f2abe2cbcad28dbf1026449cae3cdc3237236829cec1ef27392ede2688bb693d7134426989eaab4b12e46e155799be60bac0f095791759381e70395998a6a172aabcd5dd165e37cc0148025089210d2abac60917c1415e0f7905704a94da69b48df2965f557c59795308f1b052c3c684b2aa63052cad392d6a1fb052c87e54a19ac634ec33694a0aa3b13045d854e58d4e5392a79cb7926322db2597c42b165d0f261e48174a72713049c95129898212e46a4483ba25220eaa76c4c10972307aa6ac1eb12f552ee6078b16a9371aa43538db0a93303640bc53db85261e6a9c2c7fd0a6a4e129ddd139265a0afa9c6d0c923714b1e36f879b07f6231a8f8c4ed073612ca87ed5991be53d261f984f29dd7167c2a84d4b888247649f24b9d82964e325cdc7e10f320e424e3c14b2bb923d61ca81231dd61ec409f87e529760baa468cb9b173921b66f982eb004a00a421a936a8f23195c7a446c9824611d68ec8556877743f4417436d82e605d401e811a816f042448b4019816e0064b0240b7803202dc62743259a9632d423389c6816f006463083bb029600641b686c9016e4b2446886df099a21b496386950b6a1a4c0788c0308ea31a47819078816f1b241dd8019016e23d43c840b7816e0db48f886c90dce052cabf836d09f202b41f982e727b612d4192864f091a1a7a3c8c65f0dbe1ae49dd84cd16ea1e4435384c10cb2052c46a93c30f6606840b98101102230da9ddc14b0efa12ca46ac6a729a90eee1dd93bb25921b7c46a54978cd24a62a3ec0bd08314eee1b68019189e1e849dd8c288dfb14e437e543d8c0e1334a4053bb8cb253b41df8813224e4eea9dcc0bf052644da8a8c3fb09e544de37193b8a21719dc36b50a78f0244ba78cc65510ed303e0d6949b0d61) (ReplayFast.packedGroup 6 0x37cc175912110da0c3c188801b044e4d0435b877d04aa13a403a86d507ea0f4a4fec8bf0a1e557cb0f95b51aa235fca4389fc917f22fcaa494cb1851254621394f0917f143c622487d8ce23702439c64f221210d2416c30f2b5a0b923bec41508260302287c0190dc232840a584e505ce37cca55874728d60c3c00d877d224247c4060418989b22b9200cc1892c36062441680190a1e379443e8873097213046d88ccb1abd21f62358d8e90e700640c4850f1b1e006441681890a1e37943348c5510e6332ca4d9549281d21ce00c882d0312143c6f295ab1bce19946af8d8f084a134c439887d1b6121ce28781890032357c6c784252b56379c4168de502960b9c17788bf2ade385a287d5ab1612062400c850f0d5e12e44398ccb1b6a35e4332846b0d06200c40087e9215e567c3618daf05de19eca9748738982062400c8b6f2252358c69d814b0cca3bba287d5ab1612062400c8873199625442f88bdf17722f0c5db866508d6143a4a8cb090d4e062400c8b4690e756ac58486a7031200645b7895110e617c45d58bdf17722f0c2128665176e21f2439c873281e52949264951803206245848b6f2b56052c17382ef12a217c45d58bdf17724c64ab788be92a3052c6f9801b05ce0c2c18482ef2b5654c421182eb003206245848b6f0caa1a9c40c94a10f6610f408081732ae606844a8874690e719544398c5a96df51d49404b479b22212632a8848961300640c4961889ff17249f884a08313062427f8dd295d31a9c25e95a88a87511c2a844ff961213fc0c485ed0a6a150c3328ecb15d217b4584853509fe150c3328ecb03122cec27f8189167211cc5024b3983de1994a474543831256ac6ed41cd8a860732584c1892c152bf6a46882495cb10a440c93050f8a0bbc896849e877717b435383ba95bb04848ed48d589b21bea27fc8d52bc213fa46ac189189a13fc0c48b71186219a4a8644ff831220b4628445ba33611720c4c8d5031212e422d84ff08d62b7457e84d11776199435486570bea2b9257ecadd11aa13fc23595ab1b392b960f7870f0ff6206417791230f8a0b9c15e813f0c86127a56ec8d509fe1214235845b031212e435489930bda0eee32b81ef0775143e214887c89ff13fc22d818911aa006428748ad8bea3122287c4b90d52143c5dd9549276d143e32b85f52b3113fe22d818911aa143c27f487d8df61a0a287c5ed0972529227fc45b031223542f684b90d5213fc28784b90cae55a409f8bcd15ca07b495544ff8bda13fa287d3b7178113fe32b959888b72354aef845b0312235427f850e90ef109c37dc80310021efc85794ff093d1bceafa91b88a1f30d43348683186a200c3df953e89ff116c0c488d50a1e2db42f684b90cae13fc5bc8add0b5e250227fc66909fd153609f8bcd186d143e46a854d0cca143c58146ed889a05a49b4454d88b6062446a8d1f027e57ec5e68c3a89ff13fc887450f8bda07acb0945058a6a17b443e44ff827e4a6222dc8d52bbe062425c86a911aa195c22d8b730bea20643e284b90d5230d48dc8873027e55a4632445b83122354ad585ed0cae116c24b95e70bda12e4354865717ee4f0c0d689b088b712e443b41d5827e2f320d7c1d50aa106260d788d52b9a00640c48ccb2a923114456866508b611ac6bd85351d962ce222dd32b1a3e050c0a28c230cf6116c5e38db703de14cc2d093ed2186154222dc6650a6a3b2c22d960903de2edc7748bc488b716845a34189835e2354ae686570df643f42828c452656347c0a18145184619ec0c4955d178e36dc2fa943683131414332845b176e06245e2445b8bda07bcb0485a11b710a862608b28831318242d08188853b1b0c94b882684a7200c40087e9215e48cc8a28393099a12ca0d7c8d50de622b433281af1996094c5e385ed0a6a2bf2129c1af199623545da84ff09861bcc0f785f5115a06bc66588d50cca320c3419547268a200c400880b100a16b4080876d0fd242bc3db87d304a60af414e82a10c8636ec97e8d7d0cca134c361845b28c20bcc18c804f0c161bb428744ff8de617d40d78ccb115a23545da94a4835f235445686650d4a1bcc0d7850509fe2f1c5d385ed0982503a27fc5051cfe13fa282c46b08ee34da27fc5f5253d06be46a86650d7657340a5953105ce37cc175864f0ca20bbc184830b002a006c113814309fe14140d784c1294a17b45dd8b8709a630842a68eec835f141433281af174914162358477174913fe0a586650bea07bc5b784c1161211ac28284ff280231da584cc2118f214d47658b089843427cab7934496df07bc2fa814b0cca1a9432b939d0ff61f5438786410fba209426684d30aa21b0425985a10c0e55c42ce8d9495fb3b2c57348ad8df6332cad58dc28de723546508657105a318c35d86f30cc2332c5b788ad2bde310caf28c2f0bea3754aeb8afd06b6308440090af299a3104613d3392a5a573a610cc2f215a269257ec6650846193c57e88270d860bbc172814305ba1a0c09093cb10011bce63186bb11aa195c41686f316de57bca7685f51ba91bce35d88d5029654c4173864f0ca20bbc184830b0de62db45b5846b117e55bca7946f382960bac0a182271be6006c00a82e705de57342fa86f3098230846138c1d273e134c37886c50736181c30484b323ba3092379c6bb0d4a195c3ea87fd0de6))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc23d8465171924fe5d2846f1715222632b8afc8a530064abf81b50a5120be4178c028e5f1cbc4178c0716e62ff2417c46308fa268a397cbff08c630ba378c42709762e1a129cd6b04a627c423189c887930f244c9846313190f2623e84671719094e23e84671975062600c82530cc2062437486b90c0a0064129866103121ba435c81bb07924cac68f82fb2bf6051419d8287056202b427d93f8879310ac1e4441d8032198437486b903760f2c29743fd8cca19a46d041af89b243320c4d54903121bc420e954d07fa06ba2d6c1ef2a8d1076ad594630b5a107459c8ce48de355240c48c61262e56ac72a88030fb64f9220ec5ad17210ff60f78be48003000444441e1829612d20c4c6f12a9256ac129865703c20ff40c4825303c20ff4ad586f12b6e552432b8c67178a20bc3e587fd1b8212f469843fd803210ac0a58df300520ff20f0c6f11bea078420e893f0e5e05e402c8f0a927f1bc4170472f8de2319c080952b2a1d107612986f118ce078417095cd003206d409681b9194205547e9872f02d205ac2268fb91ef2193c216835b005e54bc4aa830905c6573c159904503961074828472f82aa44441738df305d63f8480b83090396050c0a081ed056640b4397905104f249aa378c0192506181437281e12b56094cabb830b061221f437886ed80324a0c302957706120c2c43e86e50cea1a7c1628661127e13ec1fd86ed0dca19449f4914f26bd24fe57280188933006494186050dca55dc185830910fa1264378cb090a55126600c92830c0a0c2418586e50cea1a7c1628ca10cc21bb4372865127d224fc3be92b90a4e0fec1fb935e87fb1c2c98a84b483c300640f08253091257341738145025a0b940a182e105a90786177825300321224ad595b72c3e198432b8bc30a3e1454291870b12aa078409f8be702f20ff40c48c67180a2f14020882f17961f2c6e086f1168e12643fe4189ab6e0622602c01902f20ff438581e1027e1224211961f0de3195c6e08ae91a610ff600c8309061612244aa866106b602143788445179603c41a983c707060ff25f3c44b04a506266de8df91b3606246964bcb9942309a5e2c6570f1a07bc5df8bcb03122fba0f0c2ef00321224b0f86611be60bac0b981e1044e111c5e2865297875734650825300321224ad586610d7218145e1835b06160c244aa877d08960d4c9ab83d12a0a05e407883830a2e0ff495c4bc5aa5a198c6fa8dfb1c0e18246f74bc3888a094a5a3cb471bf524ae49586e10efa2e86293852f09d24ae23c6c78d1741172629a85c8976f16b42d78b16968f53ec6f74ae58796149a129c6c504a524ae00d823c8d8b573400c86e903764cac17d833b050e08f48b0850f802a046c0bc44598976131c685425388b2552412995ab1b7e1b14287892b18c237dca718dba8a1f2fb4332850e9257195c49581ef255612ec6c0960e9257195c6348c4516e630da362cd731ad62ec459c8c288a1f2dd45e484bb281d06be8ad8641035d094eaa484590296143c1738df305d61b1417781e1044e050c03a892b15ca2d1c965880304a61d64630871917c92d1e6348bed1bee36840f786692c1d2b9657294a518c219941298e071caa181c781859f0b2b19ec2ca4ae58cae31a4acc8bec925731ec6b98bb1185207bc3328c2091eb1a943538d6e91a3353c25e8cf48793052c1e484b4917f052c1b6487389ca4b5a3c6c1eb16491b16ae68df302ee005408d445988b224ac46888732b6e35c4362886d117e2544adb86570f1a23d4572478d9a6a2dcc68046c59ae256dc3628d9b1a5a10942638ae48d8b052c1758143044e37cc0f0802905ce0bbc6b880190f1a133427183ad096a108c3278dfb0d8a181c3048def1a6216542638b46831312f40c449fd8eea489a495c459125627f25dac1452afd2ece6b68d9b1bf22dcc6de4b879c1a204a5b9c4bb031127f66fd95b72c3e195c6b889fd1b8212ec57ec1891b3d27f6ae6801902960b9c6f982eb002a0a4443e81b5023605ca495d4b513fa24ac25d8d6b097635cc5d88d4109b22dcc57e81eb16652dce6a0866d2af924ae5b78dbb16e600645b786e51942320c5e48d7d125619b4abb830906160bbc3be8bb30a5a13348988b8715f92ece0d08b87105e45643f14b8783de31125b9cdc316df052c1738309061621f2584c4fb082614ba4fed54913fa532c5844b478b3e53a2584c6a90cae35cc0c48d408f3b19b426c84290f3a1afa4fed54913fa55dc184830b10fa36fc6028d7c93fb55dc184830b1a9e21f66508019029637cc890801b01820e6c271874690db21b425d84bd19ed21b66a884c71a1d116622c955f10da12ec6b8486d8a1e3702188c311028a0b9a3e4c5b1278d116643688d10a1e1f24338887d12a22c2428786712b6a19dc32b8ae513fa23d469487fd0f96116459249fd99ee35a41ca8ae9027e3bf23e4c86d13fa21cc3e48b0997662f9c47a8ba08f9327f4436887312a21aa4468865715ca14d4ab49565061a1f22572d3771ad922fe6028d7e90e70064302928290db19e445f89fd0d52557cb0f886d17662efca43899a90db1aa4b0f86571026449c3fe875d0f96254428780190dc2573465081ef10da04fc0a2849f094613341c986d9061e21cc35b8ae5256a1df2572c52d02d60f4a439c8730ca614c42aa486d8a1e00643708ca105ce) (q (ReplayFast.packedGroup 6 0x71a533c4d3136b26d40d681a912d126d64da81a514cd25de4bb8c8b137e0694538497792ee2b1c0d18a0892ef06b40d48976a53b0a348f690d8a5330d0cab6450987ce0f6c28451618bf2458294bc3a309694a3e2719445095d4a1e23f84c92a49150e94386330a854a1eaa28680a2d304342649168a503133c98041ff808e07fa935c21303ed493626293c2853b11ac14e52418cae4dd431986311e8947c633386090d7d477632884b1096a0d44ab6472d8e5a110a414c7df1051476e1d484ae90bb1954265885ca3ab011c97651a58cae4e128cdc4651ef24b2a029c05305ce03ec01551938ae215ac8364d2d96b61ea62f78b228ed717cc696471d847208b400c440d8c060aba156c16d02a50a9606782a5081a1ea43b5428f80e20a3c0604125855a1c7409251818bbe47a28b0c53b0bc945660809420a29f4e444084d8785de361a8a0c1ed0aad44462a08efca187193c0a5929d25ad427e2478c54a0cb130c3ea50638726178a822c5df0759239e32788e7095d40f60978ebaa017193416d4fe19db615c47824fb9898e513a7bcc8031ee71eb4a274f578cf60b7277ec5fd25593bbe33d859c902f1adc40b4ee98dc656f22e4c5ed0b912a66a6e8a988733031c1cc48c78dbe231a69ac6011a691d2e32d92ce8deb012c37a46fd82fe4a1a2c1c04b0b05093633986fc801f15c43a5800e84973ba4355824b049a5582774c7d50ff61e048919555064139fe32b94ea9cf3142498d913085530aac15480c09ceb12f43fd48c78ce21b5414c88c69cab445457e4e238cee187436b4e1783ca089c1364e0d898e445a704c04506c5381e275852c9c0b03848ca4df9845a0ba26f3d2bb0d0137961cd84ae9bab0a349aa4307860e0c140604dbd835213142854db79bea17bc698482190424f726d7d32b05f6096419d4dab810639e26cdc0ab2325365e03780730969025606880949b1f159429e83629aff02c47114d7b825e3a2a6b4c64d05b116362c686529abf06ec0bc4d53884e110264fcc9f0982131c65145998cf61662610cc21005534d629f81f30ac934a607c81769a1f02ac73a4d0182f205d440fc0f7268d1cbe015814705cd0dce1b9872e900f134c40f47618ec2201a670ceaf287e39ca665c19902e13286037807105d504ee27b813b2afd327664e903d1ee609148094c9d993a09041238f6a993b3d5c121900a90fb052443e4c7989f212ca63bc287051a1792632c0a928f92eee29d8565008e2eea631c025251d250632a894098ab39f47498c4d825e3ada624c34f0755310e8ea82da988354a46bf84d31b55288632d8a20986b0a5410b4c31a0ca41d435e9078984f10cc0a48c27185f55b425a4c27895e12c41d6814921fd30860888c07828e5772602c5f704ad1436261850c97172e2c7624c01ab76572a5fec1e917cf0a7c1274bcb85b62f1607e865297870e247824bbb8a7617a48e18564976701048c04b8b97163bc220cc3ed08312ebe14b821683a319940e84ba589862e9246cc8d92b712e962028510971f41cc35e90629717086476d4b73885213648a04b47a14200ac088844c9673133428249f9811e0f4a4f5c9eb13f213644f64931915224c24ffc9ff1613133c4fb4afd808a046a4f8cce5080a34ca4aac0f90ca524fe29186ea9257042446246ed8dda3bc246cc19302e5233e25e93049113020c0ba487d886612c2397c6671b2d1bb610e8eda8d8b195423293bc883b08d43a2841c8a53305c2028c02883b197c29d85fd046a17942f483f50a520eac1a7841c8a530f2429d85fd046a17a403985e5011e0d749ea83a104e60a340f982b5014e037c015814702e914167029460883b08d4ab29339248a0b921e4c23526550bfe17e82fe877717f48694189a9b653e200dd2d70e8e10c41d640018312117c000841d0d8900060c4845f12565524000801b2a9a2ce43328b470b5a2e2a00dc18908be000400d8df5003224ac65086e52aee0c2c18488d90a0900060c4845f2a9224ac00083c9161100060c4845f00360eec5f5801912563284372957706160c2400085058efa1bb429743c987fa0f2424c8bb70b59126661b846f18050f266d0846f19c90eee1dd818900360f246718d9f08e2286a1e4c18908be24ac1e4829f130a2cfc2388b16879355240c4845f00321b9424c86752aee1a6c0f782ef0b3e0c6ca6c93ae877706246378c7f08e226f2129c1ef2765006eaa4818908be006c4958657077614141298529079114166df8baf17d22f1c5b98bba879336fc5d943bb8312117c00d892b079224fc28284650e5e12ec1dd8c368e5f11946be450587fa141459943c983121cbc1e48bb08e5f55240c482530e5d14a657e846508fe27c200dc019029614a489082eb1be60b9c209801b29611cbe22f892b0d4e35c43978dc1097622246fd472f8032052c294912105d60b9c4aa8413296114a60a582eb1be614a411b887c84a755240c4845f1256328400c86e50cea55dc34d8b6f05de0c2c184859f1b7e094c22f8657119e1cbc0f7960d2979233e29a88cf0efa30a429781ef034215443f1915918f52e366b88a1b08ce367a495cca100321b84ab2830d28060c44149892a97172e3c2378bba968f30042378c34967333842378d9c96132c245c6848713252c26237847313192b968d28ae495fb34fc23989e295cb350423989e4927f) (ReplayFast.packedGroup 6 0x3cdc4c08ee4abf70c0496355f59a3e4cac17d80fb26e60b72862c6392189578e0d193faa7634ec42a941378d0a04dc395880a9b03578c6c055ef8c0609d2af3c1431ead57962648a76abc74fbc6d455d7804e005c08a5353a6a6041c0848a60a6a72a840828c289eef3ddc54b8105183d3dde083810914b1090e03983f326a509061218f771eb209047b74f9795ae0414633404b8096013c7cb55cf8d6a0cdaae6c4d11b11572e6d488b31b853d260cc8f489d1b3c2c74681311ce5572632782d8ab7b2ebc2f252e18dd24b82addc6752b73205416c55b58c06106a3c7c0550f1d50d6a1a8eaea44b093c91282bc91ab10a446a557985d60b9409f9578ab5b067c27c55ab8bfa08d42f453598056152411d9093874649b2053c0a701c247541e9503f8bf6180c00c4d5ba126578c6ad409181ae0242378c6a90cb21bc24fcc60313f1403614c9358855b0464670424581ee0ab2121c243207e091480a4243848e090c80655a981e2189c1fa85e8a6a301b4ad4425b81aa096c9a855a981161cbaa90c39d296317ec9444707878e4dba1f4c3e90e0d1e9e8a682168f1f075c7f344118cf6164a005c27907ae0e242b684110f4e1e3c3a4800aa623161c9888380a6e317f413a458381c6160a99ec6bd1241164636991fc8b17162c2c88652a65b0b44173458d8b1216328cad5212a59160e146919486f3160c1bc4e45a2ba39128ebc0a900c1014602880db01813f9e884933c8823033c20842a387e652c20d8c2a3063205fc0d84141a3ae050279cc08302f12dae6a1932d2b15140e2818fe6946f17d42f98ba293d311fc2428d5487cb0f9479c49918f2627a237ac6f5132228fc0848a36932304140838b6a8deb26444af810d131103a607486f486d3011c1b4497b808a04724aec97b12fe04344ae4f13a6e64dc4139476986860d9a004c7690b0600241bc4b0d9e1e3b6c10d8ec492df25bc54e810914bd1bb63768f0e8f273c4c3c98a649303086c76a497d930225f2512cea904363aaa4c0c981035a06945124981961a068c515497d930225f40d4895ca85750acad595a92b563b0a587c21705b92bce5798adf161d56aea15821f04363b62ad4c21d1d7d56962fb8254863f06b418f850aab43177c1e941ff86ce00a40ff5599802a00a41b34ae98bde2ba2acac62504fd1b1633486c4aaff04146d6557d8caa558aabbc2e105b155ce036807122f155c6011801f086931e605980af00e601bc63c556f80da01c435a8272aac310d45d6555f8bfa4982a2ac4c528a9498e93185e6aabb167c9e7516d87ba45b2aaac5ff11c5552e2b68f229d83131ca434e539d82552c72682411ca5552e12182451d85551e038806f061a0bb2773c44b06cd3b067288ec1048e3b9aaa2c2b504d954fe05980b10f8e189296ac5ff25a954ee2d781ed1dee4682a99c6a70bde132c3ea552f84b60a2c175819701815466357948f8b5e523aa86d4ff2a0b08c417254ff8056054417354f98736138c25754f38a76009c11a8efd24b60bac1fa8151075553c6038807324b553b611a80ed29d709cc06a809282070aec08182bea9d313143ea524587ea4912a72c3930b91493e3ed8e499c9219042a94c4b8be6150a5b8caff189607ac5b84bcf808e493c1b34b4baa662d2c5e754e38c820af2a6ec65f0cba1702a48c2a929214dde1e180d726ed525e2fa9496a9b706ec29554d9879a4a32a67c0df04e9532e2f694e4941f26bc0f78a0ea98f2a8c0848a6293ff11fc4f749d981aa05e24d1c9a312d204344ec49eb93d627fc50451e189fe0e54863863f23c113fe2f78395097a13faa5ed3e11baa137aa5ac18d221d1e8e3de87a2a9630d3c25383b2a94319845e5c2d705b6066c5e5812ca9370c0419b549783de150aa4ad2f91269524e11882eaa48f0054923548f83da150aa46c61109bd520e3008564849b1b7c126879a9bab0fec6ea547d8c225202a3ac3a30e8d518e1fd83f3251150aea158ed2a88f012c0278e8e8b5b19942fa85ac88b71344a304095884a19b436184d308c2116a01ac0350129417e2dc85a120bd511612e82aea86f19949a647d98976109c29a807b072a1f62892d44f084a44929d2c429274947aea4a82ea8ecf0fec8f543e5a86e1d9c1f2543f81ee03e42584e0580e20a4c702543782ba0f92814c0f10c460fec36c5007a00e40648298219205d401e803821f043640a2803d00f043a401a183c6e3060e1b62a00c6a7097218ba9fac52701c214aa9f8c65909921f527eac6e509121a6a7a6c01721c10f967a681571e85003e1f2800e8ecf056c7ea45a18b421d9c5af53ed96a62c140f78aeea7cb07a40f58c588b434f945a885a116b14f962d485af1bbd1d9e6f485a51bdd1d0e2d88de8836306c43a18766a7bb3a2c0998efaa7973b3c0998e86a77b085c166914ca76f008c1b253b38156106a9d7c8151a3d4e7e289819d089a10bc096539d892e054a9c8c0f7271b011408a53858cfa17029bbc3e908354dd61b2802702294da6140878aa6bf02a405e841aa6af122489f531b872612ba95dc01325754c662fd85f906c94c568fa932a9af735ec7385305808e00ac1ab81fea60301a40338f40a59f156c0ff52bb804e0d9295ac05b0a5d2b062fe928294d72b044b781ad14d54ab6372852ea53f14e42da8564991756e40c78172806f00dc08d4a7181b2))) (q (ReplayFast.packedGroup 6 0xde61b383630bfe51da004c4530012001c1bc4f4780ca01ac7a34abb95b62aec26c8aaead872fb414f8c9a8c1f0f6c13e860ead830a7c5f556bf80d201940358f6895232a44279501d8cd24072b5ec6e11c455aee32996b9886610c401546fd80d61bf2548c4fb0dc21b5a542ca8315222a141bb92b2ad6f119423b8b3aad6b2b4c2f78a8ea69300bc0ad9348ad6700e40fe56b1a4e602fc66856af8a5e064c29356ad9eee24c2b55c44921e1585637084030a56585429356118d6a17ac18695652c221b5ab54d5ab07ea3bf2b53c03f03f954262619508ad4b121c23789f2ad4737246c884d31bd55a866378a7f0352333ab4fc6790ca55a762fe854904661792b4dc23522f15a6632d84c9021a252ab34cfcf1ba55326b348a8f098a345a822c3f520891cc60388730a2cb02a405e841e9b9753246e54cc189a2133c6604ca5a39e0b72583d165160e07ac0f68b7894f732942658a7aa327132c4e8502fa0f6464c8175459a8b213242638a90ad2f4d4c4b9810d1359175e32885d70969276e2de89daad2b35d423c8ddcad27138c25956918dae375436c4cd181c6107a4e6cc0119a211b44e65637ac6e37ea7b3c06900ca3d9ab47c6e328495a3611a9160a5b723fc26292da997f30044fa8cbf0906362a05cc0b907a55a2e2fa85f3173d5a2633c84e508055a1eb11859c8c8b11a421484cf0c895a162df840ead0719ac2689130a9971db46c3541f8cae532a8bbc1a31cd51c5623d868487330e648bb871486fb19541be51c1864247043c08637283d5a063089288acff19042ba53b780224edab3ec6670b521a02b3dcd6b0bde33d26c3c7cf0f0206b46c39138acf3405c82882192059361e6c3850aacef14ec329567587ea0eaab39c5352761399e0998e66ace301b413651ad863a46b48d0566f842e4dcc144826c932317bc60b47938f2626445528105185959b600f8114acd7076c0fe54c7804e005c08e53238a56063c4f34f778c2a4a2262fd32318bd276e2d09076934b3ddc4ed810d13494b0e25f81610e6e1ccc89191271101279e9fa81bf0a5526be18e87810f061db440292c292eb25d4a638107020a30aa4bac9e712ea04344d74f979f2e286ab34c4c309962b0ab33d31718cd59966fb85ed1bd5598e50685ed142d596650289bd035225ca460cdd911822b5a947d28f2c754fde9fb84aea8cb2b2c62b8d6128ca37a2b21cc411b894be62f992f8ac2b0384b2145778cd615daa6dd2392cb1002e10e800aa95f19b4a5753a5897a4e92938c19324e1309e0128c268003152c00053b981764ee295bc4c9256d0e5e1ee8396a5d7192497552cf8dd2536a934c0e324d11d9e3698766a303076c967428f87ea460202ac055051d0dce33e837286731b8419c54d982d25852980c065260152ae06b94d8a5671964959462f8d5218ba09dc3f302754aae32d92aaa8471964a1154a98cd252a2725c6731c9551a60c9812c8dfb032c37e4c278026309a364c5f30d911c662fa8718a0af17d482b53b9860a4ee2626c13118990dce3328372971b2b945c652d38bda4b4a5e8c4bb17a14fe627794aa99931324a344cc38dd24fe2659ccb31992134c6614725a1ee0dfc1e943f98bc617a41fc8724acc3195432d8c469e9312ac7a4513b808644eab2fc04106860f1c1b2432b86561ae2280c1330a011c1606387048e27062c389565d89121b9429352eb8c9a584a536c113022207324ddc9bb034a06b453649bba5d626eaa4ac4c308ee5252734c4851cd24522b2dc4cd0e15596685c8018acaf193c9c484a9221d468e8d1887a97372e6c03d56558cd211dc2608f790d05483e0c9920eaca7084c0f1565189121132b27c7db0a62153ab26c489025a03d407e844ca31b19e4ab4830d2319592e18782e8ac93180c8a55647811e340413a52f9898e4be24dbc655136d591632f9452ac870fbc80656418626500ab1fc4c7233558f62da93ceac774fd420d8526ac7304342648160ac6f37bc3048df4ac6b0fbc20f45778a6e18242bb50bd830205fc410425780ee132c85e82569a7307a40f58c56995b052cb004cab8cae196465649318bd2178c1498626864b24c41928cab13ba11c469c563388965892773c0451dcd58c606f81c6ac5f08ec0f15551808a112c88a811aa94f1314aa842dba94e4c8a14ac2d905b60a543d3562d8aba16ea351c4890d454b3632c92ccac5745345d751a78caa469ab14c301066f0cdc9c4560983da407aa4dc6e32935407e32d87fd0d621f2c3ba94e30aa13e7629886331f3a179280ec46b2c113f36235887a9f5b11847dc41259f5a3f947ac8fcd203a407c1dc8124aa47130ca915627833e1b4c0ba83fb029613ea19cc67709d2186c36a43378dc60ce419b8dd50dad5896022929506cd588e1a68722a4cf02ac93349e1804a00a4afe92d506cd25be4b789e1020e04344d549e193c20414612491d89922472b0fc175007a05cab0ec043007e05da8b6c06b22d9586e3fd86390a9d4e6611a94f3083a4e62b0cc5fd023d585e07b8152ac2b03dc0c68152ac270d341c1532589a24c92b07c50b0f9a12729b3c4b909a24d9c24f5537aa6e3432a03c5e904e60fd4a03560d98823772a18c5fb28614876323921ca76307b49d882c29d573aa475682191d55582e2fe823504e50d461a883b0a7cf1f6c3b693e70aa146962f691a49303) (q (ReplayFast.packedGroup 6 0x57a646e96b8abcb2374b14552f91ba585289dc8dd2275543646e969087f323741fc4a6d91ba29b219bc8dd066d090e46e824293c323744f053f391ba4fca0e6c8dd03994d4646e9350a2eb23748ba4fe791ba3f9a8eac8dd23a9160e46e8582a01b237480654ff91ba54baa48c8dd292152f646e950ca7bf2374a7f52c591ba4b1298ac8dd26294d0e46e94bc860f2374183530591ba4c12702c8dd1c090aa646e82a89bab23746ea472f91ba1cba610c8dd18410bfe46e82fe968f23745a3477d91ba1df296ac8dd25a9480e46e9202a68323749a152ed91ba4bb20fdc8dd03f54ae646e93dea3eb23748fa529191ba4d0241bc8dd106d495646e9290a3ef237495c518391ba460a879c8dd21e5428646e91f681832374060402b91ba00aa7d6c8dd2141006e657801b24aa1b7c32e8cd714fe1324601810d06c242e45c88cbd03de272c655c9130c3d267e0868107133d327e0d183208037495436f865d195618ac00d94db193e335ca1e8fad194d5536b048b16803749549418cd70baa197436f93bf194e33742e4801b198d52ee27286d08bab0c34ab285d50f35006e27287472bd2006aa07d0db1df9468e26791a2a4ab32f492a8cd72976503ca65946b29c952ee2608ccea81f495405a8ce30cd218aca078c02a8d708d4ab2543d8be6329a92accd7287a0d8465e94bb29ca1b84a35925509ca5062a72c5ed19b9532e2fa8b90a97717ec37086b90c96525492a8cbd19c6300c70f8a7ea92b139496e546b99c619a4232862b281e599c954543d91ba335c3708361277e191c6508311105a1df42488ba191ba1b845d053bfa17248e40005359a1ee16729aac62b29753eb666787fb0f5e3eb465e533b8c06440a987c62b2bb14be630394e4a54712343e3528f8c06047a31ac4c7292a18cc31a93bf00f524d697c8934a4ab12ecaf251db8212272a6fec603011e09ca3ecc395261d17261ca84bd084e1f642cf87c708be048c3d887ab0fca449c2e4943d09391f661ca87d9287a4c3a66fc0d7083532ee2f082ea8c571a943158ce4939327241719296939317ec1d190930bce150492a49c5a5ba194465f49bb87f613e2315d7151376117cb8689c90c56333c4e28cae937718ac65789bb197533363cd85d505d132fe1d1909305c612ca65dc6ad0c7a18ec53f8c03021a4e52636c5bf0ac929f646e96b923b600aa4e4c6e109ca3ba432792dd251d176e27286510c9a12bc2ed8e028da31d1ca3585d90e8918aeb86866108562724009835f0c561b4436f867127f237f4096830d175a0b746b4854127791b46b8686d125fe124c9d6970c93934a8c315970d0cf23332315c6a713925c3436892ff08be32fc6308cbb0c561b7c3388c6d020a29f40a588d90e1518ae353970d0da24bfc22f862a99771a9cb8686d125fe117c244862b9976337c315887aa5475c34215866126aa5c34215939b0da24bfc9148343068e4af42728bad092548a646e8365252e05449ac4cd5a1b6194a315c6a719aa1ab4355862b100620143ed954d2c35333646e842b273619841ac835706be4a8c015865302a24772368c44b0da131b665f86ad0d4e18f463689c9199a532c63049bbab825c32368c8dd2e1a10ac33080451376052c38586d1173926eeb86842b2676526c3388cbf137648a42158661074659dca8b49bb83861a9c4e48cbb199a26ec2368e24a93719c42448ee8a6775c3499d93ad89ca1b84a0c533b91ba4cecb86842b0cc2124c02293ad02961c2c368c6d126854eb6b86842b09264cec4e68661197e1a9c0e18e2513760e8ca8b93558a765a7a99dd70d08560784914c4b502a24e3286dc8dd245126ee4dd8ccc8da30b9c17586d126d53ba646e84e5275a58547014e418c224442701c4e5267537f618786190dad32feb878cbf09ca5c3265fc6a9198e5c3c27697151bfa0b7c65f4dfd91ba0c04aea949b1dd24d5411c94b8997f0c04b8a97130dc6124c4e68e41197e17e42db90db1c0532fe6fe9102939b273465f57158d4e3372b89c3012e261a9c37186770dae184466e57138b3e4f3c37186a70b423374b88c65f0bf21ae2b87c8e72e1b1aa466348e791ce4e22a65d4cb057d5c2e2fe86b89a5308c4047834511ba1cbc01582e31a515c2646e874525ae08c4b5c50cb8d52432ab83c18d02d206fab82c8dd0bfa5a6c11a85e72742160a49cc0df127116561098594978b2f140965703884a4b32816d069205a15c483c433d8dd20cf29d4c5ef27515c0676f8ecd04323be2b7fc5fd0bc95bf637481bb05f60ceab7dc65f2df3180486956f78cbe1ae2b7ac6a9234d5bce4db8a10ade3198491656ef9d12086474356ed9d564f7409993cb04323a22b75cfd50912193c2264a25944a3aeab74c2ef2d055b9e24b83aaadcb18048a556e38b7250aa73ac6a91ce95b8623591a2adbf023caf756dd8c024a0a885c6e1221552562f99494adb7124474656d988962bf2b6bd4310ca24b72444c1b711115b56b5c96d384760baa99ac04526695b4621590aaad9f03ec0ca8c22ac530c04aea9628ad9b4dcc16b5423a1ee1fda873d423057e18f432190e6ad971abc48b56c98cc22554224913aad8f14fc0eb8564a61f20e498785c896e32d2c5b84ac795662aa426c8ac6aa9b55346fa49c380de270ab62cf7d02ba3fd23a1c743176f2edc66b85b316a11d0e671874316bd) (ReplayFast.packedGroup 6 0x4b464e8e8d13315d0629c835f2e415cfe10a8624ab2b14e433d95830e460854aca5635976e19f4b1a805b0b3e14e4a4181f51a6a5cfc33d865f1942459420b841f06b20d54070961521aa125405a9337178a5c66b8c8f2eac6b58d45db573f87d60fbc13f56358b3e105c2ff94770a72011c1e081f717761654adecd9b2c69361607b82e69a7b0e2473d4b3ba6e656f2593cb3b164e11ac69e4b3b88ee11946c285a91675355e6a685ef19d534f66ab85a916552c9e69e85a9164d27ae2788e8d13d641d2501ca6b034606a4501573d888a194aa2dd45b04e1071605680bd03895cee33c956502865842b5dc679062a13ac36c4d3b89963c624ffd6bb13fe34eab9cc4c72a495cde08092aea8f717bc1ca947a8133026407252afa55e235a4efca0108ee277a832c5f320c952ce0d494b2ae6b132c6774dcb9b963692b99d71302295cc67d68652ae5f1944257572b82865caab96c4bd152d33ee0548cfaae57347c0a78c22ae5301040bc572785f6579ab92c67d0925579e68f932b230a579ab91c6610856194a629cc1b0986314ab90c6611f5a4cdab8fcf7310495c76593846b16555c6e18980c0ae3343c462a89eaae2f0c2418580c0a4075c4c901571589f2066425a56a78ca229b422655b9ab720b9a58ac26f2d4e09c2589cb1508ca2c4ab89c0450899446e33284b909a2446ab87c3eb2c455c3617788d7198d4fae9f586c087fb4fbc1fe52afa55e5082b6ad3e107f6137a44cc4b91131095e2fb8256ad930b74b5ec81505cd5aee239846513bd387e2648e1ea59f1b8496756b982025524994838c8df71364214846509761bec43d56a1a1fa2d12b08d569061a57ee40a82dca97f084c2cc473787f6524230ec4c1297d186e30e861b01811ca60d488ff0e6e1ca409e5485a90a0b9a3b4c9f9008e1da2af2c2ef1f39574e66e85352aff3b2c58b557d81120d92aa6c3a90bc532d665984d109b232d2a97c08f02e9545e37481bb0675532e26389b6a937532c66b46158c26185406054558c2650241f89288a6b34d64944543da30a0b72a00c657270d303e2fa8c0ea7970c0433c93e10f46137a97cd2bb02a5468e26291a6913311ac8d1416382c6128a00dc899003609a633882df2bc9006e44c8269003629fc26284bf199e239c663401b803609a46718a7f1806272cabf8e4188e632f26d6d0290dad328e33b95e480372264371930f0035226644c8269003618ac65186df0f8e167c6d68cd7199e29fc98784c52a9a300a6d6c89919461f1c00d86710dbe16ec1869419280613ac2c0964d05b9328e44c82691946070c66b8a7f19c65a8466789cb090a4be4a6594e51c8216842db90029947006c13488990dc24f2c651930f19c6272c6018cbd198e041423984bf1b594f2e37093f909ca279a9aacfad08994b3ea9786d4913331bc00d8cd7259e1b7c987848904d2195c22f862b19465a8444c8ccea61f17ac8a552cfa59e124a97ccccf098a338c3a1930ea59f328c66b845f0036198431586e119c632f49f789cb215a068c401880d0fd21e2418e82ef221e549425f84cb198e329c272842b292a4af436d92f919b9443e2f586b8994709a453f4a7986b600aa539ca73099613146514a7394f2130c5394ccd8cee184436e4ba1815a02f40df42a58cf2100a134c2a5003609a4666968f0dc619845d094db259e14bc5da84e9082a4c525d0c01b054a09a4666968f0602575433086e30d7210245d0910f02264cbc0ba8145108319e4420510f82f201049974ccd8dc619840dd8af529b6102257ac1bb03662bd40b4910e95eb1134327884084d30a94180801b0cc21b8c35c8af52bf61e6c95f848929b63aa4b478269051a18141588ccd0152052cb014269ad1e0c04aea826902ea05141544ea9836e06cc876873102960ba25cec6792c212bd6152801b173a2bd42258178973b2bd4a2a968e95eb06ec2494269860209a4131968f02d60ba2570d3cb1d5121ce5708af48ec71b64ae986d6854b0a946374401861a0c4446b9602854b1004667801b0cc20a9436f94db19ae5ae44e54409aa2e2e72200c01b054a1b7c8a586710cc2526c24488e119ae32f46639687277e133465384010baa3372200c535274a1f0c3f2961086e3196c86442a580360a9466b8c6f19c6272c5c894cb0802006466784090972130c6638371194d102632b93548803198431586e110e64fbc9df96bb19790dc61d18b9c854b31bc11f801b0c56335c67189cb0cae300cb5e8ccf090a06b420083b5061a55a4ab288d7027e089c11a8cc729ca337425c948f28024694abe916706e24f0c1ef82850549100632b88db11be18aca1e8ca7291e130cabe916706e24f0c13d84090802062c3b156bd8cc218ac370922d10e64fbc85c8cbd0bd65aee6638ca708e612f4a925577861a55a440a957690e710ac43956b98cae19c436f862b287a329c65e84c308da1f546c34ae183de2b82b48c3132d795a1e338952f290159de0208364a41348241374c8b902a322a9d9c6512d0d258e4cf8962a2a3239c33c8d1f27c257d4275815290830c04371938922a21b5a37fc8410dfe3f325d0c6e3259e2e8429784e92765515612d94b897434b3c5d084eb2141239e27288e6a49b19a48d34899a49a2264a2a566781aa025a46ec8dd2da958a646e96c88e63237439849c391ba270ab0ac8dd2d75)))) (q (q (ReplayFast.packedGroup 6 0x41409e4b83834a2e0abbdc93d25362192bbcc1a326b55dde14f8bbcaeeb4ca4bb9d6df127237f245fcc27117d5266030805900be5262bb8c01522195d7e327840296cb4bb44fc4adf95be2bcc0f58b64ad2f089c6fe53538be22e22529d69726a627924cfc5ef13a9258e4cf896314a55c269339254934f020c06046ad89921ab2476c9a711d950461189410950f5d7c543535b94de06b45614a5b86ea41b248fca5b26b6247c6424d49803e3522b5dc65b2a654d269e297088c6b11dc31a40c981924d22862c6312189278601089e0a5ab0d5496a528788924a1a2cac5450b295aae1a296aaa4e303849384c27804e309a66cc01b19b1586e37096ba9e8f019c7a35215898248523d1c2e30f45092e32d824aa6ff1a9c9bf5407a80e1792addc2df2b75583e32b961aabe31a948b340a7810a029a8b6c04f22d9352e2f98d4aa9ff12e4b07532589724c92a76c06d29fd469635391a4a18b1aac86249e1802a27820d8c0cb03614f7eaea93dea97b17f4a7651e1897a4782029d5d500a52eee2fc8bba9e7f17d4af84abf9e7e4c02534d5d52979296e534896d035a2afa476c8ed14b5303625f8c0caedf17fc2b253b38c9e4ecabb6c9d3099625c2689d5351a255dae17793faae6319dcb9857698ca64424704c4491c115cc60e697309a6f2a5425f8d369aab44a46aa5767aece2adc25e8a8caecf12fc2658d0aaecb052c1b680251be55d8e35a826e8dff12ec37f57619b12130c67f574b92a64bf44a442b784ca0ada446c88d1ad5341e3de865299d75d2c2658d068d5b131c4b2437786ee1ab426584bf19d55d7e25c8a88aebb5d7452b84c714a95d7626484cb18115cb6b968a9f098e2a32b96c4c9099633ca356c6ad06ee5cb45424a2d945a132c58e575b89962b2abaccb4d08d62cfababd757154213146ac5757898213245615735989e11dc61452e399fe17bc6cc4bb7976e33d42658aa09b974b8c6e554c1828e00aa6aecd5d08ee5302a84c14f2b5e12caa73c14f0969352617282e7045a05340604ccb999613ca589d4e719de12f46a449e996265cd454d49df93d2277a5eacba309862f5258dcb1b154a131c5494b1b8992132c67c4a27aa122c6c2628a26962713242638a8a8e270f9c3894a13962613245094b219642132c5184d1d85d604fc5744b1f945e132c58f4ac99592132c68e5755828e1cbc0bb82eb02e6020c291832d28164ae2ba4c6012e91516ea2d826eae935b7c13a80891b1d380e3268e029c8339044e55733ae925ccc97f5753acb62d22ba8d751151e12f455c5751899612fc686574f98e6132c537574da3fa14b25e1cbc31e115d260a89748ae972ad425e8a8a9a0f12fc68357498856080425a84e30f2d5d1e33286c0ae8b197c2ff922cae8733742f88b90ae73048c6224bb78992131c547498d8c7610ea2d9c1bb003116a61ab8b468b4f2edc2d986790b52169c29c898ca7ef197c2ad973c9c07194427293f71c052e9e26384bd174d18769b9861cabb7255408b45a98b660c342d454f590f630da2d4d4f50b6619e45db865f0cfa167caed80470b521b8420184e50dae5c743008d35175e0b5c88182e0ae3b318c8a981f7086a43e22d4d5db0b515c6633c8ca527c15ade15481bd0675576e5db94f50b6619f402395db2d6d5b6e07e82d8ad6f19e4b1ac65f24ed576e29c86790cbe32842cf951b06aa084c99b81f7005603f4ae4933b05c126464c88c60aa2300fc0218178a9eb169c5db859f28ee17fc29c9483081e16ccafe9511062653d2a8dc5392837506c1a09582aa232edc2cf94770bfe57f435a85392906103c2d98e2329eb08f4ab285b2a95b19e46d686d7052e0b72380c4c30e0252ba98dc5f71a2d351eaf484ae9a0334046a38d589a031304a7a4b278d4a1a9c6fb45b38b4e16cc6cd8bb68e2351b4266931a8dff131c68645b38b4e1bfc5db87110bd617e42ff86010b6630a4634884d182e467c33297388b6716cc65789cb19ca2e4423f81092a351c4637f85b318062edc2cf85390dfe16cc65789cb19ca11fc08486652a22159237fc5a70e221bfc33e8985295a0b84aed85eb164e06ec68091c52655576e5db867d295a0b8408786fea95b2614388918f176e14e432f867d295a56561a29338a95b328433d859f266e4a1ca56878f01fa5b6aa56c67b2b054a1e07c8afc964f2d845998a330d4a19949434b139632132c5144a13898e289a388c711162611ec5994711976e167ca3b85ff0bd6576c5918b611666131ca5246ff8e22169a2d4cb270b522d34581898516661bfc59f461d842e0a2413745a98b52284c62e8d670c3a373a2d3c5a7162e16a466d45a78b66169c5ac4e55ad6e5c724f5c2af01c91c465db8ca10b3e1c4469a9741176e19ec32f91090cfa122c05a859f176e1c44300915d0a72520c0fa8d350cf6197c650802b266e2554b0a80fd13d60b8472a83330d71395627897188e232edc3888d9b8a7219ec4c6cca10b3e0d7c1ab95852e411c465db85390cf6167c38891532b06084c8dd4711980219f42499635176e19ec32f871105c244245db859f0a72103c33d94ad2b051c462cf85390aca17fc88a867b1caa4574207959504fe506c1058d9b0e2208540a182b126de04b464e8e8d131956562cf85390aca17fc88a867b1caa457420783412b2a560c1bc80bf015a02f40a180410562) (q (ReplayFast.packedGroup 6 0x197cbc4867b064e1ae419981790082441c1b143278bf2197c1939789303e14ec2d3945d0cf6347c32997eb08461a1440187ad2ff96086374830309be5b54b0d96b72a99607e2fc810eb03b0c0cc0dc679066d6056300865f30296066371914ab02f130c4db5815a29655bc1ab835f2eaa08c4137832b05c9568ead18dd2aeab2d1c015844b2ea934b6c098d2d234d604e5a684c3164560462fb89b6ae73200c3d697388b530d7c2d4580f9b86048c6b9580d8bde37dac05c13f29dd5ce6b9c8c28a7c72dd42fb8c16910704349f188830cfd602606d82749363180432f9102935726ac8f889b0a96b1b8c180833b220252d492a580794a63912b52c6550faa25043538d2e9c835a947205805931e04145b45803874656aaa03c235280d6006a5e80412c1529ce3158a732bb15ffe1d19431126217741f780b8affb10ecbed89411ae526364c687d4af135e2420757fba6e6083c904543da87a0b9a60ad37318292c862488b8d1e612c7e58f959f16415fe6ad8832305c92bae23d8122926b11fc49a4ae38cca1a948d091a710062bac73f85f315c5555e236955695d72bac2fb8b1ca403020c900551daa3a2f4a1cbc39716bd2cd65a7898708f22cd244fc89f1ba55e9ebd38b5aafef4b14b0a57f5814a02c415a9572afe35fc43294fdb8c0e4692390c7211fb55516038806d014a02c4aa257f391c63eb218ac67901760c546d657f183c63eb2bf7d4f12a995fb618a971aa56b144c3be83130805072601d81c925695fae2a08d0719995fa612e9516ad8328d4592807715dd4d6676e82191de929062a09358947728f45208e0d14750e5eb608c98867f0e74060400d867e00341cb57e7ac3a5802aa6c6190c2e030270bc6cb2a991f0629a87c10f861f743f2884b1c2e173a15bc03f056d5f6e67a85f71761388ebed8b50860b1b8c1828e22afcb349c2f98ddeafc70e5468b57e187464a5c25986510d9650c2befc5f319e95f7632885e2afb717cc59157d995da17dc59157d7a3e60142beacb3f1692426c5a657d3af862faabe8c9990bee2752bddd7bb1b915f3e3be83d2af9b37d42f68de8a84f0a6ca1357cb918e188abafd75f0a4d48de32b9236af930e5431757c78cf20b648e786d8a13f02d484f57c38bee34c2bd1d2e502da582a6bdcd7b1d595e5e6e485f31a2d300660089ca9e4f5e5c8fe8f272f7103ce88480f2af2f58ec05e89e69a4b5e8c1734a37946e3492aa6d5db00e2436caa6802aaebf47f4bdc4509835a1422a7ed39b2f853426a7e84bb098e3422b02c6331e8952561fd8930997f5e5c26484bb1571176e27285db292a32fcbaf5393a7265812284c1a31489135628484d503a1348e2f986b08ed7348c3b54d259a4a17dc5ef4dc58d4a1aa46e257c5a2e6497495e57c3a1b65c8abe0c0bb047a4e82a6fc4c729bd531e22594c6af7f45cc91f85e2af7b0234015560dac1a2faa81ed03d1d01531ea6394d0af7717d45e957b9ad5e06fc29745d38a92174a08bc489022d5ede25d84c9154d5ed60e2915e8ba7436c2e980712bb5571eae38ddaa427502c9094f999ae63e646b554eba9d637a2bd7c059092a082a2eec0ab015a189a2e9c0f121b617742e980b12f5d564e3529592a8af515c7954bab975617cc2fa8b929f9f3f3c6eb54eb8be634c2677d4eb04dd2eae5d585f719dd5ece372869eaf6327542f98a0c9a0b13146824f458cae3d124dcca03137146de68b847719e936d68db8db4af5f151caed90ff0c4d5eb61d0926caf570fcc2f35695806a05d25d4cba90961287eb4a8a1e866b0cd40ba568bad162f6c2fb8d20ac875eac4cc560d8bea37a2620cc412c1a590c2678da2af5717d450657a9a47e082a660ccc106cd3c9e1f6841a980b01dc6024e6f89363c9a736ce6d043239babd3c5ed16a15e960138366a07b40f474b459d83c61cc42ce57a3902a0b52600cc0114095e6e87b923f0fed27d60238364939b27d44e6544baf363372600c40513a927d660089f4a05740ac2b5856d20dd40ae815856920613b96a258edd0ad23b92bd0d5a90bc94366aed90d92b52151c87f55db8bca179c03990daa8933b84a248eceaa970114aed54d1808a0d9aa25c56b2a9507fe2b081fe9dbf512c76f4cc18682082a65ac0ab0176070212cc25929a132ce65a8cb31982334a93fc3ed0a552f0e071927e940f2f0c78749f5940e120c23489f4940f281c2388d8aab970d6420b5117a22e572abcfd25d247e5202bcec66d1cad5e6e7e88ce4abf3101469855cb9b12376c26c95caa22f22ccafc95ca9dcf0a34311447588ea445a08bc0451dce009c08b57998e9a0892858cebb1d6f42c475b57979a9e12fc55048d18dfe2342559c4c3097a132c5594a3f947e132c5c95795890e11bc4f7569382960784b4995e9181b47dcb0f4a5994b2132c6065793af26132c25e8a42af2728f425f8b96af231f6c41c4c2f885630bcbc7c34309692a2625f84bd15115e360e69336a55319a423592a8a5f717cc4db50a382024bec41f442189022e9421090a2ac1f1a0440188050fb6583a9c1c07100da4e0abc5c63f088147760a591dc86ef1abc1bb512986ba00aa6aacd55225212ec6d257898cfa16fabc3c5f116e95e1602c91ab04e95e0ebc1880294b3295425e8a58af0719545309533182d5e0653084bf18895dfe1778a68985f10ac6178200aefb) (ReplayFast.packedGroup 6 0x22feb5490db028e4b921ddc9e90b7a2c744f491a110061f6c31a85bd012e0eec1c68af1117e2c8c0f6884b27ce274c0848cf2917f18d44f485bd03760eec45f8af1012e0e348d0880510061a945d18655291e39d45944af1812e16f44f483bb071a06ec33286a5117e2c4c8d343bb877619245784ba3898e30424f4c9e90b7a025c5d18ceb1a2543d6ad596a90755344e4db9823144d33ae1e4838c975751742f991b7151e220c67a4ba38cca1a9404b9507234e025cc00838c93d318d42de809713d219841dd838d17462eaca478b229757523c4db84cb14652e8e690866107765d6c5d149e98c6a025c4f48bab14a654ea608c5f329ed27a604b89e90cca1a948d397b1298635825d5ce2316592e8e33286a5071a469a596d48f142626da58ec6e922962bfe17d97e926552bc62fe8dab01da582cb5494ed254d18d631a8c6895c719841dd4a2dab5e13e231ac0970cfa4c9c5168635146f50dc6304935af22200a31acc170b7a24d45168a37012e18d457186610bfa0cac9534ae38bfa452cab785f304de09d41198089302e19f457f8ae30a825c82571c05926e65b8a49ac5bd145a468440187db182e24d433083bb1072318249ac66512692b262fe82351dfa4e8430a97a0946f28dc60b950325f529ee1ff911a8c6b313c31a8c28946f28dc33083bb18c25e0c8d04a37aeba4bec60b4935985224d44d64a2d812e315a2dec0970b7a28b453d8a370b4e525ca478af095174314b0291a694f728b46344a5da92e2e8a516c5bd012e28b4b4585a70b5a2bb48d088030fb64502516c5bd16062dd42d391a110061f6c9e345bd812e37ac2d380970d4a19942de8bdb14ba5a2c62b91a714f6169c8d088030eda20142d380970cfa19545168b1d1cea5a82516c5c1145929765ed867b0b4e19943528a5d2d16469c67597232656347c0a885412e5529765458ae28b7b169c33286a5012e2f6c2de968b1592025c8d088030eda19f42dc8a5c9593469c53dd0fd1a25297662b8b51145b07a416181011abe00d476945bd812e2f6c59685a70cca1a9433e85bd2d16469c5168a5d159229ec67581e92f8a406c1ba8d90965b169c04b8ae315165a2c4db90fd16252a2e8d088030eda199435289e9234e2eac2fb8c11151607a487a4ae3963a2cb42638ae2b04b5464bae5823936e523ca8158158902548abfdc88318b55db64d486f51cfe200ab7cc299067551e623d9478935714e41af97fd13555a9632f80f2a9430c34adc4097abee19ecb52867d012e0b8429c94a104263284ba056cf8cbe4e6c21596cdaa5a5d02b52cae5012e19f4170915d09223c2a4c6c4c708f626325d3cba7172612ec5cb4d47a5da351ab33c1e9201d44168828730a39347248e7852aabef025c33e85a70b7e45741708f0eab9f5fec30e5575892255d2acad3352bd149fe93f852ea0c7181c83155758b7e4c5617090769e2717dc6864d8faea2469a674c151185d31b633c830d2d9a55924c6c655131a200c33f86312bed26363d6898c978733a42f78d3e86ef4eb41bb4b1f978a0b62539d3591d91286610982dc92831b8cae744f38ca20a5218ac6e327c25b5418a84f2864f55d44ce40979c82025a092d6d51a3e051498a4097824a2504c0a8125012e0c9c00c49abaca65d0204bc65f2df2049404b8bc312821ba40dd852f0cbe0d7c35c932f0896357a4a0c67d024a0c9c04b95952df6169c68f90fd027e2504af984231a021a1440187ad0f7e10ec6b58cf5216e353a4a0c2ab00c216fc24a8f30824b25043008125012e19ec32f82fb0df256e24a0cc6d024b025c33e8d8f024a180415585bf251a0d7ca4182730c9a01c4afa92c4824b025c19398250cfa049420b8327077e169c53985bf30450496193812506e70bec99581431a4904963748327012e0cbc8f98bc3235614b426687970b4e0dcc33f8801215e200c3f4867d0b7e025c5e1832f2cce0c9c68f97f9102a00540128115207a04944a0976d135628741df8b1f03d226624a0c3730cfe200c1df865512825a9456c95331431363e04b867d2b2a18046c785bf1e26520c32682fb1a3e5b3c16e58258dc60c0c33c84df051a40a2ae7c6791b59565604b8327265657f4ad84097812e14e432f95cf0c0209bc13a93b500825654bfec2312e415bf6374974cab2b56541b155cf812e31b6193867b16430bec9958d1f02865b3c7ab40978cfa2c8404b8c6d0c0209bc13a808900e20d5c30085bf1a6a5bdc5a386e9092531b604b83272dfa006204bc67d012e1804ae78274812f0c9c04b867d18d9025e19385a70cfa16fcbfe86e3060619e426f8dad01560a5c149809700c20904a158aecaffb19f42df8327077e169cbfe841714e6608e249915d303f455410557fd8b4e1ba419380f10cfa16fc17d8c15067606f4030942b232e3cda590cb210b4e19f424a85bf22ba3cc26c7c5bf0082363aae7d7fd0c9a549e2df948298db0beca9395cf0c9a31b2bfed32b04621804afa8ca105f6197c30e943d00825fda590c5a70cfa043c2ae915d16410c9e19394f106be14ecbc497210476594a193d81f21520c9abf5c20f2f41441e57e8178864f103c33e85bf0cf6445429d865f01e6197c2fc840f0a760c9c33e85bf0cf60bec68f82d70ca6160425685e2864f103c33e83270b7e19ec2fc865f0df209d40209276864f445457e853b0bf2))) (q (ReplayFast.packedGroup 6 0x2ce40ba4c0b8c2a54825f8c5fb07a6178c93680850e612eae0a382ea972f52542f149bb972e2b3432889ba972f17ec5cb90cf15992e5e0a597e0972b10ac2768de49727044caff4b699f5a335239bc6e306020c4441693890e6e1b5a59cc0f715f92cb6a2089ac892b12546604af78d6a0cea094c129267e2b5611d802a867f185419f4acd8746078219fc5fb267e178c38e833e93770e8ca1894752a1226ea55acc3d18512aae0148e949517134c61b4a8583ca0bbc7ce855091bb052c96b961f11b928fe51f872e94bf07e402e4a5d94c213246144a599ec215c47c14a5586a610ac1ad9228949307945214a45811a0d9a51fc23b05c928f62fa8b74946f08b4060445b88b6418c9eb4945874656ac95386511289289e51384b9097e2b0a513cda9098a2ae2509c42b13ff50c496e86071671275e2698aa6931f08d4af243779c0e2a2a092c097024a348404b8125131e541c2d3837718ae2b2c1be81051419268617095b8931f025c092975b012e04942d38377136e263c4d08669234e1aa44eb837d020a5bcc9d68db293af316c9d68c3e9343169c619837d020a27ba4c7c5a7136e2aac5668669234e1aa49d68ab48dab19f44ff94648b5f1b84b0d86792a9a1b54a0184e92e35049609283770b5e523c5138a3e8b5f284c60b4377812e16bc1c6412586ee1984509805d012e04944c7838d1342275c33c961b0dc242f41869403287a0b9c4169029215616324ebcc751526340c4eb90ad08e6202c3958a369343169c6308c1b0d4e26824c7c12506ee284c2d385af3002263a4d0c679217a302c52c924c931f305ca4b8a5d0cf242f45ca8669172d04961bb8a130b4e017404b898f071a26dc547974f134226dc51e81252ea128f68d0880b0e56117c4ea8a3783465df24d0c5a7146d263e2d391a110161cac3328377142601742d78a3d300229144d094971826117c4c79805034604f24d0c5a716d2468440687891342068c8978af6948b2fc4a4b8b7c947b169cc008a3c8b5f025cc00968a86ef0ddca2e85a71d520ddc2d380971756381a1bbc67d149216bc1bb8b1a8b5f29242d78a130b4e19f45228a5515262a349d686a70bda2a1252aca55291e0df40868b1894ab17b46798e1f19f929166048c610d4e17b45224a498b5e284c2d38a490d5e2cb4bae4a49a342200c3d6876d136e17b46308cf314562a322d7c5a70b5e5d74a4b8a49107d16be50985a7012e2924b458a3d0b5e525c1be810d172516be2d78af6947b28f452a4a49ac1652f497292a701da06ac009819702a65aa427183a72e5d29169598c0a94874a9c3d280ec94570434a094a139486284c2f9901d0986132c5228a492a06523c5154a49897a130c33c85a7217a2b52522c6790b4e60045249503292e2912524d0bd2ea1290e509901d099612f4263945d275a2a5a509c5f30b4e407426184cb097a284c52f94970092290c5248ad5aece36049a64a498092169c88d85a715aa2b3c8d0867b1006593cb914a43b002290c5248a658cf61504b914a5f899617cc2d38a6514b2468440187db0092153c52f8531232719ecb914a13b04a284a8a0c9350d09446ea21934ca17b19842158e030ca5428e2a09336a03b17cc51fc5a71d5118d62f98ea88b5f16bc5b48a3f0c693aa632a960f0c6618c49c34b97a92e5e4cb7a8b969c3b07bc9204a3da92e28f2703c77918ad352e4db879306f91ab6356919312cd304e8d088030fb6352c85192fe94bf304c2658a5e947f17d42f98b68907f28fc26384c914790df61be86310c7a20fa6d5c1ef00ee3d626a5d1a1136e200cbc9944114b134b6226971326e932ae0848caa9a531b84703476b8a961daa689c5492c5d2a1e5598a8699d71514b294a8989722a222a3c5472f5921de25d887698231a9ca3d4b2987f63aa2589c6612e612bc605296b682c712fc0b146458d521912389c2850e2529f62f6901c94070c5c50149c9a796347a4e2c0711a5126969e28a7c928b27244e247f982aa269226ac4c71a950cdeae0953083570354a76412588565cca02ec1ab128a169c26a805d066e0aac092433789be1844b9d405d8356137c4a2828d2daa025c2d384d50cfa16e477383370bfa01749a181b324aa01c4139405d8bfa606426f828d0dc60c0cb6a93e1271e5244c108199091e02d479887f900ba05c219bc1ab128a0c0c33c9379066e0c0c33c8d1f182a57ea4a2c1ab0b4e135418186e327c20cecb6a9517194243b426f83030dc65644b6a833b0366030414b954d184e5c6226ac1ab09aa25144f4d6d527c2137c33c83030dc60f24650932b1a3e56bc11687bd055252d481482750d6e274e2c696c8928b06ac9f084df2daa0c0c26a86e32c36328499596b70e611de62f98c168b7b11ec44144d5812e16f426a968b0ef2523c3d1d49715d91de6a818b032d162dd431ac1eb151516f60d5809709aa4f8426f86790cfa4cac68f87a30cc2277c08c89a9091e387226ac1ab09aa4eb418195e722a113560d5830122a20bfe308910a8357169c17f81ab0c6a0eeca478b60877717cc69942ff8356025c6f541ab877627a431a85bd012e0bfc1c681ab0cca1a9426a85351d9634b226ad1a110061f6c8a08b5a83570c5c69091a110161f4c6e48949128a2834b5184c3090a3bb428284d50a160a1485e81ab0ef10bfe2fe960b1b5601b404492a705fe) (q (ReplayFast.packedGroup 6 0x8448f68939106e0b92108c445290651b4216864f04463eb41b28adf0b3a0f041e594bd036a49c43be84131eee0844a9d459d8e12520c21686510b3a502c4394adf83b24f540fc4873aee621cc2c081dd267e0062439ce4b03c600642fd95a08b3b1f04328864f0dca06d40dc965d2c9207e4109859c8f8310b432786612e1e1c8c1fb965d2815088ea418709088a48bc023835b0b3e10b42158651084621cc87a826d071a05dc171813f102a517c10185810f362b7c1118c61182e31143e08c5684470e3432d82231a4236cc5748de28447088c6538b2319fe07b466c42239b7e422c6dd88390fc61d4c5a481ed0445422e25e87c12c122d6a3e0c3950f8242da56fc9ad141a26146df838d2c12275425e89fa90e706842cf8adf10e533164bc8a0c95bf33146478adf18fe26f466cc4711d9d33162cf968b198a315c5ed8b5128ba07a47614cc58cae42542ab87e30fba1e241908cb71cea2e7c14f8b22996f2f2414f8b4890e75a2c66b88730aae1f8c3c48c6f176755ec58b4709a90651b4216842f0856194432786611faa502c0e190ed088a1a6c3e386b520e605dc0a2813f038e58c405595092d361c24303908b075617a411d8fe72c462ecc6598ed116e221cca9a8cd9198a1e7465b508b8c9e10b432895851a911c26327869b0d6a10ac328908b0bca4a2438490d6aa13189400c8e4b0f1e09d2a41d46d088a10b432786510b6a560c21786610d361ad43c7929ea8db02cc058807300e201bc21586510c9e1984aa3921728da1b9424485270d3e4834936862527660b14173546d815e02940e353bd8672586cb4880c09deb17bca364edd83ea29a26aec1f503e600aa643c67505c1287e6ae8a1e843b3bd4790821d1db909e614b858d2779081e13c8206806f05e40ba80f7006d2fce5b881ad15e72b7c5798bf303d22e12535c127034a2dc2501ca6b14060694643535ba6b60694bbc8c88a3eb1ad415791b323ea09caa08c5b529053c1ea96821328212cae650978c90e72cac4394e9d80da01cc1e947099a9207743844dcb9e0e3c3424d8e9c9b6b36d46e58d92a97704cc75d54958b4e19948d354758bf6600cbff4bf18dc252ea566c5fb07462b34a3a95090c96194428c8bf0982312f4608494b8cb607a44a5504d84323c148d5904ca6b31ba49644e8b8cb6252a744d2472361116e40188010f7e42bc22d4b3ba6e65fac59d4e8782323e7a742d56721f136d66e58db49ccf5254afd898a98ab3a2c62a821926b2114c7444c559d92114c7434c4d8322064c95f413598aa399c62681351d09399e7338e6aabf70a7c4cc55f997620a7c63d5495853e26f2745d49508a63a2aafbc46d167d579e4da89ec9de75bb4a244ec79e2e3b1c77955e5967e56eebbb8c7eaaf744bc5c8556f8c222902763c21f1d8d54ee014854503c647a472551ed817e47b2a83c06100b60364956513582f244d40bb4bb384161a6c5d986e5297a05e2a81d631017646baa7bc21d1df553b600997a4a9ab4ffc1d554bda816457aa5ad7c102a637ca145c28b0f353be61c38ef8a92b4d648085271a4e24b3a723c1311c8d3d361c08383015a3d3283dc6752f6528569249068939f273c50a837513ed41ce0bc8177031a29c282ac3ef0c4d40c62fc8e56941f0d64afb400ba0aa40c483d906f001641ca4cdca0f133538763278e1ca8f7169c40754658b6a1a72a2ecb51053e2f6aa21c29f04ad33ae1188ceaa86f0fcc27b54318cf21baa9f9c273127209d29f3d7cb29014f2e030820aa78f30d45d7879aa70f4dcc61a82e493af13444eb53799a6a00ac0fa92d4a6eb0d7c7d646f78dee4c0a89ac18d2c611bde89a86f6a6a75b7c04b53438cf2197c2ac973ca5f7197497d5327adb6194a97dc6df2171380e7019614a5af0e8c5dd52b58cea1b9434e434ba4ba45cc1c1834b095d4ace09082d88b8f19d42e3524d81e23e1272bc53b2f4120a633694cd1052395a920d14915ad48a62158661008e55ea8dbc53b286145c60eb8b3aa2374d4c64b50df83462aa2580c65b1601436610b95670f4d2d8e32c865b18512d0663b90d8930f261c5a78b63146a555c5a050658cae41923e6d1b90f9a4a02867c4c11ae12d9e2139366968727e41c987608b8f1b942e34b2b83da07ac5b342a185422cac25d8b42854312e4150479183da1e4223ac1ed08e942f640891352aad42b604380e4a1330a7c5ba5095a12a45c4576509583d607bc581500b8bea2bb2544c57d20152626352940c92f32a244bc81ed1311418e01297c6a053206c645501d85f656ec68f4f83a7fe0ec27b0c493139a426274ac4f11882105c63589cd0926425270ec6511795381e1ad8c209bcb10ac19b4d4986a60d6c5a348078d4a201a682d71f295d3146a35882d061a36b2429cc5110a630aa61fc679187d31ae6ec95f919c52aceb8b8d48950f2acc5434bef8d4a38c463581ef17dd2ea62158ba8963f17ec96e83a3172d2a260f794d49163198417d932b1a3e00640a2814711624dcc33d8541163d2a1e5438a891a09365e33c94a09b031b84b448ee909ca0c4c66a93f29a0717d470e4adf8a962b7a4eccf0318c10ace15990df13b1099e3018267024933f6038806d04e13356b0d86792569310e1098c42998302cc3914c759b2e53e40604c3f861a0b5a61ec0712ce1306e1ad8353147d304e0478b39a652) (ReplayFast.packedGroup 6 0x300caf9935303ca07cc0fa82c31f5a1bba315c49f19c6468440687890b3a300c58b865f093e0c5c35d86eb0c5659145c8462b893e0c5c35d86eb19c605f453f865503d20a7c6a182ef29b6235c1728ca7198e089c860459d893e338c0be812b14fd05f66018155093e338c0be812503ca16744e581051c82550226ec6b1298a469a0bec49f19c605f426e459d893e169c671417d82fa167226ec5a7093e338c65784c915ca220a111c53b0cbe251411a8efd2b560b9492292e5274242ac851417d893e338c2a5801b0b4e33948d08801215e088cba391450c0e13340be94e52dae079e66384d9197905f624f8ce30a96006c67285a723422004857862b1006164465786e7199e088c8a284cd2e8e0f9c33094971722180c40687890fd2199446d91a70a8612fc0f38cc708564b7495e90d3197a33741c98c6f09ba14d42e7831d0636069c0be4223893e152c00d8ce319ca169ca4b8b910cca088c9a68cdc8dcf18ac24f854b0036338c67285a7234220048579497172219948d194e50446127c6719747228a181c26684d12dae331a24fc7c1199e272c24f8c6f035a24aa24fc49f0e2e335c32e86e70eba4efc53f475d98061b9c24f865d2172272c08287c1199e131438b8cd70cae18ac5c8949b296d127e3e08ccf194e1c5c66b849f19ca1d743159065104a24e2495c49f19ca1f04667875d12760c723e0c7c1203a31ba3e0c7c114fe1d7438b8cd71396300c08281a3162e0c740f6948a8f83197438b8cd70dca4efc24f871719ae329c2f9875d0cae339465e87c1091210244678cc68f8332f438b8cd7194e18ac657842529be119c4e5475d85de1c5c66b89cb18062c5c0f687c1195e04243ae92a72a1e33723aed01d0e2e335c6018b1703da272c3e08caf02120b0c3b8875d18de2e449988f3e8f83407463789cb18060b9c09f871719ae2c5c0f686750cae18ac3e092a719ba539429a892b14fe041496d82c3199e1dc47ea87cb1dd524ae33a849f12560b9c40a82dd0f820b940ee92a719ba32f438b8cd70cae339447088d7198e10a426c90cd194e592434b8d488f8319d480e8c6f1396300c173881505ba1c5c66b8b1703da195c4708b91053e1f0453f88d705ca331c11381432182306c65347c1820a068c3e047178e2e272a4b4c67328c91fce300853b083a08d4a03909330011c5e601849f19ca1fcc667901d18de1c5c177913912771dfc85789398d8632f238bc717125719d4adc47f38cba1b943f98caf125632f458b8cab03d25b745c8492b898e48ac65347f38b8e1c5e38b85390b6a19d432e87f3125624e400c85f901de51545dd8183280a177c8f549398e2e16d44e58675180618ac3728fd525064b2465e8caf0bd63b04653492b8e2e14e45d685b513960b7c6378c03093e339447094111a6a5b740fa8fad199e32bc65e8873835a24aa3f9c7170a722eb42da89cb05be31bc33a8c030cba238453f810503461f04a088d3503ca07d47d69615195e32f465f8caa8f832c5c5c88bb303d2522a38bcc0305be1c5c3e08ccf0dca31bc24f8ce5162e2e4414f81e919b619ac32d862b2592329c12b8a7f250617e466e944b18225c34a1747c185be31bc24f8ce5162e2e440f48cdb139619d427e81ad17661e043bf876d215e0b0c080810514fe271c60a8cc72dd25b2238bc9cb05be31bc33a849f19ca32f4b6e8ccf06de0bbc89c942d0d851c3618e942d26b9127e24f8c028b5b47b4773449f8ce21b7c00d9419061a13341348c6f0b5a586c9d68cbd1396331c24f8caf1faa59342da82dd26e60b9224fc42908ce12eca7087ab224e55ac24f45ad9396333c2d68105080229fa2d6c6df0ce2006c58b8709195e1c340d682c30eda1e042d6957a8e1b0c3400d88e103ca07a45c8946b13564a82384c4c1021211e46c384538eda1eb422946ef821232ba307c2df303916b636f96e48b3b0d6466b412b8036339466b8c030cca169c34088030b3a336c299812b0c1e329a2cec01b0b4e339433286811006335c6018211172223842d685410dde329c047859d03ca166c08092a72d525a6c41b93288ddf335c00d8ce504222e442fe85a70cca1a0440090af0c1e263c953460f8be655fa2d6c01b19ca199466b8c0329ca574a095ccd700363394601821117221fa42b385330b5a5394a258cdd0256172c0f296968b5b335c299801b19ca300c1088b910b4e1f6c2ce81e50aa51676047960a8b231eb43b684c91455114e15f864329c10dbe60a96c884470bbc95342118b4e16b20e5d333217d060e33d853906aa0d641ae958324d60de20adc5a7136d0506bb780968257169c49d40efa846447a075d45d191d03267678ecd070e3b22017d48328da10ac3e082110386499c5d086e5091246bc917802f241a43bc3be835b264606447d6864f143100be24486e50ace10bc21584372f725d7cb2e86bb0036473c3de80eb044600bc7948e91026239ea017d4470186114c033859d1df63a4c73e8f1d01de060c0ad83d7028204ac1b7802f0fe61c34307827b1e66164478a402f805e056c03391870dde482c06481cb1d9e4754792459d870e39dc0988e8e844739147238e5e81d7088c22980eb1cbe0e1c72c44539d4a0e1c74f40eb88a60e1c74980eb1cf9114e73b80eb1d1d088e78d8f291d4639747488e7b08a6056c4b440eb81d61c5c8b74211a8da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e40fc8e2f00a30ee49f64039a65608ec025938707920bec80e807f06de193433c80510d72434c37c8333007243f42788c4101725a14106d51103ed06f61ae86ee817316842dc81f920be40ec812821927d900e601c85a10b7207e40de97ff09e2310480280b9204900e6b4281f7008600e41af848f016a25d473e41bd958a5f4c2d085b903f21d2c6f48bef0ff61f543ee87cf130e0ee4b048c5e80a30bec025932b04764e1c03f836f0cf2193c68f823919420f2480e86b50bf217642fd849f067e014410684af241e56fc27c405183f216e42d0849f25f212bc27180c1037a0cec12d805107560ee476943ab83f228d45a98aef160a36ac592433f85f6407487e83ab041b07e42dc85a11bd213c46209095204902e6535899a80ff0bec692404ba65608e465083c91a3e0bec80e820d00fe012c35b86610d66197c944849f03f2184c30a805d01720cecac8859c8173096c07183d280970f2433d854100fe0834025932b0476328468f82fb0ca603fc19f81f900ba17ec91c90d32b720ccc21e81530152459405c443da96203fc0a2843d0c2a00ac7d68085252a05e221ed2872bfd0cfe1e4867b05f61fdc5dd85812d9101fe2a0867b067e1acc329928700fd0f8e0898fac80ff347c33d833f041a1ad4944901d291a012c1e482fb00fe461416e858117761b2203fcd1f0a8219ec359865301fe083435a9289265608ec65081450c2a06dc0bc807f221200aa19fc20d0792407419f859f17761d0a19fc2fb1a3e0f2424f820d0096150433d932b0476328480e833f230a054cb0b90ab05ba004c32997210d6e25d494485811c410cfe17d83c9009652349958239067e0eaea8b81bb0562038cba6433f85f6347c1e4849f041a150465083ab0bf652c419f9591010a160c1e943aba91a40740258e94841b012ca46867b265608e465083c91a3e0bec80e85d9051e0eac158843d0d72127c19d86610cbe0304a6c824303f2302ca2a805d0b3e0834a8b83e2887b012c2a0867b0d66194c68f80ff08b6054c05e8c49265608ec65093ff005652343748393027e407421e8dfb18ce3e5c56b8a1b1b8237640d284d1258510f621185a706b6289c52990a90d0a200c3d687bf087a128c6a746c98dd2289c6e28b5f18ce3e5cb0683b91d15116e68f85410cf61acc32980ff265608ec65093ff00561ba41e4804b086a22c408983332e510f8e6e297d30f420f8c59a845b10a50f8e6e297d30f422d7c1dc83e308b758246f443e3983230ac62386c918b10ee622d93e52a562dda1d5d32b291a176402585410cf608ec65083c91a3e0bec05480ad07561acc32993ff189242ac9a88a3f036e05e45c990f087574cac1478d1f05f6407435c8661077247f41d543b9828e56440db825b220d0eae32f81f90cc202b405481532c2e009c1d58cc3153208342d383b91c6638b47158e150d7a1e4a1dcc20d0cbe198409383b90d4a4684bb68a4687732c1c50f97fb1ac5083632f81f90cc225d41dc404ba91a150433d932b0792347c17d901d21fa5c8c0a8804b07460a3c10684ad2be6194c0fc812512ea04641dcce15148e2c1c22d404b8cf6347c0a8814f0772308c87e87bd0c961504b9182fb203a04645e295b90dce1ad4374833106664a2424780b50b1e294c7e38fc51f4a3ef47d8804b1f820f8c37e46e78d7248e4315c5f906c10ee668f814f0cf61504b9190fd265608e465083c905f6407425795f30ca61adc35981f92512518c30a81190b3a0cec12d90a107a604944ba8e151c32386c722845b07721e322cec1190d6e381492a80d907a604944ba8e00893f4794741445b96a64f945ee419f86aa025a0c0c19f252105f633995968257127c67185a70256339400d817d14fe127c67188e10302025c149d745061a55941ae86ef047608c400c41818256339400d865f0cf255940c0922d0dc217e4300882d254906060958ce502fa29fc24f8ce32b82331cab4813f199e2f3465e412b82fa29fc24f8ce302560604637849f19c64684402817d14fe195432f8293194e116c86985eb1cea43f4663445b8526329c24f8ce302fa29fc66784c308b61074c088b9088b7333c1498ca7030231bc24f8ce319ba167422d8cc68b3b17bc8d088030fd21efc26883951dda4f5c41982ef0c7e04fc91882e888b705f487e8a7e852706046378c03093e338c8d0829303ca197c0be8a7f0cca17fc8698ccf08b600641ac8caf215248549a2842702024bcc663445b999e17fc401876d02fa29fc24f8ce30a7626ec663922708b50a4e24f8ce3030231bc8d088030f5a197c24f8ce3012e17fc8698ccf18060d6465791db116d060624f8ce32342200485788030fd21efc0be8a7f11c218ac2ce818105de235c17282e7198e051c0a28293012e1b9c1ae86ef06b208ec6579743097626da377c3550e5d1b9e116823106ba1df45b2429382fa29fc17782e7028e235c663849f19c623841498d5d197a1bec1ab8cae85270bbc0be8a7f05ca0764173813f11ae331c32f849f19c61b9c66e823d2e86050cacf80bf0526336c9d995f28dcf32f4214958703cf181c35e87f7072612920c0c59d02fa29fc31584fd093e338c8d0880d0f12200c3b688df11c2236c4078eed235a0c6c13e83e7099a06840c080cb22d61b9c66e88dd03cd1b9e24f8ce306360a6c0be8a7f11c23f4458b8d431722) (q (ReplayFast.packedGroup 6 0x19e40c58c45172a36041ac8c5718c2169c62795df2281062e1ac8c610b4e1a9c423818b189e577c25c95d883170d6462b8c610b4e4fbc9a6404986b219840c588470091062e24c835918ae169c2888c4f117a0ff433f8801215e062c6228c370bf60d6c1c785412e4219ec109956f148231a43039586871f300c2d383fd186e31741ba838e8a230d6462b818b188a169caef868510161f4c61b8a61250206a401c8bf48317062c2a58a3d128a211a0c5c66100930124634818b17ea4cec4e4404989323c64bc0842b2596200c3ed866106b2315c98b8839009231848518c5c87b3169c3328c6106b24d3462b418b94c2062c0d189ac8317062c627867907b25e0477484e50b4e117cbb5840287b312640c58c4f27de033c341880d0f120c7417786d909ca3114354930f2a49062e53084c5035230dc0678fcd2dc220342668789063a0bbca0a40cf917222ec35d86e10dc6313c5fa95df0b4e1a14405880d0fa61e2450f8a61098a06a46de93fb0a220c840c5827b07b2033c8f14a1f8dc2287c627454dab8255a42a68c44945342645814a1f943e30da513c5a718cd287e3718bf5143e06b44d64a1f91325704622403d807a03dc0b68114943302241384a039fc23c424eed18f2f09276e0f2929e93972bec0f58b6c938307e44e08bdb18ae0b844ed49c193ba272c84a89c116ea280c927880294071a043348bbc9383272c4ee8a03212a07e41578a1917ea42644e04a1993962774a4b4a038f462c0a4eec5a71395276e15780eb2cce2d424e5c2af072e07e402889c185c2403a4dccf791f9926aeac48dd289c31b8c270499ba85658ac4c7cf011e6e087c76a4987a06e425c2b89084930740e42b6908693033b84a7b8f308833146c20c4705ae2a13c21d9c497076509f6123821f04fa1c124bfc405025525e624b90d092c71454925493b870e04aa49cc0f527191c9e393813c9257457476d48e193ba06a44b347538cba1d4a46fd15318c610d246ec637285d1f3633c8ca5257d1d4e36f94da854307a43a9880c814b34040529393047e22c4bab40a591ba237c6ad87cd2eae3404a8e80a50542355246fc7cd21fa5d5a121c243230627e246ed51d1a024a3c3e6c7cd1a0122060a592e48f9b22043e690cf11b90a8635782a091bb22046ec87cd910254743e6975711ba1bac85d953127252376bab86af2b820a8655a948f05411f36bab800b0f99236e2d38eec91032204a8e48b7829210cc94b48b193760062440d3930cba5d5c680800b25f631e40a592f32a5e19d4bb982eb15561154b0e89c52275214e0f981f52fed071e62681c68f9b35842608dc88f8350cc29d909304760d744d247118d5e1c448f847a183f20abc80a4753853e1d4c112478d8ce61a6a3bbc963138229d40828bfa8b5b26042d6942a8ebb28a457c810512fd1d2e9ad9658809f280c4dc400d809e01ac0064749a5221cc454846cd8c4e5fbc311400b80164ca4a9780f70d9a37f41ac93468d9b002c994952f01ee01bc1ae8355083f08c4015400b883a0d5420f86010cbe1494047860107a6107c1ae86cd07e20fd40dc90e10cbe48b427e80a50e9200943a585610ab647b49ea922b2dba271429182e1266e4e1c105944b00151d2e05297728e93023c30083d3083e0d7474e86cd1aba43fc1188dfc8d9b180432f91910d7214749a4441f814a197caaa940b083e1d24915835507661d749bc81490d9a21f23a4c0a52816107c1aa8748883f27e4070841e8e9355543a580a528161d241d9475d814a1584bb9474b814a3574bb94749814a502c908887c814b02942b096df06b2304c300865f24e9029605286011a6a0d549bc801306b25bdc397832d1825029603980a501664eac20fc41f13f1088e20e82228e2f06a43c4873d0642509c88e46fd98ee516a37dc42b06a65c4c53446f3846208ec00046ef8d6a020ca678f388dcf196487342c1858251443b985550d931eccbc546b78bee196c3fd46b3899e12e440c93c30f8a068437946478cb61a9c9bf864121f5167623687cc8b071db43df8880893f0f0486883e9082e491c1b092bb27fa4c4a22dc1092d964c3221ec5dd00c10f266548bff021a29da1dccc5528910eae25d8f7910f50e8626992f5295d0cfe22283668667005493742f79d763ac41c48eb485eb0044011836285ab3b7c7704281892e13c2103c039003102e605a848b13b5022e2c183fb0a5901fe0db80c080972e5c25740398072012c80e9685265608ec1e491ba807300e42d3804b07920bec80e85b903f201742fd807f1c5e406491c90d30dc60dbc2d3864f0c9a2c7c2789117204901fe01c83c903f201742fd901d009616e42d3932b04764e1c11c8ca11a3e0bec03f923921a61b8c9d782d505ba517c37c83330c9a198c34088030f7e022c00980f7221a50ac81e89791305022e58f8b710bf607e42dc808b02a602f44988627072604a4bea803b2855022e58f85b901720d6c04590a5091e00dc79840b9828a17ec2dc802b02520e8482a85dd07a6306c1fc90e1048a427cbd789ca80ff00e402e85a7265608ec0259387047232841e48d1f05f61acc3238e3b1c6a127c16e828100fe1ddc3a482071c1e5f5c71b407f8b4e0bec71d86490c9617ec99582391a3e0c5c17a82f7031605fc35d89ff1c86389c8c28b97036e090a01cc04b0792407401c865f0b42) (ReplayFast.packedGroup 6 0x57c5a681c302ce2ccc08c84791f3e232464386970e122d84124c8c5167d091e38b87b482cf28cc5a681a302ce0b0c3b9876d0e761e0447f91432271059e262865b02ce0c843c087350eda23fc88e82bf027e18f412587d515da4b941238b5a82cf079414d816715da131432d80ed16b61a9c123916722864b6a123d7a706b21ea20b3c4c5048e09240b3415f94662d7c58181050b4e11cc58881a302be2d3426284850d0a0df4aa091c1101a17ac12481e50e2e2bb20afcb5f02be200c8d0868127de2d820afcb1114662c0c5af87350eda0b0c15f81e50c6e04943408de7076a20341778789064209ec1cc912d02bd19fe1ac89c088e72d7c5198b030cfe2d8454c88030e6a347c09f8473020a1314a9e467f96be28cc2d393e1099a39a4239cb4d14662d7c59f847307fa1ba42d3867f1606200c082876d0f5a0b0c9e481e516660174b2492c9212a2d42126c5b504990f661ec939889bb195426e4ac58586079438b4ab5994253046f94a8199ce334c5408cc919612a662d391a0952311540a945bd814a16f46ac4a8b8a6e4ea253fd717254d29f63d6812294ef17bc9cb4a758dbe19c46284a6b86ea44aa308c3010cee1b5c3088ca314b332e4b644a4787b21fca520d6c316c128f681e82c71e2d28ae29094bc944f399c4c24a1f99da18f4a434a139de21a6477f49b983da0a7ca209798934735640528caa932310ac25a83c5185d25ee1c48fa092df4e44989496394b23e52489c913087d22f60b59708917319e4abb48b786b2025a441c03905c230fa43dcbad061a517c07e87cc90bb4a0c00c478d8b6a1e323f6cc77240d09363388fd50cba14e41268183222a03ca151c53928ee1594b8e424d849a184429c96910ce23f5488c86e10d36586c32e94110c02546c1628279257e55c497482a312c65f3a1f3c42b25d10f8608686e687bf0f841ef83e721050f8683f83e1211d1dde3bb896f06ea268a3e0ceb10f7704bc7474565808e159210dc21b1c9d1c3e9b982ec8bb7132c2a6c5f70ff5144611b950a89cb40ac8174499ae2e0bb2235cb0716aa2f7c0f48c5a88cb014480c441f8992220a1edc2752ec6023420f43ab8c2a44420bfc65b294d03a633684d3084a11843528659281a5c0c40388192b261c3c0bf80cd0f760f6c14280e908b9031e25690aa818b03140638fec831701240c583ab2e6a5ce4a7a43ab935a0eac9f780491852062c23f97390d0510862d3868087570124614919f18d201240c597392595062e1d5818b18c21a9c06789910b4e01246148c17098e26dc8d393ef18d1062e02480cf031631a46148c172c7e30da0c5c18b019e025c32f88bd075610840f981f50cf2380a210cb75019e062c1d584e50092305c04b8bf128662984a3f897b00ee601a1ecc53b2b5607cc0fa94f3075200aa1d5cc3700925cd46278c29019e305c26389b8819f012461480cf014a30dc2d394791805033e06785db019e30dc24c887b100242bc0c591b70c0e31a4a3084cd0f81033e0248c29233e033a17ec22d05fa0ba21c7c2fb0755033e024818b06ee297463086a70b4e197c45e95d92f0e42e40678c69071e0eae172823106aa0d749ef438f8b4e318432f82ef10421fb426695f306aa50cc1ae95e91aba3c1a1bbc00b16dd062e62b8c370cd207441c78c4f06ee062c61b80491852119443d88030f5a3ee45668c16871f30dc024965518510dde61b80491852119443d88030f5a29849e489ac831730dc0248c2908ca0eac62240498092305c0c58c4f09860e3c09281e50b4e0f641bb8c5687b304ac0c58c4f0092305c2d38481071e0f64342880b0fa660545308b03084206a45fa86010cc2440c5458c6887b3169c024838f024a298460b818b189e130c9f18b7528fe01dcaf08c03082e101470995d8871f169c1c7818b0092305c62784c327c626dc2a68c68871f0f64024838f18ae025c0c586610cfa22f40f9860103ea4dd48a58c210dd614f4b4f43d9871e315c0c583d918d21b8cc0c96450bf200621ecc0490316313c60b91a110161f4c61b846b09a6548c095438f8092305c0c58c4f098619843bc838f186e11ac1ec8f1918d10f662d3854b0dc601740fc970b03ca29f4630438f986e2fd40248c170316313c261846b10f6202c3e989ad035a2264285965b1889074663085a72699062e24c8049182e062c622838f0b4e0f6463486a50a220bbc45b81d104021334282860713b25a3446b93e310b922de2158661117a5b320e8c3d918d24b2c40090af10061fa435285a700920e3c04b818b188a305c62e88b90c0e03c40e884cd116e07cc9f1870b10bb217453048b7831631141ec838f0bf210ac29d804b075231a40e884cd0092025c02388bd116d22e645c87f7257a4dec63048b9808e22f41c984ab1dea22e4630451187b231a40c58c4500920e3c04b8047117a51ec46d8607099a4af428889d911730ea48b081d9116f50cc015451183163114b67838e87b3062c9d68c44871f315c0c58c45071e4eb4634438f8b4e062c6228049182e50e42988533232631720c5c049031631a460b84bd2596235461b418b8092305c25e86a90cc21b849f7910f2a49012633e8359031617ec02480cf303259244e0404998d222f4024818b0cfa289c1c78c45186e136477682ef18350e3e45b8a1306b6436a0c5c18b07b231a20c5c049117a))) (q (ReplayFast.packedGroup 6 0x604c124810116062d7c2d395c107320df209bc12316c204dc13d8b5f1c46043cc09815a84f7048c5b081371c461a940879813164609240808b030cb62d3480e8b1121f6206432187b3119209ec599413796c21a94087812330260924581865b026e5f6400c853b0faa200c54c8b5f175a0d147044137824610745ad87a90c022d84352810f302609240808b030cb652543fe88130ff62d7c3f290af2246567c16189db16b1048e12481011606043c5a6903f0246536c8a5865d16660294a268b5e8247043c091813716be1d4c5b08b0316222d341a38b33130a21cc59f4347821e048c09b8b5f0ea62d845888b4d04f72614afb810f169a09244c281ad1606040413d82ef22724eec3bf87870c6e42bc3e9913126065d4a13dc24902022c0c0878b4d11ae0b9c5a4813f0972134498185830f9d04de5818b11049204040878b4d0cfa1bac4c282e1090a06b44d782ef0b4e19e495981368247043c81f811f0dc62d7c5b0827b1666395496588030f5a048a13dc10f207e047c5af8249169a04440898985090a43f49958207169208c453d8b6484931acc43f82490e121bdc44c8e23167e2c8c581865b04f6011c0fe81d922265594172814b16c20bbc4678b4884f71acc1a3805d04f50d1e359887f04921c2437b88991c462cfc08798130cc22c0c32d8b4d16220d1cb858b5b0d4e21243ea8b5f0f0210049578985222e57b21a3c6610dde22c447f80412eaa3eb41a39109175a50c247fc6b527e605e2458c2310a220ad4bb14899ac8a0d5c1af9755046207cc288976326561bbc15a46f7967e043c5a687090d665f64c0982491606196c37b8de516911bde3548813224e602c8dc46b38e120924581865b021e2d344588b490d521bdc5af8753167e04ac5b0842908d21acc44c900b06b22d4244cd329011e06840bb813f26cd1bde0878b4d0e1222c45a484b916061bdc2d388ff16a2340c57693290342226459f48ff86b20922458d2f311611c260af901d02cf2c444c28a3302ce2c0a37bc10f2eb10e6671187a92fb24e645ad4249960609245af810f166602941cc4123a1fa048c5a44249a03a043c3848b6116662c0c5a68b110dee28cc0d4810d04911bde5818b110e122d84599810f169a26140848479035a1bdc4e38b488e132ccc581810f169a19c436f901d16221c244c2415f82be2612325c64b2765239ea788a46917b063445e43778e1e0dda19fc345067d0dce01c83729193131c22044738c9a11ca3dbc66121a50ff637483fc8f6300e4a44441981c210623d1c545297d1cee29c94108e2f12ec6a9470f959a26ea380c18b18cd184e30995208d8b3284bfe4683afe61132324c0f52391174e352870089e719e4b08447f83762ca2239c64909e511769e28d46887f15042e941ff808e07fa1fec0a915e1048601c9726821f261458181211466043c5888167820a059a090c3fd08e62d843418b3308fe2d7c83d8b3f08be19b4212843f0f5642bc3db86c516921364898845d05de0484ae48d6917591b1621f87ab215e1ec43e5847f16be0ff42398b61167e19b495a859f0dca235c17786c1226213343688b5b232e20e42da8b50887f11fc5af83fd0d062ccc4c2907b167e109422f86c5087d11fe4c2868316661b142d3847f167e109470546c582122c0a341c12b0d062d7c2398b6107fa261424392cb10021edc3628b49130a121c59f84d916e6236c5ac82ef0cf656e2362c3fd0d062d7c2d386c52d9e1704a4c8f0e8d8b2cfc0958b590b7e0d2c52d468387fa171a239d3ad169204ac2398b5f27de1b1459984bb08f61a0c4018f73167d1b16087847316be4fbc32a812b275a2d243708b3f08de1a0c402914b0bd639d459186030bfe2702239c3fd0ce252821fec47307fa1b145af86e50e1e00049648b508e1f1b9432e923887fb2c0c1fe8b3308e6261459184c72fb2287c59f46c5821e46f2239c6c507fa2ccc32e86e51582261458194532f4e11cc85c8b2288e7042426386e687fb1b1433a83fd08e61b145608b5b0d4e19d47ea859f16062d44bd385350e1e2c8c38b842b169212f4a00471795822d6c5a885352f4e19d47ea859f09121b9433096512e26040408893d90fd6209c35c8b2b173a2d64acf8b608e1f1b94b2446c5821e0b82239c10f15da2c0c17086751faa167c2398b51212a402c3628b2303a604049898b490d5212f480f46c58dca19849df44738cea0ff67ea855d2505043e1258b03021e2ccc158c1bb21fa0bec9958039163a545cad882372e7649f4b7e82b08497261480e815e821f09ec1fe8b3f021e092c374847316b6169c3628b2325924d345a844738dd240745af84732e222d42239c10f10fe169c387982108e62d84a658b228e1f169c3d144738b4e1ba443f970b304242ec3248b6113fe26dc25d8b48821f1abc0878b512f4e402cb0c8ae316be2ccc1ccd4c31309043e2f5810e84f740745af424b8d4a1aa45b088e71691059e0af865d1466068c0b386e504962ccc244827b0cea3f542cf839912de5c8c2ac8b5103a62bb497289910d710e665198b4916c20c5c59f975f09b24b0c09f82e7061647bc4f3427b891221fc33893ad0f8e5a1c5a484cd09d60c34961964d0f3604fc16e85810e1d092e13d8781049509ee51987ad27922cfa125ca3303460c741778b3f09924f243da873d2909059e51981a3062e) (q (ReplayFast.packedGroup 6 0x1f143f2882b05ce0bac97282ef04be5d2cb41809f8e76253a02ac007011e02240318881184e2c0c218978e800f052c02a80070dbe1ad40448147013e028621f95aa813f24f404788f70ebe019c035806912a624b42f7862e80ab023c02a814b013b0d441d8834f1759015600386df010602240318145028e0eaca079245254d003e0418089011e22040a28147046a03b41d58233087e2d02003c16b011e1974b2286b904c6597c20b806b00d23fa482586210a0e24f2002c65d00ce01ac03486e5051e42e4941800504c6003c7ee84090dca001a007cac10cba1b9485c954f1582197437290b925321b94941800f036a205c9898b54801f1b949bb852c800b19743728ac121720194034800526025afc1a48f67001e12ac7b688151e76115c48c400faa9e5afa004d3ad2bd500163728005000f12245aa40058baa3d1c03580650cba1b9485c80631f1200147c5852b0a4e4fd4b4381b51c0a3e3c9a78f81089e0b8c99e8f7e800b019403585d51e8e4a0c1308f5504ba3dc411f86e505c63dfc0028f8102b601ac0328219043e3d7c72d93111f1900167a3819900ca01ac7c480051ebe051c003927f0a5e015406e8e5a800f3d1c04d80a1013a027c035806502d2146ca348e451f0e3cf41c381310011001627e815500d6019410c800503623d3a002cf470332001c002806b00ca06e428d87311f0e3e3c1c3800e8bab2b0432e86e52172175494c8ac10cba1b9485c87452cba1b423a2cb99285210c425846d18dca2d522eacac10cba1b9485c814b17f22e64b2e8b5488131b940b592ad24fe337a1ccc6bd12b50a3e45d828f25061884372865d073210242ea86d111ed17561da836088131b949648b5287334a0c372865d0e8a102496485f9073223dc25e892c88132524372865d00ce01ac03280690a96258c38c93bf0eae1024893874711e623a447588350baa23e23a3c06500d21c643ad87dd097a234c3e488748e8b1d1c44e93bf111e10243a24747a59217e444783990e8b12f444b474183d221c2147d2830c421224372865d1086145c14784c711ee4b24368d3bf12910a3e94188bb0c421b94448890111ca12f447d93ad02961b443a387450c0a0d241478741157d210e45d86211086224448088e5097a23ec0a58b5106da23f42fc8c26908722ec310806500d2131c25d8b59111e210c5a681090bf2415c4784b59a59248e49df976512492d5632e9283217218845a9c905098e23da5a8c06500d2456482b49018bf64b24480896311f92d36bb288ea92c7019403492fd25ce1c622b6d01d12ad101e4a7806500d2258c2b68f5b1eba101c2b48f6292c7253c5a6806500d23dbc20389628adb01942b5856d1f0a177c7b34b4d80d601949298f5e967f13142618858966b16045d74b3383d221e2596c65108562ca621690f4964b152c33e89c0964719f42d394970e012c7e008966c80e301c403980b10166498a58bd03502550b56a1d8eb48193032416a821928923be45394b11a39a09d2119c0290bfa15241194b078bfa07f40ed823384661792581d49300552c060658efe95f70c3436b45e58bca59d42f44af980b260248704a518056574408a48ed989e26b447681a514a12bc684a8bda95df3cc4a5d8e968d03199c340880310121db43ef967f05792bb6a82801895cb5f346db800b2b3507ae66289a90dea07ac1894ae38e1e052cb4a436995560da256fc12b082e607a563d81f025522f656384d31179049e5b88cc5034a049a566c7bd2e264b442264abd88e239f210dce630436393254fc46708da356253dc11900b2462401b4a5ba68e42e46314a478156474251cc1e903da2f6a2d2c47d02550d9e1b08367008257ba16dc1ed0b4a0b6a026c04d26d10b0626381ed0be60b024e5c991139630ca4c8c1ed132128ce02c917b04e9118e231812a944711549a34a1f8796105a4ffce931e5e115c78e49db906e54324ddc35b2e4126ce503812a935f321c7ea49958cae2c024c8c1e91771262e1618700930b19e4ab4830d2aca50640cc91050dad25be5ce922c92bf353425f8a9e92175edc69b48e1af2a04aa45ec4cf1579226644c944902b5226644c815a91630afc63048999132242c09896ee913339b4738457f8afe495ca40428b851a0a2a43fd42b02b521ce91d8c9e90933aac1dc95e68a1314244af898b03522652284c509170628e2403c8e113651ff63ba94e28f5311a440346fd8a765bfc72b85dd0df91d3e2f786a7097a0e548638e3d256109de14f81ad044a1d3c89741cf84ee073c9a5475d917a05ac5d047098d36321c87446f78c6e1082364c5c30d9226b4b318665141a14d4377cecb02b51b2633e84fd0d761bdc37586ef0d92197ca2989988def26b437786c90f7e266468f86f7027e27ec8dc89f28def43f41c789732d762752377c6650b4e451a364c6a70caa17c43ea84c309fa02943648a0d06b22752364c5a716591ace264810d0c8f07b416193b10d921dca2c1c4851359088ea358222890b07b40ad4399829626421bec5f3098658221a3c7db03da3922189c75d020e0424511427b9716056a125c0452bae0454a89855912a9059e05583130b5e52b20afc12302bd056e09b8123049504de0b38123826e056c36f865d021e048cc09824902022c0c18695c12aca1e6c1cc82270c0e1ae432385d516b5056e09b810f0246) (ReplayFast.packedGroup 6 0x1ac0328069256e0af448286410b9e0d6404d409d8006019c035809700164d644f4893d12b60e3c04e4249800619f403280690be209540f4815e8433019c0358218848b08d411186fc8437221c44892b72526215c1bb88968433229c94988ae82db000c0b1c5a7000f390434240038ada232c00380031141001e00388bb01db07a40ad40079176001c04fc29f02b5001e04f806500d2093c3ad91230586041442740058dbe2612001c957000e1b7c33880050cba000c8c69569283213cc3de827915f5001e003800310ce15b446680051266019c0358065124210a40b181a310a9001e003893d01da2b044ab413b906a2462076c9570dca027c002806b00d204ec3f787c502da03b410c84bf1205086600289570cba01ac0348925121e132c85c88ea82db019c0358927106a245209dd74b01db18049418956800f027c2b6800500ce01ac0328007126623340d481630852248204ec8331259001e033806b000e4a6c3999127106624b4002c00512b6255c32e80030ce21b7cab49565061a51aca0c81511a0e08b457d87cd0b1236b2002c56d1196027400286a5013e131494d873d01da23dc09888e7129104c632b8d2281db2514002409f8006219204ec0050bfa1a944ab8003128a239c94188ef126e17cc43084cb0cae01ac03283bc800b001c0028953013a23dc4ab809f000601ac03488650996243cb228948813f1b9449e409d80062cfc352809b10ca01ac034929b0e721cf43f28130813717bc47b40078ada232a002c56d1196255c3019283000e10cc2188004800f1aec003809b12ae180c94181512b4d026e4ab86032506026c05283530009026e035806912a6001448783551291001e4ab8603250650cc257839f000b255c001806300d601a4432893d12a65dec2628739121e1f944a485d11aba027a001c9570ada001410d80070032197433a8003027605b404d93ff0489026e001809d05c60514465800700d6019404d8f7f01da3d3c5388e5a81db01ac03280ec8137000c04e82e302760294310809b0e3a232c003865d00d605ac35c82b3043241847f88319209d086603286970d2a471402c884f026a0b2c10c8248813b019c0358287013a3d1a143c16d0cba19d49ff813b0436001c00c8003048b1784ab0416d8136301a09dc0070032000c11d86750cba018c09d8c21004e2da209dc09b000619d40038019008205dc09d82e3175a56e42a0836e8277026c200821b09e2000c032817902ee00bc17180dd222e3dea06ec67506dd026e00380030436026c465806b00ca03747a382e329b23dfc7a780ed86320abc7b840dd80ce01ac0b6809d80b23a8204dc0070032000c11d86750436197403193ff0bc22eb44aa83e30869000e33a821b000e006432e81550136000c032806905d655949d082e5013a0b1416380dd048a5364b5f8f3b1e9604ec7b685011ed61a5c34c94db29aa435ca04840681bb0b94003821b0032018c032806901ba454c0fc85f90a76458492d85e507ea5c5c8c780851ca1037617280070436027416282eb028e19d400c865d00c6344c06e90db00565fc49ff80a50c4217a206ec2e5000e086c04e82c7274219d400c865d00ca01a40208f3b1ea603745388e5081bb5afc0328e4500d257fc7a594d5025e0fd48b08cc4813b0bacab2806b00ca01a48208f65027605ac82380ed008201a4804806b208201947b2809d01ba226c5998c4e81db01a4035904100ca3d9401f809d01ba250c076892284bf04246ac421b8296001c00c865d043619c436f86b90bae1884b9180a48437052c00380190e1e232c32e867511ae097c17582ef06160b1411d89c70fea0a1c10d886910d621e441e886f110a196c0d685f7098657c210dc65d00ce01ac03282190d2a1ae415785d90e410866a15821904350a1e00c8a7115c5097e031806700d6019446b814b06160c247ef8f4305d60e9c92a823b0bc2587cb0a4219850e46fa098c5cf0c5a1ac206ec503208502761e1930a80ab256c2698918800f0154003809d0ea6037410c9437026108663a980dd00ce019403480bd028a3d0411a91908263001c02a809d0ea60374033806500d204c47a0952f02ee08d402289c5175a502c90c4131813a1974a6d800702aa026c001806500d204c417193d51eda3d94b1882c70d2e3d2c79d85011ed504c6a828147000e015404e865d29b604c45b28047008a23fa098c7530782037681f806300d6019403483d31ed23d1cb82822d05c646647bf8f8f21aa04c204ec0dd013a015432e82190cea535210cc007036103760038065013a015403580691ed23d1c17181452c0603740d8d40b02f10376003806500d63d1c0348f6905c63dfc0a2823500aa06c204ec055000e01ac0328069013a3da47a382e3046a05147bf80dd2c0606c6032806b00d23da48f484f71f1e04c61cc8f8a81bb001c056806b00ca208c72d409d80aa001c06e809d2c1610741d28043160d03761d7960b0466107482d4055800e018c0a588811e8e05d402a940b0f2d01560a58175207e1d4c1cd80552422052c0ba92f110fa4d1c13a883705cd01560ba820103262ea2003c0630cba001c02a86df01ba020c04493f90d724d2413184ed2e360ba206ed2e50dbe023c32e806700d601a4af58fdd04c61ae202ac00700aa0372076c4d912190376033806b127a256c49688330f86)))) (q (q (ReplayFast.packedGroup 6 0x32dc0f48d7d08e232ac6a7831f1b521224a838efa863f1b7c18f84cd283109360028db31b861b7c53a824d13090d261a48d4f000a36cc1a88da90986528a1a8c9fb02560d246a780051b66370c36f84890f1a541c6be8db92f3e29aa1a4c0051b66370c36f92c90dfd0016622812b000a353c4fd847d090a116a17fc47d08b50ace9e7948d0b7500166e182b309120012174ccb719050b362d8953707220d1c3ca42b3856600146e142b3a27e311415981ed026d0ace6e18d7d025627ec23887c70a96541c7678e8903f21b7cb24428f988a2f24a4b8db2850f19f445c4255a9724ee433b83010dc6188c36d95af226d093e5488d1e849301a410389c884371b7c3389063278e0b5a10cca131df505b60848452827716c43c84133a46a4d1a062cb112d6502767718f210ae23cda04dd14f058501ae0d68d5880d3586c26f830327c25b5499580390e620ff4b9d406794fa2d0c3e792c080cb1a94a2140639d7a04cc74c4055996a460a00ecb01018a3d42003c3d102ea05e407b96d88007000c33e870100c6000c00e880300aa1084333894f000e019c3c0809b06360bbc17f806b0b4e1a1431b806500d248940f281e9116e21e423b88708137015404f806680d7019c001801d1006108433485a71222525c45540678006007440184210cd22254003946b00c7000c00e880300cd0076031801d000e000ca3580679532019c2104063803a000c031809b050e169c035409b80c6026c4488741114d026e00185a7003a01ae38a812a80c7018c03588a1117607bc4a4406b80c61d64032806900d609542fa894880c71d6400188b703ca018a035c01d0eda000c44386f70579019e334892080c70154032806911422f9c0ad401d9176019c00e8003013a20143ac80070caa01940348063012e252438c888f0be6507473a894f14ca225a031c0030eda1d64003806303ca460402382c30202086409d85f906ae05b4445889508de01aca3f8cad29de28fc17185e480d7000c2d3856106ae001c035806501363e347c88f7d21ee09fc20382cd27ed05b63ac816d11ed0866001876d057a19043ed828e827722740b688f080cf007402a8003013a0c5c33e867e803b015404e880d0f121db4003801d1486001c4a28055043208d40f282c302024b9495393a105de0c740d0932915210076003876d013a000c10c85fd100242bc03180671102452c09281e5008e0af4320863725ca4a9c0a882ef29fa503c36386072e8e169c4a6801d11f1019e02a880d0f12001c52480070eda027410c87bf057a190c03388f70006169c625406780ce01ac478813b124908661ac80cf91ce4e6204ec801215e001c04e80cf043223944a2821b044623f210dc003043202742d38801215e033c406878911f6229c3df876d0006019c035824903ca0af42a186430d5e128a10cc801215e0274067880d0f121efc3b68735000e019c035806500d24a4c12481e5049e086c10c92b7058608d442f81012a16023c9ea932921ba3d92147c5a70aa5093e03580670f7e4a4c39a800700ca23ac45292b711022162124c0071486015210dc945000d033e12480cf03ca0a1c10d81e50eb20154001867d00ca01a4127829f02bd0a1e3ac805500ca01a4448824f053e21c2124c75900aa01944a4824911224f4c438424992921d6402a806500d2086c38c93d310d5086e447888700d6019c3df9293112e1cd40038065256e1c3c42b40cf8f7e1cd4001806700d6019404b821b0eb201540328069019e229c5fe8870819f000c3df87ad00ce01ac94980cf125a04ac9d6847b014a513c48c40cf92b601ac03387bf2526000c04b80070a7624b4422864f019d0276406878900060ed404e8249050e0a3c04b8948851f01ac03387bf25261db43ac873500aa01940f2816d112e221c95b82c32e6e215a143c06b00ce1efc1249293076a0a1c0038003012e04944408924850f0ed4143800700c60f6445a4287849201ac03387bf25260ed439a800700ca4adc14389251102218a143c00700c60f62124c3b50eb2001c001806311fa025c0f2816d07b222420b6c06500d2569204ec79f013a001c00185a702da229c483949728d622420b6c0030b4e1e7c04e85f3101a1e24003805500ca01a40b689b70996216c44092af1122040482b88a682db000c2f988050caa39d447d413b897a128a003c13b0006169c4a9800725f904ee4a980030b4e04ec003c7eb100a001a09dc13b0006169c0358069129223dc04b85ef03ca173c3208e4122b622ea09dc00302da09244a7867b00ce01ac4a4895b0a722a6440187bf019e04ec49640cf80060ddcb91891910ca241470f80ce849301ac03485d112b505b61868949051e253c0b688030fd21efc3ac873500aa01ac03489531176092414385371142173c5ce85ef2de223dc005977a851f05b44018949061a55a4af984230f7e019c035828f099a12a4252892c854b08c49ba428fabe6018c3df8735054a0a3c5769375050d0a3ebbd8054850f019c0358065120a22ec94992b7125a235c4324055800601540b1409b80d601940348f8d208a3dba02ac8cb10061fa402a809a813b01ac03285f325ed026e01c974a80ab200c3f487bf0eda1d6439a865f00ce01ac01c8d1f1176254c12488a10c0202740f2809b10ca002c869814b028a24f43af892d10820154250409b80ce) (q (ReplayFast.packedGroup 6 0xdbcb088e4114b208c459a858d0cc2123c71f43b18be22b4a17bc15f0b7d0b4e0528e8a813b3b9404e427185ee04aa104c9830ad615a48194205a86611720f0cdc31bae37445458d1a83570d5cbaa41038b4e0fa2006c00d020657cc40181630c024ba42da8d7082070bac11382e705de55a4006880302c620940678103014a59ec7cc8d730d824d74314863326fe3592081d6dd1f3237bc9ae8d74801b033c65086010fd212941d881ab044e08c4116800d2ad20b9c17781032b2a54c46b596932cf63e641c985cc820723d40f08103250659ec7cc8a210aaa1f54a3d8b1a820731ec0528d59040a17bc3ea862d020508166788cf9150619ac30481a927d5078647a8c612e5a164a081c7e90faa172c32d8c250c1230b2006c00d012e0ec40a581ab05c608c425280cf0aaa19d406e938705ad00361d8814b02a206ac1188227094a033c650865f03ca07d442992c52bd2198c33a867903c2288447a81630b4e390440488010fbe42bc0068d6f18c25cb4b3d94a4801b125c3f4876d0412302458c8cf119f22a0c9a285370aee081430485d10206042c006857484131fa42f795332bb22a943888a9c83570ec40678ca10c02197c63d82e505d65594177814b02a206ac0fa8853079e4b1433182c905a607842d38e411bce102c0d0829b04e2082467089ad13a2278c35685ef1a9506ae172860104de09cc8f681aa87631804280801303ea0ec49d082eb04e602240a943b18a0207d404b84a50f7e033c250863f076255a453a813f19ee35b485b8d508763089c28081f5012e033c00b83b1094a03c47cc85072dba33dc6b6874f1aa1141eb3d949f0a991286113850103ea025c067949f0fd21282280c5011942141c9628531019e527c3f4856d028e0bac11384a189425b7405285890b27196cb3d87d48b1330246308a77183d15b6067949f0c021554b3d92830a99155667b8d6d144254cc551454d814a2d8c3ea45019942141c962853f0c9a12940678163270e1404ab4830d028e50f2283c4a5019e07840b1809703e64e1c2798501900242bc32a949f0a02140c28086af1786355c2f788d519f1140e3f487d51a12567c0c4450199e635bc69f8d4d097a23520f0c4a50fd2140432786750cf233dc6b68def144235d447a85ef1dea1f541c9945903c221b2280c4a50fd21efc65086010cbe194c280865b0a0e33dc6b686a70a06354421995e90862214c1188b03029633ba283cca10c02197cafe9615293e59ec3ea92830149140e2f790b28a03197c32984231812309463095fd0a6e585460f90b729a629da252c6012be601342528c2b0b6a4ba2252c04d0a7219ec300865f0cb612940fa873b0fe633dc6b69769008254cc1398275154608b426ed1af02f1129633d9634894333dc6b68a771aa111ee34a86971e6111be0f782de887743ec32192cc880f1b643b18cca85ef0b5481e82f707121eec73b419f8aca470a0c1c67b00722c820afc67b02c6200c3b6865f0a72062c3298e41030608fc0cf815f012e0794161810111be101c0a5961d1959101e0b188030eda025c0f282bd0c7a20142d38655176e1534547841f19e9057e0af819f8cf6060c11f819e8307197c29c867b0ca6060c2038ca1084303cc9ba44078cf6060c0cfc3c90a7222dc9c5865f0cf6194c217867d05c21e3c0cf4183880e057e02681830cf60f2433e82e102bd101e026818b0cf60f24720865f0a72194c0b1880d0f12200c3d6876d0b4e025c0f284070586040421092ab2fb6107c8a98c63086a4abc51d4421907e4abc5d3440796fa2dfc5c08e0d16f5057e33e815f033d0f2621087b0809b19ec29c84071942197c07996150c0239040c5846f009a48b4005865f0ca6108c0b188030f5a169cb5280ff05ce0bbc1e4980f104213646a7841f15710f26485843b09ba2a52079c1f319d5013633e848b001601340b185a701e60f2423d84a1094a137454a8aa713ae21da26ec41f1a8112962de8aa889432ac48b48d4488f713c4005804d0b4e11ec6e184a10f263f1a250c4cf094111ee00585a708f6134c250c5bd117911ee334865f0ca6058c40090af22620bbc17380ff2d490f26278867d0916029465e8cb315023f1c46a83c881e7197c329956901fe03ca237c67b0cbe101c93b44538b4e1372210c03905f62962204c1631006169c32a87d5136e1aa46e1440783ea0d7404b43e989ba18c431e8764809b197caa5400380060132074c00301d10f6600187128787000c3c543bd800646721d5c00323150a9e00182a6874b338450d419f8cf614e432f8bca82bf0eac65085c102be025c1ae857d033e19eca6e86530b0204ac2c38213005603fc993915d012e0e9433d87b1055e084c6f985ff0fee184c1e083c72e2e1ae481a893f01c90eaea6e867b18c64e2c3c743a5861a0e920afc12b17d619ec3d8815f0e010e968f395652216050c3fb8f4905cd057e1cb89c10cbe0abc4ac815f03d20e948078def18c6075c33d8fe6874b159c2d585bf20a50e6633d85992e7e164a1c7c35b1f590e1e6bf821686ef1774078905507de0fa4b564351a7ba3ab21a4c4e90e910b060f685f305821904321855523b2232218fc9690d6a4a7a16fc5f5203d065e0cb8199257d093678e86991e4100160028db31b860934b1e82df0606086a126c9fb0256370c5a48349188a320c1268bc9055e) (ReplayFast.packedGroup 6 0x4aca9b8417090260545d28b8f0d7a135c198905901960a9a12dc2ef11663bb2098c5f30d4a48dc3fe8130849f0bec00c92e12a2e16cc9958d1f2ff2096c0a382b10a1d08e6b8b82e505ce08e40a280c0842306cc91041c993f604ac0e48dc1090e2ae462281050422058c405872b0a0204f20e4cab9094a093c3728211039211f4b28842f22ba15242aa81350a9a499c5d0802f24aa52acb574555a39e4c8a2a6c47d0392093c2dd96ea88fb0014252824f0dca0724324854d04220da42cf915d08fa068c62286bb0a921ffc2aa90b11d9e2e840f69249242e27fc6bc4555894a07242a482110392093c1b4859f2bae311408286e5008a2d141b2850303a62b9a2a6c4711af9152612786e504220d6400286bb1e4d11f60e4821108fa15242388c7c8a93084412784a5188a0da48ae8b0b1e16321c22e83330422092ca3783591d9e07b4640447d988a0414252821118fa457455e41c98232311408284a5049e1b940e4847d1a9d07260e48e7c894b08442528ab90a03068c64144a588ba084412784890232311425285010d221a642a48e6b1742486cb1183008a9348bc02d80a31f4e25ec7d145019f3e48bc73944df88ba0b9411882e7230a18046508675287a0b6460a929f2be603fc7f3424f825608446418da9157231141278dc309be0bbc173813f13f60414241872889bf08446418ab903520c743bf90af0d8635f2127c24f0d7600146e0424f84aa370c1088ab91b52058c40587d3098a320c0d492ef1af9084626f8da90a021ba4622824f203a370400d8dc325920842280c5010b86093c80e8dc1024a4cac283c1d918c652d2280c5010072093c80e8dc10036370c3528163100a59845e38ab70bb6342a280cc45049e40746e0801b1b864d6401c850084232f241088db28a032f1c1088db0849f14043748503049e141a281c45d2171093e28086e9265600e468f901d1b82058c40090af10061db400d8dc30d4a598409281e51b5e0984161818d0f6e093c3fc91a9009a5ad4281453d8036370c33285a7269a36ea283d01d03163702280cda909bf00e428084df1b75140627e901d1b82006c88b44dfa03a37042d3801b1b861b247348ab8894b04140848a9688b707b422d44a19e262f2224ac5ed2b3d122e2a4802504765b4c8499364825315240128015025111fe401880d0eda1e241618157225d0a9622e86792aca0a9432944658a7614f429f835f15691176330845d0cba2e3222ec65f0cba170432e86610922197c32e87431c7d107e6ac8961189d101e50e81091ae50ff63808a3902b50fe66f186091bd508be1178c7722f1041e08390bc87d328b4800406789a2019a1f0c5b525450f3e20e8244838f5b740e34369935e1a8a1b3c08301124a9c45f9716865f01644118178860f43dc1fc854125d50c1626483e086070b941fe8a3686033a0469e8e76856f31b460a9610833f17e429d867d2f1216fc0cf41038faa1aac353810318c10ace72091688173169c4ef80b88527551c14942a98cfa1c04b3194c311190a1e5d884bb179109a6248931484ab006c14342418446033a028d68f00d209a4154805104820c04371938908fe1b5a028c3010dc632d4880805105520954b2b86790cc21b5c4e98dac84ab0c0437182550ec50aa69f0830100a219e426f95b914b211fc4f489b106d10146a4680508483430c2498af4836f1aa45c3405185520acc02881b70b42006c3718e392e1607e423241b785660aa42dc405185660aa42dc84df0c32185c9f0819324aa0cbc154805103f24e0455584550bfa2c44023802a80a3186430b82b327c2064c92a82a90b420cbc00d937119420144aa68f5901b206dcb608beb28564dcc12042b385520aca104cdef18d6105c2df8209130d0aa626f89b127c21b3c1e4420b83ca262a00dc01b1362082a146c9ab08ee556a105c01b0cbe0922093cda514fa356200dc0690036049c9d3828d00364f8410581b309be06dc39881271baa4f541b4805c84170a34093801b09be4f8418196d50cf20f3c371938f0676082ca4881992a5e017422a9347056e101a146c2070035049e00d82070cc24f841818679079e1b8cb2488410ec601740cc924b02e904862d380b88037006c26f40b99596062c20f8d608037006c0928aab13e901561f7920c8037049c090867d0b4201549c286e30c06592400d832f1c7248b405c401b80aa180c0938cfd003643941f780e122be4874183401b824e04849c2801b0cfa4f8491797a90a2e124a093c1210dc6082c09396d50c45099ea6b8366824f099c02a8617024e0494b4793810551049e30b80550bfa099c09386e31d3a0aa4a124267824e1b8c02a820b02424e1400d83cf0cfa02a405e8623247e34a4133964909164f2a133c12504663b5a093c6e3024e082e14696f8824f0fbc02a81210c46099c02a8cd12ae6117202ad3850cfa169c9f0830507d2082c02a9725139a07e48018127204511769f083030dc6015419d420b860a4e1433e8a5f0416005c00d8353221a1252105d15d00364e14b6a8121070a19f418284930415102e8ae8a0687d30c141e780af10810c168a88121879e04842058339060a099e181961b07fa03049da826725150aae15482ab07d1102e1e793e10dc61844ad7824f13d10fa62758306879f0c04aea9657275a19f4371867930361b5c2d380392656))) (q (ReplayFast.packedGroup 6 0xad2008c009002202cc274808a8023122414581c70022008c1b1856d0569071e145867101820aac8d9408b918e520433884030dca0edc04580c1201a56d4694408ba90219c420186e5017a0ca404540098ce21b9461e861104da002411992cf290212241a483ef0a5a57bc9c481c706c10d2661e86110ce209b40048233259e100c30c92b91a52335420d4233a75a13ac1a44009987a0024b4387c7015229d433886e504661b4c57d42338ce21e6c2bc85810aee3d5a004c6112bde4574308826d275a001433882330a2e100ca4082e30012372c34c86208467457424480ad0152184413693ad0ce20394289840305c6480411986990c5108ce08c9481000a19c488c83e504664f9c39d85790b9215dc1564233a8fa08ccb37827a8013177c0044629a2321886162887e8b9325c44b689670b92259230cc0c125224f6a308c6110c2f1224372964525f60d82308cc3d2d0e13ac274861101564ef437296450b761f1a308d2550182035c956460d880a544a305cb1f04961df429745f591ae00122f2d3ad0009117622e89d28493117412445e188ba296a2edc45d1a0d15be22e856e8497117412545d988ba266a151c45d054509e622e82788baf117459545d588ba5c3a2e8c45d1d09173e22e8e1c8b9b117473245cb88ba1e9a2dec45d21b116ce22e90a28b371174b85459388ba5da22c6c45d27fd162e22e96128af711742bd458988ba5e322bbc45d178915d622e93be8adb117499d456b88ba58522b4c45d2445157e22e92388aab1174a6d429588ba0a52195c45d0655154e22e96228a9b11742c5454988ba465229ec45d0f1d149622e8fe68a3f11742c6451988ba4cda287c45d2459141622e91ea86f711741bd450188ba49da278c45d12a9137622e952c89af117444941fb88ba07ea252c45d0df1128622e90d2890f11748a6448188ba4daa1a6c45d069911f622e933888ef1174925440b88ba49d2202c45d22110fae22e90f887cf117428c43d588ba14921dbc45d0d710e2e22e865286ef195c607433189721f9c6bb850a862b1f3caab8ad685ff49046ec42e983f20abc570835108d62dc45f995e5097211b44c442d3862a03c2166c5fd19424a9c11a8a7f21e65eaa158c3571ab90a9e39283eb2b650a3e14f8b9e84ef117459b425baefe1b0a128c6e90a05072e7878f0b07163c12065c6750d39012e00281cb0bf2012c8da9161081e09441f380cb04b614ecbdf812b06ee17748bd8a06809717e412883e70196096c29d856525da012a12dc53b0bf2159412d8e171349096e22e840f0bf246d487c86c722c1032e22e85f904a20f9c29d86530cf209442fc83e70a764454bdf812b0196102a128c53b0bf2159420794f1074646dc84981d92bd24b741fd86cb1261072e002845d0bf253c429d8565039634d4af490a28197105c065851f287e11320e5c53b25ae464c22e853b0bf215941f3933906c5032e22e851907a900160028c83203a032a002c005188904de2fe8235254e0d9c5428272800b00144fd81cb035a04dc0ad81ef0bea44bc1b587828397001409b89fb03de36a40e58d4f05fe04aa0e5c0cb091204dc0f7854b047e0c5c33a8fd50b3e07e417482af28821e0419081a1255a016c76141c9886e0424169413b86ce582a09bcd7d000a09440e581370d7604ec27884d30256117422f81c9019652640ad85b1059a3cd47868695277d094609d8da8839704ec6d48005090a072a117c4830255072e4fd813b026e1aec27888b3039606b46be846d200247e479741cba04211b46be413b97920724095949908ba27ec00280cb0cea1b940e4970b02b616c46dd8d7d0a6a04ec238845b277e3e0c6a78d0d09122e6c1db8f2481bb0bbc06e400583962f240658db32dba36cc09581c903962f240058d0d000a17bc20e8dba800b07240e580cb1792002c6d48d0d080a130c002865b0f5235f20e5c22f1b52072c2cf815b03d209dc4fd41cb9b6624bc11781cb1b8608fc18b81c905d2056c00c85f90a762eec20785650686470c51f916105de181c46e8b6a845f072c6e186a5047e032c18b81c90dca36cc17482af02b607a494192c9293217ac76181230abe0da446841cb8d7604de00280ca824707a414f865b03964272065c0cb1b7608bc09b8dc10392048c0058163100242bc40187e91a1a17bcacf815f1b7108be6e082551b8504de6e080cb02c6200c3ed85a71b7620e46d94123988a032c0e480191792072409b81e9024504de22e8dc1019636ecace8163100242bc40187e90eda0af432081371b72567c4b78dc2826f37042d3815f051d032e09b8db3039210745e480cb138214ec2fc82e91b82058c4018759045e025c0f291530bca1284128422f845e032c641422f9b82072406589c129e20ba40b1880d0f120c6c17782e5047606f209bc22f019604dc0f68c44845f311412d80cb0a9627046e081631006166c08080cb03925fd42fe8db90a820d9cb4d822f09b9096e6e0816310061f6c2d385330aa5032e01c8dc10a7a00e46d980cb049e0722065c1c9083a11746e08c450392002c04b81e50c02006c6e186651b76434c6d480cb2dca353c23b934502121b22065c45d0c02370400d8dc30b4e434c6d480cb11661412065c45d0c0207246e0800b0036370c2d390d31b52468440587d31b763434494823f062e181c305860d04b6) (q (ReplayFast.packedGroup 6 0x37aa0d7cde902c6200485788031b92315c32d8d91085611f419b8acb06b653a4534825b061a59920a6c12b0022315c353838d1a4206bc6f485a7029906be6e4865b203a323c2868a0c802304ac6c881af1bbe0dd410481f309120042104c6032506143c8aa85b70b4203c41fc9090835f364433d81af0c064a0c128850f1bd237ac2d38e410412001426c8eed05de2682104c603250637a41288c8f2296328421584dd141a08246a486fb15960bbcaf1420986a61454a198a78835f19ec650838d1a4206bc00293ad2e4608246f591dd08be12245658d3b1bd106be6908c571b2212f40d78de902c6235412a8dea835f10a432d8007035e37aa104c42b2e465c4c67481cc829b05346c841f39bbe0e346f48163100620043f490af03e6567c6f541f3803622e20a6c6a71b92130c954400d81ba0534300812b001a08246b38537250635c412a8f9903e50826300804d250635c2006c0dd029a082463d812b0c021a9c65080a51ab2091c00695f30a7203cc1f085b50aca35cc97495e91a82002c88b84df08d219b455082ef296500366ac8c7b0256359c53a8d7301e23e6433589e5090606b499282a3000a002c0a5800c854704645298fa8848f02946b885a704aa42a4aec86eb259259ea104c12b029a40746b8804d0036359c7cc853703e752a46a0414d8c0232840b881f304364cac17d901d1a3e1edc113813f06ae357476e814d10820d64104421b82e2180410d928305c2463c2df91550395086e650821b0ab60a9210dc171032e32849ba821b0ab62eb210dc6010dd6452a104c005222e0824698963723c1082688b800502c6200c40088050f7e42bcae38209299a0e546934209800a445cae3950126f907ce0f9817126564dcc30087b7203a0bec1ab838306be29a41ac8a0f05a608220e5c12b0396281c26b849283e718046508171032e4dd40ad938703e609d410d805905c22e2a10dcbad00b21564a1541f38c0206ac1168357194205c40cb937524e647b4114838503e629d41ac812b075a59143728705257a445c786869528ad07ce300835702e247b41c28ee7035608b41148197270e0d640ad8601012e16fc10485ad2de258da0d5d50b2411065e300819681bb378c6b5860102e203740cbc1f30462571499595ce81bb0d640b88601032e29d46fb92831bda366409583750cea162c695866f1ba6105cad184c309a611a483380dd1cf1065e6508df50e02025c0f281f5032e06ac5698105142d06ae30081ab2295065e77b816282e3328421095f282cf079412341538c264a9cb4d80872e2d043e22494d081fb04ac2d881ed0be6155c3f0879907fe0e4422f87e3076a1dd43ee86570a960d84161810125fe032673a8004816315f42c2838a80231b949f440098912117c00386e5001236840ad8407084a244c0f4964517d90026003845f025634cc26380090be6004422d810e8023056c4fb85b108e900266f5800780220164004800700224dbc05580b08023004400380c92aa2122488a83410a2e065c0b840b18192001c24482f50682145c27484eb0692002433880c101620abc07280410a0102c6064800709120bd4307401181920d042448007222a473caa8836124b2145c1a48009275a1b9405880ab01fa054c8ae91530021054e9e8915d13d503f605593d106c255441b1925f0076039415780118ce258f42de801122320c8c0ad40b18192122400382f5068213a427580c101920d040038489222a4eb427581530ce208cc27480b10931001e00380ab0dca0324244834924a20d04274867109d60024030828b2fda4ef4b20821b02ce181c34c82ab025a03f48c085d902b5001e06483410a2e0a8c003928285470a8c15680c90d321224004915d03f2046476281eb1ce50ab615180c9091204641a08349025600240fc915d24b20c044d482ad03d616c476942a38bfe100c88c835d01920d0492c848902320d240958009275a19c4372915d054616f418082ad064617440fb4323881e50ac6d68323055d100e064834124b2122408c8517275a19c42da85610ab20aac8ae85bd00210dee2788afc8693032428983418dca5062189c559071503263e380c922aa0d042bf40c98f8e586c33880c92c9a04b42bb80130ab20dea064c31306921e6c95f90b50f8e03242c0827907cb4dcc3de82ec86270d2495f8671062606e411995648627056c1a4879b216a1f1c8ae8313227e00249d686710dca14bc93490d107ca26b45138ec3198a07a43c6855913260ee414b855d26e617a46d643e59de604d4b558278869342d416282c701930c4c89f80090ce204ac8ae82af021e032415783b9123656ec4f9927106a10ca65ba810d1761065e9d6819702f2054a189c7c70012477a0edc135144d002630b81db2902002485a87c706262aac92b879b058a16ec8d88545238d0c4e30b87c70ac200220edc0090c2e1f1c2b0831303b613ac30b87c700124e042dd861b082a3a22189c3130c2e1b9429543138c2e076c1f780090dca313428d80e1118e5a1c9c0878d0d990ab6189895c83b7002430b87c7227e19c437280470ac24e0455581fd07d6076c95685cd2c5211dc01785ba855719c4b0d8576801300240e3c6030a1d0026004848901171b94011d64506c1004634c8e731d8a24ac156895d0eee4132004c0090022038c06f92ac802300241458011227e) (ReplayFast.packedGroup 6 0x20343c488030eda19f4357967b25c6262ca61810111aa001495789bc83ab07540c1c0110016062c0c1800506b217fc2d391a110061eb40ad84a104de0a1c15282a118f50a962d391a110121d44156911b053b0a7c1124287800a002c1ac828711aa2ef2137c12b02b607a45758bb083ab062c2d391a1100a056c32a83bf03aa00141378e75173d09be00283bf0b4e468440286551cea0a841278c7283ab004409b809683070044024867d02430bdc00885a70cfa39049ac8268809300441ac8011012e01249cd835719d23572024c011012e011c0ad867d2452470c0fb867b2656075c2df82af22ba0b84376401180ba09bc565801100ba2832008c25500220754090812b02b601240b1880b0e5620243ef88030eda39042d3805d020a0b0c09e81e91322068c5ec979d170a060c5eb41d582c6200c3b6805d142211acaac8c5a824309bc720805d0241004614e805d1bc609bc0ea805d0022037402e8acb09921b520eac1d504de017456582550b4e468440587d31c825a8c8a48a0c84df169c02e826f053a468440187bf054a0aa468f90fd027e00146e48bd101b90aa6127826e854b0a8c127429d84aa01746f5426f8cfa2704137829d000a017406e8437055a12ec154429d82c620343c4805d191e235c0a582ef250a54ba137c25500ba37ac1c685a700ba34844db84c701b9075602e8dc883a30d640924189886e017406e4141886e037209bc14b011903262df8140811b5874921405d80ba17cc0c5948f02b501ee2fe826f0fda09ca02ec08d00f6017409285a702c6079440187db109631cc01c8d2a80bb01ec02e808d064631cc67f8b1d21fa347c68b81d5000901ee33e8317117202346998665011a152c03d838d1a5614d4377818a80f7169c046805d064617f411a92a725ca0bbc46d880f0c0e5a7477e85e70ca201ec67f829d1a2d01ee266859b240633fc4ea845f0a461364af18005054a2a3a02ec5a7019204dc03d80c900ba0c8c2fe8163100242bc40187bf0fb6169c04692a7046a4b94177813f28f63e7430385e707264a4c0028881024a07942a887790b222a3a02ec07b04aa0c8c2fe805d0192058c406878910061efc2d3808d07760744972813f03124fc454988810412228c002418986462924862407b8192058c40187db011a152c1c685a704aa01742a7807b011a152c1c68163101a1e24401876d0c72190429a8d2f18e24fc4546949508b24abc08088b080f7058c40187db0b4e01ec31986390311017606485a7026e0234191805d057e098499542bf811a09542d3816310061f6c06480390a960e343df81e5218a212c6978d1f027e128468a8bd1000a43f4546969918c1074612a8c9a8313058c4018ba303a104de26386348193023467a808d2fbe09540b1880d0f12200485788030fd21f6c40285a70646195415f81371ad635cc425849503ca359c33d8ceb0192328487e814b11ae47742b58c7b05de4a14b0f413786463284bef825502c6200485788030f7e1f6c2d385fd00724b9409d8137110204fc10481e5031200141c987550aa10afe046812503ca169c86281631006023432a85f318960b4a046c5a702c6200c0c5834706da02342a597a71d510236191836d0316058c40187db0b4e1abc2a181e507ba0afc1b18ca10c0609d4046921f04623eb411680872dbe0edc35783530a9e51c41ed853115661b1405e8acf097e13140028c751b990d8e15f83dd0316169c357854303ca54641918ca106da058c406878910061f6c14d834906b6153ca38853106c61b145ab4363a6560bac17293a105de5b4418d851919250d2630183b71bfa08c40a6c35302990afe1ee818b0b4e1abc2a181e506da04ac0b1880d0f12200c3d6876d0fb60c8c301854f0c820afc080839f06c64bcc994800515d60d221b1c16310060db40c583dd2a320d8a1cfc0a5064604ac301854b2dbe099c13a921f07be0e7c2188087045a539c63a43df800a2bac4af43dd8b4e24d40b1436d8316058c40185a706da0794927436d8072062c2d3854b0cfa1704170836c8743180c52283d286db121480c436396621644518434983420a6c205832118f50d069c09544866f0a6c588432396462c940b188030fb6169c84a884b00722f92180c4af00090bd637094028403080400242d3aeba1f52156c255092e12ec20441e19f9e0782155d07d07ba0f7a152c14b10fa1c2c1b642a38dd22bfc1db425b8c0a143a123d421000908260a38235014256ac2f38a190a824a720f9c65b102507165888275008e11545b241af861a55a433c86df14ea1e6c95f8985095211720c2c60322963284202814d86b65d5206ec0dd001a35846c8812b18ae196c0088dc908d205346ef853706ea06bc00284cf0c8a10a4a3381850f7237a43e8901d04124a020d7cd91025605346ef83750cde14dc8aa80111b921a9c2158337159606bc6f485b70b4252a49e6860707f217148f39569095642020d7cddf203a29d410480f107f25a8c7fc908f038a48420a6c14d0c06452c6c8812b002237242348c570cb61a9c0d7901d0dbe323c6f596a3041207cc002842b066e28345658105098a36f43e787d70eda2b120f9cdc9085212e44c481f329fd08266478dc9035a28320f9cdc9097219b41c985c507424c941ff89f9123d06be6e48d911bd2058c0d78005179a12e409f88d52ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x102c0cf85fb0942058c309841b249245741ac82e10b82072a0cfc41b033e0d64008419f848a12fc002820b0e0208143f18775057e51cc0cf810a840b152c10587431071067e205841b0856058c26e939b084219eca7c85530256180c281835b040a543c01585150a3a0f9c0f28ab315f242b42b7903482c710fc20d83590816058c9d6842282c704ac1d080110b461164105816306960aec078845306ea0a820b1c005097e067c1d8882902c51166211841b27362952229c5b70b42424221fc26f09960912211c005097e0912210c43108f9106e0af84c90489102e12284c503c110268d28010880f0fac76b440389de10d21fcc58717150f863d4812a8293052400243df8e160012008c0111bd10c56008831485ff004417f43a580220e921eec01114350ec60088aba874300446f7439f80225b021cbc0111bfd0db600897c286c70044635433180221daa194c0112fa50c8e00894ea85ef0044b0642f580220e5a179c01111810b4e0088974857f00447cb42bb802258da15cc01112a10ace00895b6855b0044a9442a980225f32152c01112b10a860088d9e853b00446c54299802230e2146c01119310a1e0088cf684df004469842698022346212ac011146909160088ad684370044526420b802237d20f3c011169d07860088dd883b300446fd41d58022368a0e8c0111bb9067e0088ada831700445df41898022298a0c1c0111609058e0088aae82bf00446b8413b80225becbe64137802236da000c01100024b246f44127861a0bd4b0d86e1275a19e4173882d287a42ac28f8dac824b37e4060412180222b92085c01117d5040e2588004819321f4002405d87f2377a026c42b0009012669084c31b91006e044817880230044026801b009219f4a3589c1033e5592026c05d009200440648ca1009a17f411a813b2a161154bd08047087d013602680c980ba012400885f9083a067c72b916105320b9202ec0490022032402e946b02150176008805d28d6032202ec10300ba37ac00880c9254e0bbc11a8163101a1e2402e85fd28f6181cb4e8b1505360c6c64740c580b247ec062410b8bfa0912064c18b019201360268010819303240ad81e902c620243a885a70206004429d8049024204941ac9475000a32fc085829d14dd042e0ad81e910061db415e82b90576190c161880d0f121efc0248011021a042c6b38c7b1ae6350c897847f05e20bcc0d384a303ce45b4340412580920044bc4947f020619f406482af0b4e16fc0cf82e12091048600885f90a760124bc491710cfa220a081c03900210326008804902b60324bc48be114960d640f2967d06523bda064c12503ca01240ad8be1149659f4401876d058604144cc40b997c20a7c64a4049802201240af804d8cfa00e44e040498022150433d838b02be19f4aaf80b90c2601340648049017209442d3815f0cfa170413440c982be017447040b98022150433d809787165aa4ad580c91891012600885fd0a8219ec1c5842302c6057c024809704aa029405c80c9ab5608d428240b9900242bc40187bf00ba00146da849d07264a2430394611bd5025e2a0867b07165c8c59440498022557c2a0867b0716057c33e8613009201362a9838f0b821e8a024c5410cf60e2c211816310161f4c40187bf00ba09544ef8049080a01340028db5024e43c4198404d880a184c1d183a119a2099a024c05d017100460268011086e048402e80dd0031004602680490022025c9958d1f02a207449cd804703b20d5c0154097812e013402480112656141c45b409783120136008815f0092328402680110192049404b864d2bea0d7496240c98cfa294c0b188030eda082a04bc67d019101360088255024201240b188030fd21efc052801921fa347c005804d000a04fc081809703c1040e0b18801215e200c3f488d525c63654acf8d98812f46e46d38d9c809319f412a812100221bacb22867d024201243808097051a556c8b480190762292a04bc04902060efa024c5a7012e04844db8137014a012400c8a86826f0484052810386b2004204bc12102c6200c3b682550022056c32a95531482025c09b87d506b2029204bd55302c6200c32a809703ca040c04b81e517aa314c688821b1a65048633e85a70022057c09085bf0bfe39041ac84a104d104de31e86a717d2562c426412184aa04dc0908d330256058c40187ad00ba368470680dc826f048412a81830022025c0f2867d1a6604dc0ea8a410e02086e0b188030eb2301440687890eda0b0c0808c9b255e2b6209bc255002204840c18d3302c6200c04b8be916f25aec09b8a4e83ab004404b804723864caa0c1c011012e079409082550cfa34cc3808005301a36fc25e84528243169c352866503060754090821b077e363a10dc0110436169c33e8e4102be0d64aba4121830609bc09280110cfa0744090426f8022158410d85a70cfa390413481d50436169c9148c87231e3c3a10dc1830b4e4684401876d0022062c10d82c303ca4d64092421b8306004452981d10ac612820eac0110306169c8d08801215e200c3f486a500ba013400681d527e22b4cacf8ad083ab004402e800d0316060c35782b323362ab20c1c01100ba060c04b81e503aa0a8c095821b001a013413785a72342200485788030fd22634695959f1a4d01360b8804c84df062c15185a72342) (q (ReplayFast.packedGroup 6 0xd140418ca1024a0c84175823101f202245818fad240903e60bb83e301f210d2092c2eb266a2712041c08302ee0494064820115f90496033808302ea0b9c0dc81ca8107019c65080890106084421082fd0836049217ecca10112084404181ca8423032408183e71605072e033842103020a72033c0670296072c301808f0aaa1bac19a8cfd0421072e033814b1a3e019c0a586eb076e0b9c190801103960cc4033814b03b20bbc14e826302ea064417e8317281613e217ec20b072653ec1d0867b0b1a502c1d6429d82960baa0e5c06702964b92033c06725ca0c84008820b0a6a072c198826900ce195c13783952a3e0baa0e5c0670aaa0bf4375406783c20c8400880670396076435284b90cae550a0e5c067097204fc0ec8833053a0e4c10585fd00720822033c06f00ce09bc19080110aaa1bac99586f30395019e0ec826f02be12e44548066853b0e54419932105390bf62aa952f065a0b9a108c08f0422052ca9782fd1112090c060839b062d0c8619087010cb6107410586a7001604841378395097a20643e2833726420a8219bc33703b10cf627f826e86430cdc19e8ca102960c84b2286eb0836108428e81750106030411682ea867b0cf40a58d1e867b4cac68f800b083a082c090833d04dd0d3e20b83630ace16fc1c89096867b089c09f819e866f0cf420e820b069e002c300850f04d21c04090850f066d0d3e005826e867b052cab4432182960c5c064810300e60d3c1904337872a1a9c1b8849486434cd4581414382960bac17382910032050c2f284210c4a192a18bc14b00090b6e07b939c85ab180c28781d90016023c30186bb02b60a9428186eb0e02120c16a87810eda0b0c0809775265206e429191f907ba0b8476b8e8d162214448f691fe85ab056c00584830e02023c301828d05aa040416187710f960b6c18b829b20b65b7a18bc00b00220c6c17792a704161d0c42542db84622c443d282e485ab023c00586032eea4ca40d08321066e3b5a167d127215e15040f082a1092a0e4c2f196810c0e52bc0ec425582c61aa432b83952192125210dc6e92c8a06220f8cd5d2a4d06260f882510b420e84008800305ee06220f8c0110646056c1d0800305b61c020e0c2c102bd062629981c08307060c25085eb0bca000c01c8d1f0566052c0b182550436252c0c44183830600e41054183894217ac00185c30d4e0dcc68f8cb9027e07c416781830e0207a4085418382aa058c0c1839f02c90b3e380815504a7058c74541f19a3e053c0a884a10bd6000c9ac801103e258842d041f18a6a070608582530e010676354876e82f7131c2d2844282af3eec8aa8fb5071239cc02d8fb68007055c0018a5282af0a8c12740cd86ea406a001c0030202128c6af833d25c20a8c8b1400383821ba4001852d02024d5c1ee849900b603342228497207a1704af985be819b000c1678101102a1ba4296805b26ae0f7424c8201088a125c4bc838b05aa007e79a8e6f1d4d000e374810126ae0f7424c831709fa144c0f891cf102a009400f8027059e495c8ae84a7019a000c0ce84a91e4103362e097410b7d000e1ee82cb059e04040ce84a91e5a3a9c51e8ee3019a0f5c0ab817b00061cfa254c3910e8614e41d044a7a2ba067416a849d9d6a3ac41c48eba85ab15642e041f1a2ba040492c86e926ae0f7424c851305aa127481e93570dd207c48a544a3a6ae0afa24ec3890f811266297852b00b64e7c09a41c1a6ae06ec15f411f8b3e11c424b86731faa572c23884970b3e4f3c08f84990ce63f54650849d03820dfc3d1802b03fa0444bba92ba838311c424c81c10b3e125c3398fd50b66006408f449d86a6105a0e0c4711942167c7d6837f0f45047e24b81c1088a047c1f6859f08e219cc7ea9165093e49ec24e84328383047c1f6859f092e11c43398fd50f8e459427c411f8b3e125c23886731faa128c0e083cb023e070a0e0c0e118ca0702251c4a3094e167c24b84710ce63f543a544a7aaba125a251c4970b3e128c24ed3cf0939128e02d820112f23ae474d849b1d6512762cf849708e219cc7ea84172f6a287c8b28499093a4e7401280f70d06016c3a5914b0d2e3aba24ec59f092e11c43398fd522ca5b4424c8ca102a207ea24cc59f092e11c43398fd506b6105a24bc7431b3611c224ac1e121360a82249c65716b9120e00881ed0e0111c61c8815b08e2118420b83591bbd11fe026844c80c7018c79944718b3e11c423bd35706d111d628d80e12e0e0802238c3a1072311a40ad42ad832649ea0eac3ed24f5074615681d1099e0752134c4b9097a09a2095c39102550e261c4812a88d316ac09544618b6204aa22dc47102550dd61ba812a88b311a40954453892e13ea21ac497086910fe24b84f6875f125c1d7400589660012219c4b5000910c625b800487370e6c00243a3874600121d3c3a70009053e0a78004885712b40024423894e00121d4c3a90009108627180048837139c002440b89de0012200c4ed000905460a880048297052c00243e7886200121e7c4330009049ea358126849f00e4127419d833a15da1b3c5f9079d065e32d94e880d301a44f440f381e6065a13ec06d06cd00c6018827c869711841a543b1800e1002087c345021d0dbe1b795b881d31304074434b89823412102cca10e6d072e2498d48833f12f4be44163887e) (ReplayFast.packedGroup 6 0x1ec01f92e5046a542c2fe805301fe03ec2d984732f41014e97282352a164e842fe807121b60284bd080c70b6500fe03d92e5046a542c2fe8071001e00fc009802702a2014c04980ad01a1014e03d85fd00e200fc97280ff254e08d400780872e2e0e742f386070b660bbc1d0805307b900fe11a800f007e122c2a397bc807f08d495382c90bfa025c86d803f035501ee00282a90566004432b800f02c61fec380848506d50016002870080a7091414681d903461c32002c07b02be00140078305048900160af8241001e04dc1228397051a076400282e7027e03cc650820b001e058c1aa835d0056014c46180e701fe0544af98717074203c415d87ab0f6a19ac7cd8fbf0f3a42bc39e818705e2136cb1c81a70755001612081d9051a003c1cb8245026e057c300816305de050418d829b05420bbc212866d08c6110448e87ab03ca42bc90f827522620b8c98484cd09b200120a0c7810eda1eb4a09407b828218040388235044653cc158807a840b052c08141ef831a4e720e5c193087d06f62f78c96836f3ffc7fd849b1fad06061d0866f06ea44920a6c65b021609bc2658329029a3a2c12b800305e9053635286a90bca076203bc077055e0bd47088256819f152c067800c8283082c2a585c3028103e60a685f9006901fe33c838a80f714ec03d4067aada040a01ac07f1a3e00d407c815f0976019c650814d024a07640c0812106da4b243759121054208e426c866d0c260e841ba84632249060607c815f0cb200d425d86a900fe0b9c177800f1a3e0a3417a909c80ff003c127828d00ce04fc01a80f902be12ec09281d90e0201fc1778b2f054103e638080f901da049207cc12501f206041b641b38d52196c35889fd036d03e601a818101f206c625e826e83030d640a640f981f2196c38040f9806a1aa407c81011d161c0207cc035029a003c650835706be580409f814708ca0614105826f01f22ba20a6c14d0302003c103407380e610ca0c0c00f138206c406a81b3007206020a1c1430a5506ce0ec800f0362035412d89c1291a06220d8c4a102990616015823b2bb617a41fa96e68303003c0c0860500690606137801104161a9432b8125097a0e540c086b703de243c89182bd044e190c68e41818532082c1ca84bd002214d499087c30fca29dc1139578828749fc22940f5809a080421984210f2d035635a800f0bf60002068d6e724c501fe01a84bb0d5201fc456801080ff0b9401a84bb0d5201fc064c12302b501fe65081210bee08ec0de826e806b052c65083b700fe032406896d3030a00d41e782e705d600ac1488c0c806b03540c296d3001e040c21985150a3a0e8c0ba81732c3e00d4397802b01ea15a4a1a83dc81ab194465d843281a301fc06483b703620c5c219851d02ea0b9c175818101aa03443b384a100ce003c0a182bb05ea3c020d8c07f01920edc00781b102062ed428e817505d61c7c890929105cd06c603f80c9001e0f9c1758df3075a08dc89091f70e0e05d2064c067001e108418b8393074e0fc41fa82e7041604846f982ef0a920e84a7d81d880ff0edc033800f0032032403f83a7062e10cc1fd97dc81931c74175407f801e00640c296d300fe587c397802b05d6032467d818080ff1bac0d9807e833f1c74b25418587ce0ea4219414d801e2702092c00f0215020eae8814b009a10ccb69933507523082033c00f0a1e0064ab4830d00ce5a047a48ccc80cf19e415b400f801e19e4ab2823119420c340338089080a1cba033c3210022003c03386792ad204fc0a59565044e053404183b7024a181c8f384cd030a08c40a38ca1061a067c00b8b1306dd020e0a6800f2ad2052c09f8679061a0c8400880670a6a1ad40419418833f3284007830d2aca08c4397814d044e55a40a5813f062219e410280670642004428783b7024a181c8f384cd030a044c0d8927a830b17b40cf414d801e5594118822d044e55a40a3867919420c341908603011e06142028525029a099a036c06d134d067e378819f050d0536007850f2baa0c840088067069219e4052814d1fb61b720a6cb3901be090a0a2c26302e9049600786e10642004403385ed0a6a195c0a5826926fd020e36b84cd0c0e0cf2033c00f28d6082a007c06705463284041814b028e04941718145041617f4104800f061209f4b4d91af056a05e4a8890db281e5e84b13867b0b660a0c2c684470869051619080110bda049417780830296019c15186570542076416a88cf04dd0496041814b01f204941728083029604fc65083210022089c11a820b0a6a05140e587ef0f8a42dc1374145846205342814125a54e0b94113822d06420044033808302960aa415c820b028a04fc650865715d2049425d815e824b14d432b8947072609bc3be89f8801f17f4650800f2c15020e04182e681f310a41504083a5ca082c03380f90106328499a8321024a4aec2e1801105d6089c2eb82bb0b424b4a092c603011e54bc1a483d502ee444c0888b648107020c033832100220494301808f2a5e0f540bb83d302022bf41c98bab25ca089c10592330fd61ebc17e412580ce0a8c09283dd03420c84177808300220bac9728227041614d40e587eb0fe21ebc3c4821105fb1c5c0af42118e02042418e8c7a824b05cc0808124839729dc13741258642020c191870104de057c25e86e681f3))) (q (ReplayFast.packedGroup 6 0xe44001840f01e20aec813915507420e442df815b21220dd414c81e90315000e1d083910b7e00448a98383010202d404b80031f86017c79040b587420e442df80a1882e0d8c842809786ea0a82040c35900010146008800106b2003a008c011001e15b4124401183b202040b186a503120e842d085b900a2004429982a103c2056c26984831e8a17ac8aa8375203641b484680c5094a00d49b1821c8103062403d4051802214cc1fe81f905ee38c47a2807b02c500d605d9132800302d404b803500020784052815f0cb2014435288190f660a8416988108003025c00093590101000604b870101021ba4001815f0cb20144008800102c6140c0858183033a51ca000c6e904a2000204bc15b012e005c04040978e02057c13784c70cb2014400781d90d4a1ac43ba8081021607a416182d30006081a040c70101020e5c0af816300a21b9a002c0051381020604081d9001e00d606a803481031c04146815f00a21a94092803501aa09bc26380c880a30144040409387261d841d1405180a2024c17b80170009024e04b8093041617c435785eb02be0a84085812103c20914050828d0e020b4c40881670135028610585f1002e042a04bc093041617c4085813b038e0012049c15f0542024c04b86af08c6513c3d5912701420e4c99080b583b20146028870081431abc150815f08c6513c3d590af0126025c2f587f70c0e15cc28781d8812f14eca7886af0bd617941d181d90fee17a4231835506ba19b4303944f0f5642bc04b86be81270a840af853b29e21abc2f581e1016a024c1d187f70bd2181c1aa835d06960764b4083a10cde0dd48928097899a0c041e78ad4812702d40af86af0bd6078415084cf289e1eac167818080a30a840af8051091e02945c6807b02320f7430f87ad0f9e01ec08481e105fe09140d284cd1f4a4f840e140518126003c3708679092214ac29784eb082a08cc370830d2a8e014417685af102a52b2000c55f0001024e33c849101260a949674093971a024c0dd86e1001e140c248867909d2439492889db08a20bd4828409389220b4c08c922f1cf9021e0dc8f3880ef010c0a4802a80a31b8433b83390c36030418786d6801f003c137824900a2020403b812501f201ec10585e502b61c0425e86a70cb61adc0f4881922460af485f87c50c86581a03bc051055e042c380815b048a196c0f4825700ee51fc71440518536014417a400f802e003c0b187010102021c0939569027e54e412282f302c1021e00782be81030c8c09b8241065101ee07c800f003101d6058827a80e342c475a893b1d6101a61a9835b251e180c2da8673076e4a0c9c186950d2601a4038802b08aa45742bd80b104f65ac458b4071804a07ea034c603076e1a549479383071e10bc3398c4280cf497c94f836080a70a9c20b403f807e001c0d7403f802e00e645c8004802f08fc80e81251a3e0bec01c80170cf601c401f8067271213843de845c807f08fc80e8125002e19ec0348ca1007e4cac03a825d05f6347c029939d032a15bc16c40759a3e08fc80e812500d2328401f8053273a06540f7807102320f7417d808706760164374909e80a708fc80e8125007201c400b867b00d2328401f811905a61c04995822d1a3e04fc17d801301f603fc16e82d92be602c400882a900f601d4128805280f70f7486e90e30e8640f2038d01d047e04940388069194200fc00b867b05f64cac68f95b900f6361401e81ef0102021e57b827480f700e417d80170cf656e468f901d047e04940388069194200fc0b882a900221c04995813f00f64e74040807504a24aea03ac20b00ea09d4301808680eb0f740b18075048a04140b2408784aa09ba03dc8150e0208fc09280a90332063403d808184ba15ba03dc3dd0552082c353833b0d6a1ba451981d1026a3b4422f8245090605fc0f34071802e05c499582311dad005e03880170026407417d932b045a00e44a082bb047e0494105822702c632841b7864d03e21022038d01d05f64cac116803912820aec078823f024a082c1138d1f027e01ec10d8071050207448f0826f0b7e0d643a18f6080e30b4c08c807080f7407417d932b045a00e44a082bb01e20e8411f81250462347c650803f02a2098401584a100f60d4c1a7407b822a0b4c038c0b5091e3f22033c00526560984118800f1a3e328433d82d30232019c0fe85392be6176c25080ff016a123c7e3802b03a20f9a033c1e5001e1c040fa82a905a60acc129403f800a00fc0a78d1e807f001401f822d265500fe002803f2df61ba42cd820b0022000c128870126560bec11383030842014c026830107261d0c91987eb0fba20e2029c01104de07040ad404380ce10ca01fc0050e02196c007816303b200fc0f080430022014c09b82a106c60f82029c60106aa5914029832b05ca0b9c11881512251014e13a83db010e05441e780c1073610ca021c2a1001e1a943808245041617b40cb831507b900fe2fe8235254e0cac91e4005801e01ec972803f2c16001407b804300a5001603d803f2d3608d4a85960b254e4b949d085fd000a003c03882c923da498c063840680e301ec01f969b046a542c1148071235e0e92038c07b007e582c972800f01f6011c029403f80f64b9411a950b27424a9c2fe8071001e00fc0098081273a5c5c1668ac9074e1944180403f801e) (q (ReplayFast.packedGroup 6 0x216cc14125390b560a0944485a74a7c00042cf9faa0002166cac100010b260a08a66857f05044bb42bb828229c215cc14113690ade85a8000856b050420642b382822362158d2c700010abe0a095dc85530504ae842a7ab1e0002152cbad00010a8e725800085434a0c0004299a57e0002148d11900010a363e38000850f0504a0542838f36000213ed0eb000109ce874800084df1a6c000426b8d2a0002134c6df0001099e372800084c71a44000425f8d1e000212ec68b0001096e33a800084af19cc00042558ce20002129c14118f509460a08c72849f050453742498282323a122c1411909090e0a082b4837f05040df41c38282070a11bc141137908ce0a08c968463050464642238282325210ec5b50001086e0a082ae84231a64000420b8d420002104c69f0001081e0a08b8883fb050464441f38282326a0f8c1411921079e349800083c31a5c00041d9891200020e9d2ad000107462438386838f05043a540898a0605e41db8089265d07060dd95cd1b4106ee26c84cf1bb506c6b6e800080cb019455041af80ca2a6a0d4c06512cd069e0a09212834b0b9c09f8bd1029506760a08c7e82170504085412b8b4a04aa0ccc06514ad065ea89847e8313077c59d4103820610cc1f995ac818b03140fc414987a20eda082d6d9020a58ca09dd15d1e110416000868d0ab213c205fc5a5045e356205ad07b0001022e00086e50a0501be045800080970504000867304d6101c223802f02f1000e025800300dd01de05e80ad017e0fb409d4003828201cc8ae8003038625dc0c48077093a047c75d40779d6e0002039d259016901be0a08073055e2904025804d00de457403b8ef101ff05040008c870666112c1ac824b2e820da456f407780020504039915d055e2904025804d2ca20d640e1841712ee4f4407280fe80e745740a081f908d629041578ec28097000402680732ca2020c000807308fe0134037815b020a052434b819700160d5c1af8d35009601da0cbc001028211fc0a486970d121ad4026915d00de101cbba88ff161a491c95d80890b1218720a4c001009a59440a4410580020134039847f2ca21a4c0a44073820a112c0008141032e1c24026806f032e06640398113033a4d040a58432833b000433a803d8d6a0134203803c833334d42d4419780020134039806f032e1ad434381990b52158401ed36d00790666026807300de101c01e84811a92183201ec141241209cc01a803d0205065e0398149828a452a039c0010dca2b042818072820b0504000810102b6020c244810506d2017c92c859f029206745fb96c3033105260a080010dca12241b48197028200045e0804d00de116c7858f1d190e0dd40a48be31d9e16d4235419d82820004372848906d2065c2cf815b053e066461d845b055e08620ccc15b03d20b0c3b887510449065e00081410b3e056c4df89ad133a0a7c0e981e914221e342b082af139e40420cac1411bb606b464d40838282020c00c4193827e46e40a5418b828207e42358a41055e38a201cc59f023e00e20a2c04d02960f7c21982eb07e648440a24189831227dc22c8a088313116c1178d8c830f0dd46d0418182822fd20bfc1411742064c229410580020504372852708ea14aa032c15b000205040828c7b031235643728007023230a452989e51ae6068c35280651ac206040bf97df0a062ec2032c0010282001c6b98c2916c61b940c38064831305046a08c7b09fa06a422c8119038612345298fa4820b30a44f28189176e056c0a0810518f6062c64f87810eda0b0c0f68d608317000405286e50a060504afc41898002029437284cb259233d20c3d15d0a0657e41578e7080cb050463d80cf19ea2ec40f48064830724ec53941258282294c092418183da294c745417f9cfe429a0b8c66b0cda36520b3c4d31b9d05964848cf4826f07e476281371e19058e1ba8fb482c301141bc415f88c2315a0a8c25f189d05362308a0c8293318c1f5930482834074000413ba2ea014209bc46b09a22dc2093c555082d04960e1874b1d0d04860d68115821205b439340f981f22c2450440f989b203e2035cc7b00d6201a085c169038503fe0308eac81f7376c0688a1c81f313444f640f59fee4014227900281db056c00081f9227e0abc1dc95e513963b0a06ac6570cb626541dc8c3281a311b426790008103000489f82af02b6000489f81c3109101ee02f8ac68073000434d8673158d005e9f48000801f0004026843306b2127a001c0010dca5914001800580023f543729357000e1224b24824b08fe00145d0920d2c765abc229400580021b9400392ad26be050a001c0010dca122432796491a590006001803901020004002870102160914076814c800b02041b187010102003c000865b002d00060028081000203e403d8073829603d2037c06f00e50016002800101a20d6419440d1810206c438080810542003c06884d903b1034621486a90cb607cc89390af001e432c068857303b103461c980050c0e1fdc10593a504dd020604080048193013426e40b5a1ee0142002c003016a0012063c4c3026102d66cb800305c1005e194816303b20a841f081e08007000c33d80170791028602683a30e0a00461d1805080070044001821b074216fc1c891550102028204bc561158d014602683008007014400883a10b7e) (ReplayFast.packedGroup 6 0xa68ae80c5018200a409d40c18182105c192835908e2037e2dd8f0e818b030415b825702fa09f410486b502b6038c09d9165082e014c93c80c501bd038e13e817d03b603141fc40df879a09d47828f0d1de2113c1cd40c59556011c1b280e303f1030606080df0189038e0008bce818b095c10486b502fa3c2c8288059018a405c13a909501d5037e060825704120ce4190813b0042036e06d91fb00b20d3a010c0211429030615b80c120ea33ec0308f0a81830adc0608d9502ce37c2069c0f103122eba060c0c120ee034c0ad82b701be177416c8f0b22f659e206fc2b726e62cd414b825b03be56a435a820881a7133415b907922aa41a481680d31862182461a82d103be096c7e9820908ae1ad459d8d9881a70adc0c340c18b3e096c105409984ce14aa014c02122aa3c12010c93b1e15005629f802904b6008413786b52d8e560c0148383002900860148015043a0e0a00ac0c101320054870853f004227842cc809680430304010821b002a02648708561030500860608099002a438429f8029004a00846ae81e30456090c0c140c1818257f42ff96c7043a14fc59d80f30742034c05a812481a70054060809921c257f42ff96c7043a14fc59d80f3074209ac18281c304e503061348387056e095404c8029004a008400a80d3041e0b140e882b10532100c06040d381320054870828d0ac2060c145824281335dc40344085958625fc5474069805200540429319010a08ec00a8021004a436c03480ad01be02a405597a104aa09a4003838b009a49eca0c4085823a541406f80d3015a02a40558623050602641d08aed05ce1ad40424099802a038c08e80df015a02ac31182832a0a01a40ee80d30152026413381430771038e06f85bb01c5047607180df0b7603cc00a8021004a4b1403481dd015a034c054830d054a013422980990237099c9fa409980320d6420b809880d3038c06f80690b7502160a1814a80d300540108025258a038c0ee80df015a00a4afe85610aba021420a83c100d209a413583db1262006408e8a531ce501a6afe8085082a029407185610a06155408d8d1300d2313c6ac89ab083e1b9a08dc02501be038c2b0825b041257f404283c1082a005401092c526e60b14165926d295a046a034c0d303ba038c2b095fd010a10542aa815b1d5651244548068810b038cafe80ad0052037c1c280d3010a074c139c1c700e1077606f80e30b7603cc10d41db92763c12071c0e31a6a086c06f81db2bfa2b1c1d2841683b7076c137834904e5076e01280e306b2008496a81d704ce056c192898081c7037c9238ac701c6035c1e58b1104b6082c0fc8c1510fd046e06b80e304da037c05680ab0c4e034c0548025002a046c096832503b604d464e905d064e265a072c41503a5021600580850436039206fc0df05260f2415a83b30042009400a81cd04ae034c056802905ce0b941c581dd079e105481f87bd05460a6413d43cf87a203921d9c3b30793037c10e9246876700840128015039a0a4c01485fb015a02ac109830d0c4a0a8a13dc21d2a0a07e413d42938042009400a81cd04ae084c06f838b0b9e09ac1db427b815a02ac2c08d130c4901c62cf80708253086c13d40df815a00a406cc7230f45034e01480ad0e46036407080d3158e1e8c069c0e101a60f2406f95990aba00540108025258a57f4014825b071610d41e983a30386002c00c40df8526037c05680ab01c20f24acc86270aba00540108025258a57f406980a90052099c0dc83d305f60f3c09483b2879f108c15243c98526038406f80ad01520f3c1ac83d705ee06e41e443d781c2036406f80ad015648441ea81c100a21e5c11d903087ab3cac78f893b1e5d0f3e2dd829381a60a4a06fc0d3051a037c149c21d2b321374087802e81bf0a3415b800701c2036406f80ad015200a40128021002a0e142dd92c50ac201fc0e19287052611fc93d8299058a060e0ad970103065122149c2932bf90f2622983b9866611fa1d8c45b08b228120dbc1c7036d0eb60d680d08757153443f43a997b6140c690437bac4a15641bd43a78bfe16ea144c0bf1e5105061d38cc480d70a2402b821680d30504035400180d20002033c067000101c60388000837b05040de4007800e0002145c28b000106ae0a081aa868305041a041db8282076a05cc1410171002600480008197032c00043a782822fca174c14105d10e9623b800087432174000404f8282013a1cfc47b0001086610c8000863f0c7c000424d849a00021cec14124c90e6e0a095e4872f05046874395828229421c9c14122690e1e3c6800086f305044764373828228aa1b8c14114810db60a0875c86d305045134363828214221aec87b00010d5639d8000869f05048fa434b893e0002017c001028200ba1a4c141190d03ae0a080ea868b0504a5e433d8282540a077c0ef00010cee0a087a0867305048f64337a7ce000219acc4d00010cc60a091b2865b171c000417d82fa0002195c14120e50ca60a095e686470504bba432182825ac218ed2b500010c5e4b48000862b05047034311828240a2187c14127050c260a08c8a860b0504bdc4117822e0002181c141123d0c060a08ba085ff0ec400042fd82825c1a17dc14113cd0bdeb2e800085eb594400042f38282499a114c14104510bc60a0897c85db050457942e1aa7e)))) (q (q (ReplayFast.packedGroup 6 0x2e612b826f04ce0a1c0e1833d00fe0d1405c80d3801605f205cc25704de1ad418796a7051a034c05c844c81a7095c5968553073101fe03f80d281d711fc085820081c704fc5b3814a81b7094c04f8bb081a7095c13782670436070c08e83251df6034c1b440d9953e11e46a040d384b609bc1338287068a01fc05f82891e620e249248f1c80ff096c137826703860aa4143807f1a920d4c06c407f84b609bc13381c305525a9c03f80b984b6164a03fc44d29de05ac0174005800601fc002826b04b602e416e80cb8006157c65c40b98006001410e81f904360b1444c409b889a0524017407f843a00fc226842d06ca0106020802e800b000c135825b0a0601fc0e18005000609ac10e805280ff01fc000803e811300d46b94001843a0bd421680012afa00ba03fc21d006a0a1c19e834502fa00fc23f9249242207041ea403f843a0d8201ac4f305fe000c01a828d058a0a0c59a825b0b02121c1f28298806b457401a82ff000e070c08c8a5300fe39aa01ac003007e45740ad8211000e09a4222844b006a50ac10d833d0112026a01fc03f04b64604631938b0a7a0d7204dc1c7144901fe00381c680eb000c108825b27ee103a01ac003058a09e41414029850e072a00dc119047e294c00d821b013e009e8ae8e708037006c11b40218136067200dc15b14a606040f482c30ee61ecc129819d2792093a009c38d0b365a2a001c02100060a4400993430035004e01080030026006e003848c8027096c01084450026205400d40138006008422280db04b6101c8ae829100260ce403a40138006001c010915d08961114009802706a60d0c071843303b649ec8e7833519c1004e0108003088a036c12d840722ba0a44014801300fe0d94000857d0251004e010844504b6004c8e7801b80360e2a014c0210006036c222829123ce15e403f401b80060a44544847280074574001802900360cb413380350172032c2818ef11d8a03ac2ba81ea81970cb41b040b9865a099c10d80538a060d8201ac32d179d00a600182672c8a000c18e855d0ac2056c0148267062e006c196821b1716034c59d8f111f3245fc08489d906e23bc2014c5590639006e010801b2c664574739401b803606c4001401b82b6000c18e802104ce00d400d8317020a00a201ac21b0042152c0fc803505da07b484c8ef11f5e02e408b40359f56017c762402984363ebc8aa802902c60e6a00dc31d0042086c07581051f5d000e01a915d0006096c029801b0ca215dc05e91650195014e2e7801b80a6006c0e1915d04b6056c757830306f207b42038ec480a7000c10e8539006a03cc02940c5902a4cb201ac003293a006c8ae80030206087409b80e30006084c081821d018a15f401a83411375040e00d81c322ba000c12d8021018a040c09b815b029a3fd418184450b06101c80c413783860084a638ce08207366c78740f3817a45748b292491365032e010848d04b6154c4d984450161014e12d8576806b086c079401b8036096cadc401b8006008400d841706e6049c35a81e7055200d410983210196194408180530821040e00d8003006a0c8410982a9082e00841b9915d2b7a0fbc11c815301ae08340ba9627063e04dc0a540cb854a11f42a0831502ce006201ac0cb0005006e8ae8003006a26cc00d854d019752740cd8310803700d406582a90d6a45744d9800304b6008432885cf0b1e084c246855321ee4a242239721050e006c00c4035827645740018021043a040c01a81570b9e0b44670833f2bfe30020abc0030206055a01ac0030042079c8ae8397050e064492a8555180239cc01a802f02af0c24058949c8207000c10e96330041037e0ce83290572437a01ac151082e060c09d810902c9000e8aa80350006152c8ae85bb136500d6010848d0006152c12d84f506e6105c52390552c660f3422284710b760c8420385cb02ae5b1480384e502f228ba001c021091a000c01a8359030d00d608180df006a134c0b88375044606b40ee820903c505c601a80df09a6040c010848d0006096c1ac8417027625fc12881ad0b1641ac0d38fee82070084246800306b2038a06fc035000600846e7848d06ea040cbcd80de820703c4b348dd320de43dc92e907106b25f8c0284035800636246d08d95018a06744f981ad041200d430386091b3217e429d979b22ba2cec501403582e2008422f9325009a0804152881508e5000e0ef800313de28440818a008007077c01a8d9303e2376c0d68021091a082410581bb0005082601084cd034e077201ac1df006a0674122810386ea134c104925d01bf457478240358042123412d80df050200d402685cb05ae040c40a829481bf008424681df0416083c59e846922ba037a107c375037601448ae91731e09082e0f18ff3035a360c1ba82099e1a028c83541e3a45e3c320efc0211b2a371c1188de1141606b426981dd245e069c78641dd9fe63abc67d806083b7372c21841c5870202b405e830683130b9c2fa813f0b39061e6ed841713e204ea0c1c4170a5204ea0bec603011e07120b3c6032c8d04963b481f8823b016453d832a81e707e46628369201d038e20b8c010275036e2dd8290818b123401040b980420164917963302f102d669c8af0805302e40ad402184b6082405a802906720c84062813b004249240ed40c58672036a060c1e917c9) (q (ReplayFast.packedGroup 6 0x7b4051805f050e02f405680b300c6345ca57836b104d018e352815b03da028c32d82670052174c0308a050926532425e83110bea0f7c87980628147099c67f97610be6124a02fc15b03da1aec02f803184ce00a40009211103a070c1c080eb006200ba035c6a5001a01ac2f9807480d7349c000806a80eb152c0298029092612f4306847e80bf01ac2f9805e80d7099c01486bb13aa345c0d6846d09a60fa202fc2670d761a942498a2d299212f41ef400d801a01d402f80a300f2012c2b386070436005c8b087f722ba4dcc8b9806b08b60e6ca0b8ed880d7056c4d6899903d2477c03540c1a1320602051c075001a01e4025859f0ace181c00b91610fee45749b991731dc215c4061409d80f2166a04bc5fd046a06aa03ad17d0c12318402f800d00f2012c2cf85670d7608cc0ad8be5053e07a4112874d0ea21db43c282c3225e4b640808109034259a424c8f9880bf159c00680790096017a035cebf0ae23b2202fd645002d003602f800d00d6056c23480752c4a4574740407582b60404529836122ba0c8c051406b80be00345e7405f82b611a400686090ace181c02f8d6b13b2285c08485a500d607948c782c301c23a043b985e10f6605ec695406b82b6285c6b5810908d2159c04b8f4d00ea01ac76940979ad6285c0ad810908d2159c8ae8ed3013a01ae74081e900d60464ba48be480eb3d34a1583390701017e2b3860722c21fdc9b9917322ba027202ec6a5141a26b4502837d13a90036060815b00be159c3038469001a0d0403a805d0bfa071404b8a0d135a27cc0f680cc812f056c23483a5012e30dc6c88d8903da06b4769922f1fc9025e0ad846906ea4574790405d8c0e1824006807502b611a41d285670d76276450b8d9900ba59a422d837503da134c082925d204901d62b38aab231e0e0c76b81d70139003606083a5086e159c8ae800d00ea103cae58096801b152c00640c182b6017c3048567043611a407f845f0206045c207810b0182276208bc56702b611a407f845f0206096c9fb410b881e405414f8be48207056c234825b0ace02d419d839b06ea162c08240ff874a056c8ae8ac7082e0d640fc80a3816a3b4a02fc15b04b6017c2b3858a80bf028c1298469030208dc08485a501fe030c02f8fc2814708dc2b38469033a0dd422d8103074a1824119818103fa134c03a824903da041492e80a31e690416061918f2035040e8aa908881ff0dd40ce40f388f20542001c0ff000503b652c800281c30e7c00140c3849a000a057ccb90005026e51e800280ff3054001407984d6000a033c2630005015612f800280a70974001404b8422000a01fc2c7000500a60f08002800b0114014800506b20d5c8c48449000200fc0208ac7083225e4021c11f003d0106001826b0aba0eda01fc0030002010c10085f921ca0edc1358ac6805305a49684005800246240148004805f0bdc0dd83d4805300a48c48449000203841e0811f21ca0bf401784328053462422480012a2a34b40b484330052106408f802f8b76007a014c001231200162dd8ac68003095c014821d000218340018029043a000492393b704220014226804126a90016000803f00510006001800100520874a76826b0a0607fc917821104ae0dec01591cb000900ae10d8369198a3b0a000c003000200a41358211013600ac0b481110226000c135914b043a00d41a98257078a043c26e843303f643fc1ca80af08a60bda015c003005209ac8a58035042200040e182f702fe2b3402683c5086500060018029000209ac1e583b68003000c014802b04220384872826b269e105c906805526be02cc17d85492d4e3bbc05883e3005e00049b7402b805208741b0837f000600a41a284130056012c0da922f043a0844a7693c1025a47dc10a80ec8097000c014826b0a0500ae0018029068a0384872826b04220bec1ce818d05cd00a603f837304ae101401580030052019c0fc8053072e4d840e1887f006301648c482bb031a05da015c003058a00a402981c304ae00ac00c82e701e617d42a0838b028e00bc21a402d84a6036cab1402b80060b14029810b05cd00a6001807f03c2014c014810b23120edc17382eb067a0b14130887e8053000c03f8053038603cc01a82a903c2140c0aa8287072e095c2cd83b7055e0e4c312818d1386051c0a585950576030c01483af009600b41a6802b086a15340ad8047285500b60018035047e159c1cc8597039a0b14165802d05ca09840ad94470556263c763807907b23b4479a80311cc101e61428831077a0f0c3bd870305f201e47ba404b800601fc0f080530386166c14382af029600d401483971386030c0c682bb0c4a03cc1c983b700ce095c2b3843700960c242a9826d288e0b8c0ad898f01ba3b1c1ec84611e6903ce0b7836d055d014e001825700fe0e94917806703c2014c10d85cd02b60e941b080cb285503be74083891ced034e1c48f2a80cf01fc01a8067050e14e4069807524920e62069c07f091a019e00180670a7201fc0f08257036a06e406996451972506a069d4f10c2a03ba033c0030a7201fc0f0825703860c0400383a524921e8c1cc85f9081e101402380670a0607da05cd69b046a4e8c92a407f8172095c137826703860cf403f86b5068a034c07982d303ea1402079c0b904ae09bc133834500fe0cf40e180d306c1) (ReplayFast.packedGroup 6 0xd6c13b927d0122016c08f8a1f003a238c0fd80250716150411e8e5306c63e9c7f68fe51ea23fac019807d039d00a600780030022095c029401f800a00a40b98111003d00a60a3801f801e0044001825704de0b3c1548005002e112cb9481fa8023004400183a48023457400f80670b16007c0088005000600a42258035050200c407c803f04e100a601a8417076a4594008802b002245940ea800f024e001400195cb0696047c0e38028805707540078127000a000c21b881505b64e7402f80e7023e52ac07c8f93200a1c6c7e5401f8022005c001800f051a5c4c2268ac70502007c09392d0805340147fe849b1fb1007e0088003001e2b1c01c802f003d0046015805100520042017c3c1082d00a6ae5834a802300bc015805122e60804014800500061274563844b102a037c027827106ea0114021833700223002022c3912109010e0018ac7005601448b98005093a00a415f8201102a112c1388031059225ac027800d01be0dd401780ef02ba300405083c7249900be015805122e600a4002800300ee00f2015c029000a000c01583f700ee10041fd849d01be0afc0278375001a3c8a015c017005610cc01a84f922e600a4002800322ca00f2015c14f006a13e2014c005002e003c8a582050106052c0a28175033e102c200806c800b005c014800503b2112c015820502960aca015c0350052003c00281d9024e48bc00082870702000c15681c10061001600b80048053005c0148005800a1132014c1d90385005e001800f054d000e025800f22ba3284014800300d200ac000800526aa0d7c00b402b8052000c01a802b00d633ec02180a91036012c8ae8069194201542248045080a2d1c03d802e8057012c8ae8029000601a405680a9194200d402a800f08fe11340a18453071e19442bb813501f2105c1ea4029806a45740258055001e45542ea857b0aa600041c38029085e013405e83f7025a012409a80f91e56300428191df005501268aa84490af5000e00780032296012403181110226328402a84490aba07ec1d3860c80c7003c8a5805502f210142ae83d12ced0126007914b000258b2001c05500c60ccc0018001073a06fc179818f161d000e031893900c60404650915d0b3e01d4024808100e21124001837905e20c0c15285312761020603a804900c6112403dc03524f2010c1908055001e092c281804b2e260a942ac966b006a45740078017016216cc04080d52a920ba2024c0350096003c18282fb02862b340268049086501d6031833300aa012c00780bb06160b7410b8387021e02c2031c03522ba012c23f807500f6063440a8acd00c604d407c916507a901ee03a830b05cd01d6025844d085e11fc01a915d001e04b40df8135028603e414083d5143e0eda017c071005e037a035c0070096015400780ab015202b408d8453000a00a430580d7029605d2031c04b089a10bc23f800f159a07bc295405f84e2047c81e4053889609ba024c04d0096096c1a183c10626065a021c04b001e01441a18041076e0f140cb40319e6a034c78f4029801e0764297400f80f2099c014915d001e00041a28ac6801f00c48ae8359001e056c4f9804308c23642021c07900522bbc01fc03f2d79003e02f826700621ad4471915d00f20d64134805306b6043c203838b00c6162453680f700d6010c140800f0079010e0188359021e010c024406b80f249242a6833910fd010e018915d00f200a41ac8269005e0d2c021406380a601e4014803106b2017c08784070d6a4574134826722aa01ec190916508e20f3493c8ed301ea09d40a0405f84ce00c435a88e300520d4c8ae807906b209a423f844d05020e3c328842f00be2b1c8b2847106960f340bc939d003d017e03c80532b09012613380310d6a238c014971322ba01e41ac80530402014407b834b03f62b1a01ec1c7093900c6134826700a600a402f815b00ea012401880630536086c198833909f201ac01e84d90146060412481fd03da11b40689021038e101c132928702f100f61338063066209a419c84f90436017c0298029009a11fc1008051007a480a035c26904ce00a46998c691bd6376c0f983bb0986196c0d6846d1c4a558a031c04900624574031404984d2067461b80491b41018e03a806300d609a413380290166065407d40b380ea018c03582670052136405181fd08da3cba051c07504ce00a402483ad189d01d613489ad046e012450e406b82b6017c03c80530052013423f820100a2101cb8980f70686480ca1580c903a1018e0ad805f00f209a4133805300520a04026847f080e474c1a88aef043e2b82018c26904ce0a1c018405f80f2099c35a802922ba0d5c20b806b2b022b1c3d1974124c20b82024c2670d76017c03180750cda028c50696a30092372435f81ad08da4c72051c07904ce00a48ae841707622b1c6cd8f3080eb099c01489f31b1233fc8ae8417045e25fc794406380be181c006806b1bbe3644031968b22220e32035c07904ce00a48ae8357082e2b1c2ca827f19825d02031c65b04ce1aec3528a0d2d460124af68dc880bf056c03c826700521a942a581ed0146017c303800d00d60a1c031807513aa345c69381ad08da165476b8fe280c701e402986b5071a5154bf2405f8d4a056c0f680a30a96017c031968b071a025cb5480472cd5018e13386a502b6))) (q (q (ReplayFast.packedGroup 6 0x2c00781b1000600144cc8035143a1a944f2800b04ce00444d6815b0436006c01997d113aa131c091400b8006003c01a8005143a27944288a050016266412d801b003222a400f400b8006003c0028035143a28144f28015142e008c005899f01d227ca011c003000a28144f28035143a071c52988c513e50056120800e8023001411b400f800600d400289ad143a27945068583001e27542638130801f0014506858302b6003c1b484610675003e0018005141a26b401a800f143a160c352860305420294008810114465e8cb318e8a8023180c0479329064605dc1c98397050e115458880a71385003e00289ad001e0044264810d141a001400789ad003a056a008c00512e500260018d72800b000c12d800504ce09bc004810114a6004400a800300164ca4191852102490056001806e8023000c002815b0012294c13380230d4a005408482530202086c06d8bb103d20a8401994990bd633d47618123097a052cbf340058006008c352825b002a002408482530cb602940a881ad02b6009406d8bb1005a4b641bb955b0f0e358400287d300224c0a012c0030012294c00a810904a605440d68023020200946b0800b019d0096001815b014a1a94129865b03da00948b382ef05ce17d409f84d10365009600185ed2fbe35ac994833d072e0a1c05c402380060054004810901110056001800914a6060401a8015004a313c0048023004e0bbc0d68188804f000c1778c3b033a30740d680e305cd009600a82ef04b600940ad846118ae5b2415081b10bf202ba012d15d04b60054177800902020dbcb648001018a40f2011c00301e62a7c60e40158006002401a8015014a313c6348c2908f230dc04a812f263d005600a8c370006099c004825b043600440108b75185206040ad8d430f021eb47dc8033182d0086001801b0de9005600b8015186d005e01a8c68802b000c6148015059a318200ac0030cda002408080150d82294c78180870002056c197809b0362057a00ac467104a1eb40458fb9182d0046001845f017e099c13740098006004400481811852169400a813d0e5644f200ac003002a00240c081ad0046313a008c25b05de5b2400182ef002e005495382e505ce00240c080c500fe00040088259103e35ec18c8e6a8023000c0008017002a4a9c1728009006a31a43528c2902b60d5462b884700420a6c16a802500220a846274025800606045b18a6114ba21ca010c0030012060400a8021023245dc530402180064a9c63082e71852052cb6f8427182e118426a40178006002400a82e5045a096c0c08c2900b208a4b64807f231e000413a80370d6a180c5308bb704de068c22f872c802b002400a80c102b5005600180150436056c00b8fb3026602d480a401782b60054004815e802b000c0048035002a313c6348c29030206b44628c36802b096c00a82ef054217e407640158006002401a8c69186e19b40c08b750436027ca178027001a015c94a87f502c23172004c003002a094c0ce842508ce056c0048025040d0026001815b002a0024129819d08ce109400b81b10491005e001825303da244a002c003177617e4002853b260d00462fa883b03490026001801504a6005c0ad8009049207b4010400980060054129801708f202940088029001200bc0de82510016093c083819c805f103c0f280b68053000c00a8253002e11e4052820702b607a448b401f8bf2103c29d8bbb080a011c631838b012606142159242802f07f400ac02f005200e40018031005e00a400f80090d4a00d401d8017135600142078bbb12f2318c8ea848d002900ee6c480030bd60294233866d134605b40f28825012e00ec169889e8077096c01d40318006096c01780a50052007c00486a5006a00c45e980392f2e3624233866d134605b40f28825012e0d5401dc36f2cd2455a01cc003014a1b9a018d31b02b607a40e4402f82b600a42d2802b005e00e4001821b04ce0a84019862b006100e6001801b149500cea4c92c9019607e4a1540318006086c1df8011098e12ec5db8b9f051e052ca4c81e9011a3b0a017c0030047099c2818022805713240d181148053000c00f8d5904ce096c137845f0052000c1668d6b02b6037423096728053000c0ad825b01b62ec40f482c30ee21dcc3b687510e561e0411081390636080c56e401f8012007c00184fd014a06b423c8114803f000c0d684fd014a036400f87bf1a82019498f819325bd007e00184fd014a1f3c28584d31a8100762308646802f000c0528b4b2f763a2a004c003006a35cc00b8035003a099c00f842508ce096c13780090a06056c5f6802583d2244a00fc0351b4100766d08003014a119c0908dda802f00d40f94011887618ec31e9394801f000c0d4400587462eea001c005002202f40018723002e11f2001c00323ae00168ae800f0007004412b8003003a007c16780050079003e00b80250022095c0018359001e140c13b9249015a47cc03083aa804b004412b801700060094014854d2a3500a6001801104ae009492480ad00c2007c946807324b243dc00e82cf000a4aec9ce81b70052007c001801104ae0b3c0028159010900960128011002e57ca012c01d003e000c0088257059e001495d93b7007a004412b8017007607ea00ec0030052004412b82cf2b96007c0078005002e105c52383b50a06) (ReplayFast.packedGroup 4 0x7c00b400b8016004a010c00b0751000e0018d588033000c052401780062ec2008c003002e06bc00780071596004450640178046002c0018017000a012c003800102b614bc1ff8065000a167c35983470f2a04ac4b94017800602940ad800300ca000c0038a530039003e0038249001e056c00280030016094c2cf86b30aea093a007c0030492094c003825102b6003c160401580063582008c5a50055003e0848236801b000c67a400b80f20012003c15b000e001400a821d18b9001e0078017189e001c005800d18d1002e0018019002e313c00385670022315c61480c1001626b200cc469002e313c0038567003231a4006802105b246ac7994021a0ba10f410c4017802e000c01284fd0ace00640c086bb0cd600344d681ad264a30a4005802114525632010c003135a001402580190bea066408c81c3001600847d240258ace008e2dd80048033000c4d685a51851005662b80118022005410d854b03f206045148005009602d44179012802b005c00a8019003f001403c85028033000c61480050b3e305c263941f0032318200ac003000a167c00d8c61283e005452e401b813a001200cc607001a444462e4015800a01e42ba8c170b3e4b4c3ec8227053900460018c28801f012c002400b800a012c30083670b4a27740788f32800b)) (q (ReplayFast.packedGroup 3 0x3c00c84c71a4200846c880e5003e0a7c231806104363bea004c035004600140ad804b0b3e000c0008011000e003c0f683470f2a2094004800d0d5e00642ab81d3003602643f183ff03f2086c266877502560af41618a1d0c6e10e4ae19130801b001c0088003004600140ad8035000200242cf801d2c1211bc0808109001a590c002859f059a007c02e400d87764ca45f64009800a167c0f680090d5e12ec2ab87e30eea0b0c0808246801300142cf801d2d725822001c03500120054003815b0006008c00080050096074c003815b0b3e003c4dc801701fa007c006400383da1a94002859f0032000c16f80c7001a) (ReplayFast.packedGroup 2 0x100820012000c03500021a940c5801b164d00060018007001200040848a0c800300240008003001e001c005945d0019002e00f8d21076a002c373400d800a056c0258003016a07e410d90130b4a2832000c023000a056c02580030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40360 : (runProg 6 (evenMask 217) (s40360,get4 s40360 0) p40360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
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
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h28 h30 h56 h64 h76 h84 h90 h91 h93 h94 h98 h100 h107 h110 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40360 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,Z7483,(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4883 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2032,(R (R Z5359 u90 90) u100 100),Z2032,Z2032⟩,⟨(R u126 Z2816 126),(R Z5958 u4 4),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z285,(R Z4182 u84 84),Z7821,Z285⟩,⟨(R u7 Z1146 7),(R Z5001 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2259,Z5626,Z2259,Z2259⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6746 u4 4),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z440,Z4575,Z440,Z440⟩,⟨(R u93 Z1583 93),(R (R Z5082 u84 84) u90 90),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2461,(R Z5723 u107 107),Z2461,Z2461⟩,⟨Z3341,(R Z6838 u4 4),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4761 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1814 u100 100),(R Z5238 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2646,(R Z5795 u107 107),Z2646,Z2646⟩,⟨Z3615,Z7016,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,Z7561,(R u65 Z29 65)⟩,⟨(R (R Z991 u4 4) u28 28),(R Z4904 u84 84),(R (R Z991 u4 4) u28 28),(R (R Z991 u4 4) u28 28)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5375 u90 90),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R Z2873 u120 120),Z6162,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4243 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1196,(R (R Z5018 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2319,(R (R Z5654 u100 100) u107 107),Z2319,Z2319⟩,⟨Z3121,(R Z6773 u4 4),Z3121,Z3121⟩⟩,⟨⟨Z493,(R Z4619 u107 107),Z493,Z493⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5144 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2498,(R (R Z5740 u56 56) u120 120),Z2498,Z2498⟩,⟨Z3425,(R Z6867 u4 4),Z3425,Z3425⟩⟩,⟨⟨Z758,(R (R Z4788 u76 76) u90 90),Z758,Z758⟩,⟨Z1903,Z5266,Z1903,Z1903⟩,⟨Z2668,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2668,Z2668⟩,⟨Z3675,Z7075,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4002 u76 76) u100 100),(R Z7646 u28 28),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1077,(R Z4928 u107 107),Z1077,Z1077⟩,⟨(R Z2161 u34 34),(R Z5392 u90 90),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u57 Z2946 57),Z6695,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4434 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1312 u28 28),Z5037,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2360 62),(R (R Z5679 u100 100) u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3233 u64 64),(R Z6794 u4 4),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z620 u29 29),Z4670,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5163 u84 84) u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u121 Z2544 121),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4839 u76 76) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u98 Z1951 98),(R Z5284 u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5835 u56 56) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3737,Z7154,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4095,(R Z7735 u28 28),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1109,(R (R (R Z4949 u56 56) u90 90) u120 120),Z1109,Z1109⟩,⟨Z2243,(R (R (R Z5412 u56 56) u90 90) u120 120),Z2243,Z2243⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6728 u4 4),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5061 u84 84) u100 100),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2426,(R Z5704 u100 100),Z2426,Z2426⟩,⟨(R u126 Z3293 126),(R Z6814 u4 4),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4735 u76 76) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R u98 Z1759 98) u100 100),(R (R (R Z5191 u56 56) u84 84) u120 120),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨(R u98 Z2602 98),(R (R Z5776 u56 56) u120 120),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3534,Z6969,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z856 65),(R Z4863 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2764,Z5856,Z2764,Z2764⟩,⟨Z3782,(R Z7358 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R Z7502 u28 28),(R u1 Z16 1)⟩,⟨Z940,(R Z4888 u76 76),Z940,Z940⟩,⟨Z2045,(R Z5363 u90 90),Z2045,Z2045⟩,⟨Z2836,(R Z6002 u4 4),Z2836,Z2836⟩⟩,⟨⟨Z290,(R Z4206 u100 100),Z7828,Z290⟩,⟨(R u71 Z1161 71),Z5005,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2280,(R (R Z5635 u56 56) u120 120),Z2280,Z2280⟩,⟨Z3103,(R Z6751 u4 4),Z3103,Z3103⟩⟩,⟨⟨Z456,(R Z4590 u107 107),Z456,Z456⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5117 u84 84),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R Z2475 u64 64),Z5727,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3378,(R (R Z6843 u4 4) u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4768 u76 76) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1824,(R (R Z5244 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2652,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2652,Z2652⟩,⟨Z3619,Z7023,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R Z7578 u28 28),(R u65 Z33 65)⟩,⟨(R Z1044 u29 29),(R Z4911 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2095 57),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2933 57),Z6359,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4278 u90 90) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R Z5022 u107 107),Z1210,Z1210⟩,⟨Z2334,(R Z5664 u100 100),Z2334,Z2334⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6779 u4 4),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4637 u56 56) u120 120),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1640,(R Z5149 u84 84),Z1640,Z1640⟩,⟨(R Z2502 u110 110),Z5745,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3434,(R Z6874 u4 4),Z3434,Z3434⟩⟩,⟨⟨Z774,(R (R Z4793 u76 76) u90 90),Z774,Z774⟩,⟨Z1914,Z5270,Z1914,Z1914⟩,⟨Z2675,(R (R Z5820 u56 56) u120 120),Z2675,Z2675⟩,⟨Z3696,Z7081,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R Z4026 u76 76),(R Z7650 u28 28),Z88⟩,⟨Z1089,Z4932,Z1089,Z1089⟩,⟨(R u98 Z2171 98),(R Z5396 u90 90),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 Z2951 121),(R Z6715 u4 4),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4458 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1374 91),Z5042,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u62 Z2367 62),(R Z5686 u100 100),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3244,(R Z6799 u4 4),Z3244,Z3244⟩⟩,⟨⟨Z632,(R (R Z4683 u56 56) u120 120),Z632,Z632⟩,⟨(R u65 Z1698 65),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2551 121),Z5762,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3501,Z6931,Z3501,Z3501⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4845 u76 76) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1960,(R (R Z5289 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2740,(R (R Z5840 u56 56) u120 120),Z2740,Z2740⟩,⟨Z3756,Z7169,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4123 u84 84),(R Z7750 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z4985,Z1118,Z1118⟩,⟨Z2247,(R (R (R Z5416 u56 56) u90 90) u120 120),Z2247,Z2247⟩,⟨(R u57 Z3021 57),(R Z6732 u4 4),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4519 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5066 u84 84),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2435,(R Z5708 u107 107),Z2435,Z2435⟩,⟨(R u126 Z3306 126),(R (R Z6819 u4 4) u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z679,(R (R Z4742 u76 76) u107 107),Z679,Z679⟩,⟨(R u98 Z1763 98),(R Z5197 u90 90),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2619,Z5781,Z2619,Z2619⟩,⟨Z3550,Z6976,Z3550,Z3550⟩⟩,⟨⟨Z875,(R Z4867 u76 76),Z875,Z875⟩,⟨(R u71 Z2007 71),Z5309,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2770 u125 125),(R (R Z5860 u56 56) u120 120),(R Z2770 u125 125),(R Z2770 u125 125)⟩,⟨Z3803,Z7428,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7515,(R u65 Z20 65)⟩,⟨Z956,(R Z4893 u76 76),Z956,Z956⟩,⟨(R Z2055 u56 56),(R Z5367 u90 90),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2862,Z6059,Z2862,Z2862⟩⟩,⟨⟨Z294,Z4215,Z7832,Z294⟩,⟨(R u71 Z1169 71),Z5010,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5642,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3107,(R Z6759 u4 4),Z3107,Z3107⟩⟩,⟨⟨Z473,(R Z4599 u107 107),Z473,Z473⟩,⟨(R u93 Z1595 93),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2480 u64 64),Z5731,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3386,(R (R Z6847 u4 4) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z739 71),(R Z4774 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1844 u4 4) u34 34),(R (R (R Z5255 u56 56) u100 100) u120 120),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨Z2659,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2659,Z2659⟩,⟨Z3647,Z7032,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3903 u84 84),(R Z7596 u28 28),(R u1 Z41 1)⟩,⟨(R u93 Z1054 93),(R Z4917 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2126 121),(R (R Z5383 u90 90) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2938 57),Z6395,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4286 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5028 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5671 u100 100),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6786 u4 4),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z550,Z4646,Z550,Z550⟩,⟨Z1650,(R Z5153 u84 84),Z1650,Z1650⟩,⟨Z2507,(R (R Z5750 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3446,(R Z6879 u4 4),Z3446,Z3446⟩⟩,⟨⟨Z782,(R (R Z4798 u76 76) u90 90),Z782,Z782⟩,⟨Z1922,(R (R Z5274 u56 56) u120 120),Z1922,Z1922⟩,⟨Z2682,Z5824,Z2682,Z2682⟩,⟨Z3712,Z7124,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4040 u56 56) u76 76) u120 120),(R Z7693 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4939 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2196,(R Z5401 u90 90),Z2196,Z2196⟩,⟨(R u121 Z2961 121),(R Z6719 u4 4),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4478 u100 100) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1384 91),(R (R Z5048 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,(R Z5691 u100 100),Z2404,Z2404⟩,⟨Z3256,(R Z6803 u4 4),Z3256,Z3256⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4710 u56 56) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1704 65),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2582,Z5766,Z2582,Z2582⟩,⟨Z3512,Z6944,Z3512,Z3512⟩⟩,⟨⟨(R u1 Z823 1),(R Z4849 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1969 98),Z5294,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z2745,Z5846,Z2745,Z2745⟩,⟨Z3760,Z7245,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4151 u84 84),(R Z7758 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),Z4990,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2251,Z5604,Z2251,Z2251⟩,⟨(R u121 Z3045 121),(R Z6737 u4 4),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4531,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1562,(R Z5072 u84 84),Z1562,Z1562⟩,⟨(R Z2448 u107 107),Z5712,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3321,(R (R Z6829 u4 4) u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z700 u110 110),(R Z4747 u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1770,(R Z5201 u90 90),Z1770,Z1770⟩,⟨Z2632,(R (R Z5786 u56 56) u120 120),Z2632,Z2632⟩,⟨Z3568,Z6986,Z3568,Z3568⟩⟩,⟨⟨Z887,(R (R Z4872 u76 76) u107 107),Z887,Z887⟩,⟨(R u71 Z2016 71),(R Z5341 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2781 62),(R (R Z5867 u56 56) u120 120),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3809,(R Z7447 u28 28),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R Z7529 u28 28),(R u65 Z25 65)⟩,⟨Z971,(R Z4900 u76 76),Z971,Z971⟩,⟨(R Z2078 u100 100),(R Z5371 u90 90),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2866,Z6146,Z2866,Z2866⟩⟩,⟨⟨Z298,Z4226,Z7849,Z298⟩,⟨(R u71 Z1175 71),Z5014,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2300,(R (R Z5650 u56 56) u120 120),Z2300,Z2300⟩,⟨Z3117,(R Z6763 u4 4),Z3117,Z3117⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4611 u56 56) u107 107) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1614,(R Z5138 u84 84),Z1614,Z1614⟩,⟨Z2488,Z5736,Z2488,Z2488⟩,⟨Z3413,(R Z6863 u4 4),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1894,Z5261,Z1894,Z1894⟩,⟨Z2663,(R (R (R Z5811 u56 56) u107 107) u120 120),Z2663,Z2663⟩,⟨Z3658,Z7048,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3963 u56 56) u120 120),Z7626,(R u65 Z64 65)⟩,⟨(R u93 Z1064 93),Z4924,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2149,(R (R Z5388 u90 90) u107 107),Z2149,Z2149⟩,⟨(R u57 Z2942 57),(R Z6562 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R (R Z5033 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2351 62),(R (R Z5675 u100 100) u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z6790 u4 4),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4654,(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R Z1655 u94 94),(R (R Z5157 u84 84) u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2535 121),(R Z5754 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3455,(R Z6891 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z799,(R Z4833 u76 76),Z799,Z799⟩,⟨Z1928,(R Z5279 u107 107),Z1928,Z1928⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z5829 u56 56) u120 120),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3719,(R Z7133 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4079,Z7700,(R (R Z188 u76 76) u84 84)⟩,⟨Z1103,(R Z4944 u90 90),Z1103,Z1103⟩,⟨Z2209,(R Z5406 u90 90),Z2209,Z2209⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6724 u4 4),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4498 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5055 u56 56) u120 120),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2413,(R Z5697 u100 100),Z2413,Z2413⟩,⟨(R Z3260 u125 125),(R Z6807 u4 4),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z654,(R (R Z4724 u56 56) u120 120),Z654,Z654⟩,⟨(R u98 Z1755 98),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u98 Z2589 98),(R (R Z5771 u56 56) u120 120),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3528,Z6957,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4859 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z5299,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2755,(R (R Z5850 u56 56) u120 120),Z2755,Z2755⟩,⟨Z3775,Z7305,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z268,(R Z4163 u84 84),(R Z7765 u28 28),Z268⟩,⟨(R u7 Z1135 7),(R Z4995 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2255,Z5613,Z2255,Z2255⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6742 u4 4),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4551,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R Z5078 u84 84) u90 90),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R Z2452 u107 107),Z5716,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3328,(R Z6834 u4 4),Z3328,Z3328⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4751 u76 76) u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1787,(R Z5207 u90 90),Z1787,Z1787⟩,⟨Z2640,(R Z5790 u107 107),Z2640,Z2640⟩,⟨Z3610,(R Z6997 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4876 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R (R Z5352 u90 90) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2803 126),Z5871,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3830,Z7473,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3859,Z7484,(R u1 Z12 1)⟩,⟨Z917,(R Z4884 u76 76),Z917,Z917⟩,⟨Z2035,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z2035,Z2035⟩,⟨(R u126 Z2818 126),(R Z5959 u4 4),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z287,(R Z4186 u84 84),Z7822,Z287⟩,⟨(R u7 Z1148 7),Z5002,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2260,(R (R Z5629 u56 56) u120 120),Z2260,Z2260⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6747 u4 4),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4578 u56 56) u120 120),Z446,Z446⟩,⟨(R u91 Z1586 91),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2463,(R Z5724 u107 107),Z2463,Z2463⟩,⟨Z3372,(R (R Z6839 u4 4) u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4762 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5240,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2647,(R Z5796 u107 107),Z2647,Z2647⟩,⟨Z3616,Z7020,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7562,(R u65 Z30 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4905 u84 84) u90 90),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z2083,(R Z5376 u90 90),Z2083,Z2083⟩,⟨(R Z2874 u120 120),Z6166,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4266 u90 90) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,Z5019,Z1203,Z1203⟩,⟨Z2320,(R Z5656 u100 100),Z2320,Z2320⟩,⟨Z3123,(R Z6774 u4 4),Z3123,Z3123⟩⟩,⟨⟨Z500,Z4623,Z500,Z500⟩,⟨Z1637,(R (R (R Z5145 u56 56) u84 84) u120 120),Z1637,Z1637⟩,⟨Z2499,Z5741,Z2499,Z2499⟩,⟨Z3427,(R Z6868 u4 4),Z3427,Z3427⟩⟩,⟨⟨Z770,(R (R (R Z4790 u76 76) u90 90) u107 107),Z770,Z770⟩,⟨Z1905,Z5267,Z1905,Z1905⟩,⟨Z2669,(R Z5816 u107 107),Z2669,Z2669⟩,⟨Z3677,Z7077,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4007 u76 76),(R Z7647 u28 28),(R u65 Z69 65)⟩,⟨Z1079,Z4929,Z1079,Z1079⟩,⟨(R Z2162 u34 34),(R Z5393 u90 90),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u57 Z2947 57),Z6702,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z334,Z4442,Z334,Z334⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5039 u56 56) u120 120),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z5680 u100 100),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3234 u64 64),(R Z6795 u4 4),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4671,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5165 u84 84),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u121 Z2547 121),(R Z5759 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,(R Z6922 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1954,Z5286,Z1954,Z1954⟩,⟨Z2719,(R (R Z5836 u56 56) u120 120),Z2719,Z2719⟩,⟨Z3738,Z7156,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z194,Z4099,(R Z7736 u28 28),Z194⟩,⟨Z1112,(R Z4950 u90 90),Z1112,Z1112⟩,⟨Z2244,(R Z5413 u90 90),Z2244,Z2244⟩,⟨Z3018,(R Z6729 u4 4),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z370 71),(R Z4506 u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1487 93),(R Z5062 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2429,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2429,Z2429⟩,⟨(R u126 Z3294 126),(R Z6816 u4 4),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4739 u76 76) u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R (R u98 Z1760 98) u100 100),(R Z5192 u84 84),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨(R u98 Z2605 98),Z5778,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3545,Z6970,Z3545,Z3545⟩⟩,⟨⟨(R Z859 u89 89),(R Z4864 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u7 Z1995 7),Z5306,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2766 u125 125),(R (R Z5857 u56 56) u120 120),(R Z2766 u125 125),(R Z2766 u125 125)⟩,⟨Z3783,Z7407,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3863,Z7508,(R u1 Z17 1)⟩,⟨(R Z942 u27 27),(R Z4889 u76 76),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z2048,(R (R Z5364 u90 90) u107 107),Z2048,Z2048⟩,⟨Z2839,(R Z6010 u4 4),Z2839,Z2839⟩⟩,⟨⟨Z291,(R Z4207 u100 100),Z7829,Z291⟩,⟨(R u71 Z1163 71),Z5006,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5637,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3104,(R Z6753 u4 4),Z3104,Z3104⟩⟩,⟨⟨Z457,(R Z4594 u107 107),Z457,Z457⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5119 u84 84),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R Z2477 u64 64),Z5728,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3382,(R (R Z6844 u4 4) u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R Z4771 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1826,(R Z5248 u100 100),Z1826,Z1826⟩,⟨Z2655,(R Z5800 u107 107),Z2655,Z2655⟩,⟨Z3620,Z7024,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R Z7590 u28 28),(R u65 Z34 65)⟩,⟨Z1050,(R Z4914 u84 84),Z1050,Z1050⟩,⟨(R u121 Z2115 121),(R Z5380 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2934 57),Z6366,(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4279 u90 90) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5023 u107 107),Z1222,Z1222⟩,⟨Z2336,(R Z5665 u100 100),Z2336,Z2336⟩,⟨(R u62 Z3181 62),(R Z6780 u4 4),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4638 u56 56) u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1641,(R Z5150 u84 84),Z1641,Z1641⟩,⟨(R Z2503 u110 110),(R (R Z5747 u56 56) u120 120),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3437,(R Z6875 u4 4),Z3437,Z3437⟩⟩,⟨⟨Z776,(R (R Z4794 u76 76) u90 90),Z776,Z776⟩,⟨Z1919,Z5271,Z1919,Z1919⟩,⟨Z2676,Z5821,Z2676,Z2676⟩,⟨Z3707,(R Z7085 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4030 u76 76),Z7673,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1092,(R (R Z4934 u56 56) u120 120),Z1092,Z1092⟩,⟨(R u98 Z2177 98),(R Z5397 u90 90),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u121 Z2952 121),(R Z6716 u4 4),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4459 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1375 91),(R (R Z5044 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2368 62),(R Z5688 u100 100),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3245,(R Z6800 u4 4),Z3245,Z3245⟩⟩,⟨⟨(R u93 Z635 93),Z4686,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1700 65),(R Z5172 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z5763,Z2560,Z2560⟩,⟨Z3505,Z6934,Z3505,Z3505⟩⟩,⟨⟨Z811,(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),Z811,Z811⟩,⟨(R u98 Z1962 98),Z5290,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨Z2741,Z5842,Z2741,Z2741⟩,⟨Z3757,Z7170,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4127 u84 84) u90 90),(R Z7751 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1121,Z4986,Z1121,Z1121⟩,⟨Z2248,(R Z5417 u90 90),Z2248,Z2248⟩,⟨(R u57 Z3029 57),(R Z6733 u4 4),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4523,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R Z5067 u84 84),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2437,Z5709,Z2437,Z2437⟩,⟨(R Z3315 u120 120),(R Z6822 u4 4),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z680,(R Z4744 u76 76),Z680,Z680⟩,⟨(R (R u98 Z1764 98) u100 100),(R Z5198 u90 90),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2620,(R (R Z5783 u56 56) u120 120),Z2620,Z2620⟩,⟨Z3551,Z6978,Z3551,Z3551⟩⟩,⟨⟨Z877,(R (R Z4868 u76 76) u107 107),Z877,Z877⟩,⟨(R u71 Z2010 71),(R (R Z5310 u56 56) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2772,(R (R Z5861 u56 56) u120 120),Z2772,Z2772⟩,⟨Z3805,Z7432,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,Z7518,(R u65 Z21 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2058,(R Z5368 u90 90),Z2058,Z2058⟩,⟨Z2863,Z6083,Z2863,Z2863⟩⟩,⟨⟨Z295,(R Z4218 u107 107),Z7834,Z295⟩,⟨(R u71 Z1171 71),Z5011,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5643,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3114,(R Z6760 u4 4),Z3114,Z3114⟩⟩,⟨⟨Z484,(R Z4602 u107 107),Z484,Z484⟩,⟨(R u91 Z1597 91),(R (R Z5128 u84 84) u100 100),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2485,Z5732,Z2485,Z2485⟩,⟨Z3388,(R Z6849 u4 4),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4775 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,Z5258,Z1871,Z1871⟩,⟨Z2660,(R Z5806 u107 107),Z2660,Z2660⟩,⟨Z3649,Z7034,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3923,Z7613,(R u1 Z43 1)⟩,⟨Z1056,(R (R (R Z4918 u56 56) u84 84) u120 120),Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R (R Z5384 u90 90) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),Z6398,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4288 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1232 u120 120),Z5029,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5672 u100 100) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R u126 Z3200 126),(R Z6787 u4 4),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z553,Z4647,Z553,Z553⟩,⟨Z1651,(R (R (R Z5154 u56 56) u84 84) u120 120),Z1651,Z1651⟩,⟨(R u57 Z2509 57),(R (R Z5751 u56 56) u120 120),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3451,(R Z6880 u4 4),Z3451,Z3451⟩⟩,⟨⟨Z787,(R Z4828 u76 76),Z787,Z787⟩,⟨Z1923,Z5275,Z1923,Z1923⟩,⟨Z2686,(R (R Z5825 u56 56) u120 120),Z2686,Z2686⟩,⟨Z3713,Z7126,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4042 u76 76),(R Z7695 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z4940 u90 90) u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2198,(R Z5402 u90 90),Z2198,Z2198⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z6720 u4 4),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4483 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1386 91),(R (R Z5051 u56 56) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2407,(R Z5692 u100 100),Z2407,Z2407⟩,⟨Z3257,(R Z6804 u4 4),Z3257,Z3257⟩⟩,⟨⟨Z647,(R (R Z4711 u56 56) u120 120),Z647,Z647⟩,⟨(R u98 Z1743 98),(R Z5181 u84 84),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2584 u34 34),Z5767,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3515,Z6947,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z825 1),(R Z4855 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1974 u110 110),(R (R Z5295 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2746,(R (R Z5847 u56 56) u120 120),Z2746,Z2746⟩,⟨Z3762,(R Z7253 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4154 u84 84) u107 107),(R Z7762 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),(R Z4991 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2252,(R (R Z5605 u56 56) u120 120),Z2252,Z2252⟩,⟨(R u121 Z3046 121),(R (R Z6738 u4 4) u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4539,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1563,(R (R Z5075 u84 84) u90 90),Z1563,Z1563⟩,⟨(R Z2449 u107 107),Z5713,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3322,(R Z6830 u4 4),Z3322,Z3322⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1771,(R Z5204 u90 90),Z1771,Z1771⟩,⟨Z2633,(R (R Z5787 u56 56) u120 120),Z2633,Z2633⟩,⟨Z3569,Z6988,Z3569,Z3569⟩⟩,⟨⟨Z897,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z5346 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2789 62),Z5868,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3820,(R Z7450 u28 28),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,Z7550,(R u65 Z26 65)⟩,⟨Z974,(R (R (R Z4901 u56 56) u76 76) u120 120),Z974,Z974⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5372 u90 90),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z2868,Z6150,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z302 7),Z4227,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1182,Z5015,Z1182,Z1182⟩,⟨Z2310,(R (R Z5651 u56 56) u120 120),Z2310,Z2310⟩,⟨Z3118,(R Z6764 u4 4),Z3118,Z3118⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4612 u56 56) u107 107) u120 120),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5141 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z5737,Z2489,Z2489⟩,⟨Z3415,(R Z6864 u4 4),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R Z4782 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1899,Z5262,Z1899,Z1899⟩,⟨Z2664,(R Z5812 u107 107),Z2664,Z2664⟩,⟨Z3663,Z7052,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z3978 u76 76) u84 84),Z7630,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u93 Z1067 93),(R Z4925 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z2157 u34 34),(R (R Z5389 u90 90) u107 107),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u57 Z2943 57),Z6594,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),Z5034,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2354 62),(R (R Z5676 u100 100) u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3211,(R Z6791 u4 4),Z3211,Z3211⟩⟩,⟨⟨(R (R Z571 u4 4) u28 28),(R (R Z4662 u56 56) u120 120),(R (R Z571 u4 4) u28 28),(R (R Z571 u4 4) u28 28)⟩,⟨(R Z1656 u94 94),(R (R Z5158 u84 84) u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2538 121),(R Z5755 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3456,Z6905,Z3456,Z3456⟩⟩,⟨⟨Z800,(R Z4834 u76 76),Z800,Z800⟩,⟨(R Z1945 u34 34),(R Z5281 u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5832 u56 56) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3722,(R Z7135 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4083,Z7702,(R (R Z189 u76 76) u100 100)⟩,⟨Z1105,(R Z4945 u90 90),Z1105,Z1105⟩,⟨Z2210,(R Z5407 u90 90),Z2210,Z2210⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6725 u4 4),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4501 u56 56) u100 100) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5056,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2415,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2415,Z2415⟩,⟨(R Z3261 u125 125),(R (R Z6808 u4 4) u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z657,(R (R Z4727 u56 56) u120 120),Z657,Z657⟩,⟨(R u98 Z1756 98),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u98 Z2596 98),Z5772,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3530,Z6959,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z847 65),(R Z4860 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2757,(R (R Z5851 u56 56) u120 120),Z2757,Z2757⟩,⟨Z3776,Z7326,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z269,(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7768 u28 28),Z269⟩,⟨(R u7 Z1137 7),(R Z4996 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R (R Z5614 u56 56) u120 120),Z2256,Z2256⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6743 u4 4),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4559,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2453 u107 107),(R Z5718 u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3331,(R Z6835 u4 4),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z5235 u100 100),Z1788,Z1788⟩,⟨Z2642,(R Z5792 u107 107),Z2642,Z2642⟩,⟨Z3611,(R Z6998 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z4880 u56 56) u76 76) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),(R (R Z5353 u90 90) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2806 126),(R (R Z5872 u56 56) u120 120),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3833,Z7474,Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3860,Z7486,(R u1 Z13 1)⟩,⟨Z921,(R (R (R Z4886 u56 56) u76 76) u120 120),Z921,Z921⟩,⟨Z2041,(R (R Z5361 u90 90) u100 100),Z2041,Z2041⟩,⟨(R Z2821 u120 120),(R Z5962 u4 4),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z288,(R Z4187 u84 84),Z7825,Z288⟩,⟨(R u7 Z1149 7),(R Z5003 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,Z5632,Z2261,Z2261⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6749 u4 4),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4579 u56 56) u120 120),Z452,Z452⟩,⟨Z1588,(R (R Z5086 u84 84) u90 90),Z1588,Z1588⟩,⟨Z2467,Z5725,Z2467,Z2467⟩,⟨Z3373,(R (R Z6841 u4 4) u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u107 107),Z5241,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2648,(R Z5797 u107 107),Z2648,Z2648⟩,⟨Z3617,Z7021,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7564,(R u65 Z31 65)⟩,⟨(R (R Z996 u4 4) u28 28),(R Z4908 u84 84),(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R u57 Z2086 57),(R Z5377 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2875 u120 120),Z6335,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4271 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),Z5020,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2321,(R Z5657 u100 100),Z2321,Z2321⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6775 u4 4),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z514 u27 27),Z4627,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1638,(R Z5146 u84 84),Z1638,Z1638⟩,⟨Z2500,Z5742,Z2500,Z2500⟩,⟨Z3430,(R Z6870 u4 4),Z3430,Z3430⟩⟩,⟨⟨Z771,(R (R Z4791 u76 76) u90 90),Z771,Z771⟩,⟨Z1909,(R Z5268 u107 107),Z1909,Z1909⟩,⟨Z2670,Z5817,Z2670,Z2670⟩,⟨Z3689,Z7078,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4014 u76 76) u107 107),(R Z7648 u28 28),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1082,Z4930,Z1082,Z1082⟩,⟨(R u98 Z2164 98),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u57 Z2948 57),(R Z6713 u4 4),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4446,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1372 91),Z5040,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2364 62),(R Z5681 u100 100),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R Z3235 u64 64),(R (R Z6796 u4 4) u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4681 u56 56) u120 120),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5166 u84 84),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u121 Z2548 121),(R Z5760 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3495,Z6925,Z3495,Z3495⟩⟩,⟨⟨Z808,(R (R Z4841 u76 76) u100 100),Z808,Z808⟩,⟨(R u98 Z1956 98),Z5287,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2722,Z5837,Z2722,Z2722⟩,⟨Z3739,Z7159,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4111 u56 56) u120 120),(R Z7737 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R Z4951 u90 90),Z1114,Z1114⟩,⟨Z2245,(R Z5414 u90 90),Z2245,Z2245⟩,⟨(R u57 Z3019 57),(R Z6730 u4 4),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z386,Z4515,Z386,Z386⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5064 u84 84) u107 107),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2430,(R (R (R Z5706 u56 56) u100 100) u120 120),Z2430,Z2430⟩,⟨(R u126 Z3302 126),(R Z6817 u4 4),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4740 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z5195 u90 90),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2608,Z5779,Z2608,Z2608⟩,⟨Z3546,(R Z6972 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z864,(R (R (R Z4865 u56 56) u76 76) u120 120),Z864,Z864⟩,⟨(R u7 Z1996 7),(R (R Z5307 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2767 u125 125),Z5858,(R Z2767 u125 125),(R Z2767 u125 125)⟩,⟨Z3789,Z7409,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,Z7510,(R u1 Z18 1)⟩,⟨(R Z943 u27 27),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z2053 u56 56),(R Z5365 u90 90),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2840,(R Z6014 u4 4),Z2840,Z2840⟩⟩,⟨⟨Z292,Z4210,Z7830,Z292⟩,⟨(R u71 Z1165 71),Z5008,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5638,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3105,(R (R Z6754 u4 4) u28 28),Z3105,Z3105⟩⟩,⟨⟨Z459,(R Z4595 u107 107),Z459,Z459⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5120 u84 84),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R Z2478 u64 64),(R (R Z5729 u56 56) u120 120),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3384,(R (R Z6845 u4 4) u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4772 u76 76) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1835,(R (R Z5249 u100 100) u107 107),Z1835,Z1835⟩,⟨Z2657,(R Z5801 u107 107),Z2657,Z2657⟩,⟨Z3644,Z7025,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3886,(R Z7593 u28 28),Z35⟩,⟨(R u93 Z1051 93),(R Z4915 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2117 121),(R Z5381 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2935 57),Z6390,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4282 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2339,(R Z5666 u100 100),Z2339,Z2339⟩,⟨(R u62 Z3182 62),(R Z6782 u4 4),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4639 u56 56) u120 120),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1642,(R Z5151 u84 84),Z1642,Z1642⟩,⟨(R Z2504 u110 110),Z5748,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3439,(R Z6876 u4 4),Z3439,Z3439⟩⟩,⟨⟨Z777,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z777,Z777⟩,⟨Z1920,Z5272,Z1920,Z1920⟩,⟨Z2680,Z5822,Z2680,Z2680⟩,⟨Z3708,Z7093,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7690 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1095,Z4935,Z1095,Z1095⟩,⟨(R Z2185 u110 110),(R Z5399 u90 90),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z2955 121),(R Z6717 u4 4),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4467,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1376 91),Z5046,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2401,(R Z5689 u100 100),Z2401,Z2401⟩,⟨Z3247,(R Z6801 u4 4),Z3247,Z3247⟩⟩,⟨⟨(R u93 Z637 93),Z4691,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1701 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2573,Z5764,Z2573,Z2573⟩,⟨Z3509,(R Z6936 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4847 u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1963 98),Z5291,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2743,Z5843,Z2743,Z2743⟩,⟨Z3758,Z7213,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4138 u84 84),(R Z7752 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),Z4987,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2249,(R Z5594 u100 100),Z2249,Z2249⟩,⟨(R u57 Z3030 57),(R Z6734 u4 4),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4526,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R (R Z5070 u56 56) u84 84) u120 120),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2441,Z5710,Z2441,Z2441⟩,⟨Z3318,(R Z6824 u4 4),Z3318,Z3318⟩⟩,⟨⟨Z683,(R Z4745 u76 76),Z683,Z683⟩,⟨Z1765,(R (R Z5199 u90 90) u107 107),Z1765,Z1765⟩,⟨Z2623,Z5784,Z2623,Z2623⟩,⟨Z3564,Z6979,Z3564,Z3564⟩⟩,⟨⟨Z879,(R (R Z4869 u76 76) u107 107),Z879,Z879⟩,⟨(R u71 Z2012 71),(R (R Z5311 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2777 62),(R (R Z5863 u56 56) u120 120),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,Z7442,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z7520,(R u65 Z22 65)⟩,⟨(R u91 Z961 91),(R Z4897 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2071,(R Z5369 u90 90),Z2071,Z2071⟩,⟨Z2864,Z6114,Z2864,Z2864⟩⟩,⟨⟨Z296,(R Z4219 u107 107),Z7843,Z296⟩,⟨(R u71 Z1172 71),(R Z5012 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z5644 u56 56) u120 120),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3115,(R Z6761 u4 4),Z3115,Z3115⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4607 u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1598 91),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2486,Z5734,Z2486,Z2486⟩,⟨Z3390,(R Z6852 u4 4),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R Z4777 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1879,(R Z5259 u107 107),Z1879,Z1879⟩,⟨Z2661,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2661,Z2661⟩,⟨Z3653,Z7036,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3931,Z7614,(R u65 Z62 65)⟩,⟨(R u93 Z1058 93),(R Z4919 u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2131 u107 107),(R (R Z5386 u90 90) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z2940 57),Z6442,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4291 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5030,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5673 u100 100) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R u126 Z3201 126),(R Z6788 u4 4),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z559,Z4650,Z559,Z559⟩,⟨Z1652,(R Z5155 u84 84),Z1652,Z1652⟩,⟨(R u57 Z2512 57),Z5752,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3452,(R Z6881 u4 4),Z3452,Z3452⟩⟩,⟨⟨Z788,(R (R Z4829 u76 76) u107 107),Z788,Z788⟩,⟨Z1924,Z5276,Z1924,Z1924⟩,⟨Z2694,Z5827,Z2694,Z2694⟩,⟨Z3715,(R Z7130 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4047 u76 76),(R Z7696 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R Z4941 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2204,(R Z5404 u90 90),Z2204,Z2204⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6721 u4 4) u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4486 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5053,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2409,(R Z5694 u100 100),Z2409,Z2409⟩,⟨(R Z3258 u125 125),(R Z6805 u4 4),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z652,(R (R Z4722 u56 56) u120 120),Z652,Z652⟩,⟨(R u98 Z1744 98),(R Z5182 u84 84),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2585 u34 34),Z5768,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3524,Z6953,Z3524,Z3524⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),Z5297,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2749,Z5848,Z2749,Z2749⟩,⟨Z3763,(R Z7297 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z247,(R Z4159 u84 84),(R Z7763 u28 28),Z247⟩,⟨(R Z1128 u94 94),(R Z4992 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2253,Z5607,Z2253,Z2253⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6739 u4 4),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4542 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R (R Z5076 u84 84) u90 90) u100 100),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2450 u107 107),(R (R Z5714 u56 56) u120 120),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3326,(R Z6832 u4 4),Z3326,Z3326⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4749 u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1773,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1773,Z1773⟩,⟨Z2634,Z5788,Z2634,Z2634⟩,⟨Z3570,Z6989,Z3570,Z3570⟩⟩,⟨⟨Z909,(R (R Z4874 u76 76) u107 107),Z909,Z909⟩,⟨(R u71 Z2019 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2790 62),(R (R Z5869 u56 56) u120 120),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3823,(R Z7451 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,Z7555,(R u65 Z27 65)⟩,⟨Z977,(R (R (R Z4902 u56 56) u76 76) u120 120),Z977,Z977⟩,⟨(R Z2080 u120 120),(R (R Z5373 u90 90) u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2869,Z6154,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z308 7),Z4231,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,Z5016,Z1184,Z1184⟩,⟨Z2316,Z5652,Z2316,Z2316⟩,⟨Z3119,(R (R Z6769 u4 4) u28 28),Z3119,Z3119⟩⟩,⟨⟨(R Z491 u90 90),(R Z4614 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5142 u84 84),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z5738,Z2490,Z2490⟩,⟨Z3422,(R Z6865 u4 4),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R Z4783 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1900,Z5264,Z1900,Z1900⟩,⟨Z2665,(R Z5813 u107 107),Z2665,Z2665⟩,⟨Z3670,(R Z7058 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3979 u76 76) u84 84),Z7639,(R u65 Z66 65)⟩,⟨Z1072,Z4926,Z1072,Z1072⟩,⟨Z2159,(R Z5390 u90 90),Z2159,Z2159⟩,⟨(R u57 Z2944 57),Z6669,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5035,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3231,(R Z6792 u4 4),Z3231,Z3231⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z4663 u56 56) u120 120),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R Z1658 u94 94),(R (R Z5159 u84 84) u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2541 121),(R Z5756 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3458,Z6911,Z3458,Z3458⟩⟩,⟨⟨Z804,(R (R (R Z4835 u56 56) u76 76) u120 120),Z804,Z804⟩,⟨(R Z1949 u34 34),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R (R Z2716 u84 84) u100 100),Z5833,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3733,Z7141,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4086 u107 107),Z7729,(R (R Z190 u84 84) u100 100)⟩,⟨Z1106,(R Z4946 u90 90),Z1106,Z1106⟩,⟨Z2212,(R (R (R Z5409 u56 56) u90 90) u120 120),Z2212,Z2212⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6726 u4 4),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5057 u84 84) u90 90),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2420,(R (R (R Z5702 u56 56) u100 100) u120 120),Z2420,Z2420⟩,⟨(R Z3263 u125 125),(R Z6811 u4 4),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z663,(R (R Z4733 u76 76) u84 84),Z663,Z663⟩,⟨(R u98 Z1757 98),(R Z5188 u84 84),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u98 Z2598 98),Z5773,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3531,Z6964,Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R Z4861 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z5301,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2758,Z5852,Z2758,Z2758⟩,⟨Z3778,Z7337,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z270,(R (R (R Z4179 u56 56) u84 84) u120 120),Z7818,Z270⟩,⟨(R u7 Z1139 7),(R Z4998 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,(R Z5617 u107 107),Z2257,Z2257⟩,⟨Z3071,(R Z6744 u4 4),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),Z4567,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1581 93),(R (R Z5080 u84 84) u90 90),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2454,(R Z5721 u107 107),Z2454,Z2454⟩,⟨Z3333,(R Z6836 u4 4),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4755 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1791,Z5236,Z1791,Z1791⟩,⟨Z2643,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2643,Z2643⟩,⟨Z3613,(R Z6999 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4881 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2024,(R (R (R Z5354 u90 90) u100 100) u107 107),Z2024,Z2024⟩,⟨(R u126 Z2807 126),Z5939,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3840,Z7477,Z3840,Z3840⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7491 u28 28),(R u1 Z14 1)⟩,⟨(R Z938 u27 27),(R Z4887 u76 76),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z2043,(R (R Z5362 u90 90) u100 100),Z2043,Z2043⟩,⟨Z2825,(R (R Z5990 u4 4) u28 28),Z2825,Z2825⟩⟩,⟨⟨Z289,(R Z4191 u90 90),Z7826,Z289⟩,⟨(R u71 Z1158 71),Z5004,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2262,Z5633,Z2262,Z2262⟩,⟨Z3102,(R Z6750 u4 4),Z3102,Z3102⟩⟩,⟨⟨Z453,Z4587,Z453,Z453⟩,⟨Z1589,(R (R Z5087 u84 84) u90 90),Z1589,Z1589⟩,⟨Z2469,Z5726,Z2469,Z2469⟩,⟨Z3375,(R (R Z6842 u4 4) u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4766 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,Z5243,Z1823,Z1823⟩,⟨Z2649,(R Z5798 u107 107),Z2649,Z2649⟩,⟨Z3618,Z7022,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7566,(R u65 Z32 65)⟩,⟨Z1023,(R Z4910 u84 84),Z1023,Z1023⟩,⟨(R u57 Z2089 57),(R Z5378 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2876 u120 120),Z6342,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4275 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1206 u56 56),(R Z5021 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2332,(R (R (R Z5660 u56 56) u100 100) u120 120),Z2332,Z2332⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6777 u4 4),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z515,Z4635,Z515,Z515⟩,⟨Z1639,(R (R Z5148 u84 84) u107 107),Z1639,Z1639⟩,⟨(R Z2501 u110 110),(R (R Z5744 u56 56) u120 120),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3433,(R Z6872 u4 4),Z3433,Z3433⟩⟩,⟨⟨Z772,(R (R Z4792 u76 76) u90 90),Z772,Z772⟩,⟨Z1911,Z5269,Z1911,Z1911⟩,⟨Z2674,Z5819,Z2674,Z2674⟩,⟨Z3691,Z7080,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4022 u76 76),(R Z7649 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1088,Z4931,Z1088,Z1088⟩,⟨Z2166,(R Z5395 u90 90),Z2166,Z2166⟩,⟨(R u121 Z2949 121),(R Z6714 u4 4),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4450,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1373 91),Z5041,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2365 62),(R (R (R Z5684 u56 56) u100 100) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3242,(R Z6797 u4 4),Z3242,Z3242⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4682 u56 56) u120 120),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5167 u84 84),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u121 Z2550 121),Z5761,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3500,Z6926,Z3500,Z3500⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4842 u76 76) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u98 Z1957 98),Z5288,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2735,Z5838,Z2735,Z2735⟩,⟨Z3754,Z7167,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4119,(R Z7749 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R Z4982 u107 107),Z1115,Z1115⟩,⟨Z2246,(R (R (R Z5415 u56 56) u90 90) u120 120),Z2246,Z2246⟩,⟨(R u57 Z3020 57),(R Z6731 u4 4),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z387,(R Z4518 u107 107),Z387,Z387⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5065 u84 84),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2431,(R Z5707 u100 100),Z2431,Z2431⟩,⟨(R u126 Z3303 126),(R Z6818 u4 4),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4741 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z5196 u90 90) u100 100),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2613,(R (R Z5780 u56 56) u120 120),Z2613,Z2613⟩,⟨Z3548,Z6975,Z3548,Z3548⟩⟩,⟨⟨Z873,(R Z4866 u76 76),Z873,Z873⟩,⟨(R u7 Z1997 7),Z5308,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2769 u125 125),Z5859,(R Z2769 u125 125),(R Z2769 u125 125)⟩,⟨Z3801,(R Z7424 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7512 u28 28),(R u65 Z19 65)⟩,⟨(R u91 Z954 91),(R Z4892 u76 76),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z2054 u56 56),(R Z5366 u90 90),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z2850 u56 56),(R Z6022 u4 4),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z293,Z4211,Z7831,Z293⟩,⟨(R u71 Z1167 71),(R (R Z5009 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5640 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3106,(R Z6757 u4 4),Z3106,Z3106⟩⟩,⟨⟨Z462,(R Z4598 u107 107),Z462,Z462⟩,⟨(R u93 Z1594 93),(R Z5121 u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2479 u64 64),Z5730,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3385,(R (R Z6846 u4 4) u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z736 71),(R Z4773 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1842 u4 4) u34 34),(R Z5254 u100 100),(R (R Z1842 u4 4) u34 34),(R (R Z1842 u4 4) u34 34)⟩,⟨Z2658,(R Z5803 u107 107),Z2658,Z2658⟩,⟨Z3645,Z7026,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3895 u76 76),(R Z7595 u28 28),(R u1 Z40 1)⟩,⟨Z1053,(R Z4916 u84 84),Z1053,Z1053⟩,⟨(R u121 Z2119 121),(R (R Z5382 u90 90) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2936 57),Z6394,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4283 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5027 u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R (R Z5669 u56 56) u100 100) u120 120),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R u62 Z3191 62),(R (R Z6783 u4 4) u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z547,(R (R Z4640 u56 56) u120 120),Z547,Z547⟩,⟨Z1649,(R Z5152 u84 84),Z1649,Z1649⟩,⟨(R Z2506 u110 110),Z5749,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3445,(R Z6878 u4 4),Z3445,Z3445⟩⟩,⟨⟨Z780,(R (R Z4797 u76 76) u90 90),Z780,Z780⟩,⟨Z1921,Z5273,Z1921,Z1921⟩,⟨Z2681,Z5823,Z2681,Z2681⟩,⟨Z3710,(R Z7118 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7691 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),Z4936,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2194,(R (R (R Z5400 u56 56) u90 90) u120 120),Z2194,Z2194⟩,⟨(R u121 Z2956 121),(R Z6718 u4 4),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4474 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1377 91),Z5047,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2402,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2402,Z2402⟩,⟨Z3254,(R Z6802 u4 4),Z3254,Z3254⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4699 u56 56) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1703 65),(R Z5176 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u34 34),(R (R Z5765 u56 56) u120 120),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3510,Z6940,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4848 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1966,Z5292,Z1966,Z1966⟩,⟨Z2744,(R (R Z5844 u56 56) u120 120),Z2744,Z2744⟩,⟨Z3759,Z7239,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4147 u84 84),(R Z7753 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),(R (R Z4988 u56 56) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2250,(R (R (R Z5595 u56 56) u100 100) u120 120),Z2250,Z2250⟩,⟨(R u57 Z3032 57),(R Z6735 u4 4),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4527,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z5071 u84 84),Z1553,Z1553⟩,⟨Z2443,Z5711,Z2443,Z2443⟩,⟨Z3319,(R Z6827 u4 4),Z3319,Z3319⟩⟩,⟨⟨Z689,(R Z4746 u76 76),Z689,Z689⟩,⟨Z1767,(R Z5200 u90 90),Z1767,Z1767⟩,⟨Z2629,Z5785,Z2629,Z2629⟩,⟨Z3566,Z6980,Z3566,Z3566⟩⟩,⟨⟨Z882,(R (R Z4870 u76 76) u107 107),Z882,Z882⟩,⟨(R u71 Z2013 71),Z5312,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 Z2780 62),(R (R Z5866 u56 56) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3808,(R Z7446 u28 28),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7527 u28 28),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R Z4898 u56 56) u76 76) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R (R Z5370 u56 56) u90 90) u120 120),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z2865,Z6134,Z2865,Z2865⟩⟩,⟨⟨Z297,Z4223,Z7848,Z297⟩,⟨(R u71 Z1174 71),Z5013,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R (R Z5647 u56 56) u120 120),Z2295,Z2295⟩,⟨Z3116,(R Z6762 u4 4),Z3116,Z3116⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1606,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z1606,Z1606⟩,⟨Z2487,(R (R Z5735 u56 56) u120 120),Z2487,Z2487⟩,⟨Z3412,(R Z6854 u4 4),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),(R Z4780 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1893,Z5260,Z1893,Z1893⟩,⟨Z2662,(R Z5810 u107 107),Z2662,Z2662⟩,⟨Z3656,Z7046,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3939 u107 107),Z7625,(R u65 Z63 65)⟩,⟨(R u93 Z1060 93),(R Z4921 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2136,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z2136,Z2136⟩,⟨(R u57 Z2941 57),Z6526,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4294 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5032,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2347 u125 125),(R (R Z5674 u100 100) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3204 126),(R Z6789 u4 4),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z569 u28 28),Z4651,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1654 u94 94),(R Z5156 u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2518 57),(R Z5753 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3454,(R Z6883 u4 4),Z3454,Z3454⟩⟩,⟨⟨Z798,(R Z4832 u76 76),Z798,Z798⟩,⟨Z1926,(R Z5277 u107 107),Z1926,Z1926⟩,⟨(R (R Z2713 u100 100) u120 120),Z5828,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3716,(R Z7132 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4055,Z7698,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1102 u30 30),(R Z4942 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2207,(R (R (R Z5405 u56 56) u90 90) u120 120),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6722 u4 4),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4494 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5054 u56 56) u120 120),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2411,(R (R (R Z5695 u56 56) u100 100) u120 120),Z2411,Z2411⟩,⟨(R Z3259 u125 125),(R Z6806 u4 4),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z653,(R (R Z4723 u56 56) u120 120),Z653,Z653⟩,⟨(R u98 Z1746 98),(R Z5183 u84 84),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2586 u34 34),Z5769,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3527,Z6955,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z840 65),(R Z4858 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z5298,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2751,Z5849,Z2751,Z2751⟩,⟨Z3764,Z7302,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z267,(R Z4162 u84 84),(R Z7764 u28 28),Z267⟩,⟨(R u7 Z1132 7),(R Z4994 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,(R Z5608 u107 107),Z2254,Z2254⟩,⟨(R u121 Z3055 121),(R Z6741 u4 4),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4543 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1575 u27 27) u29 29),(R (R Z5077 u84 84) u90 90),(R (R Z1575 u27 27) u29 29),(R (R Z1575 u27 27) u29 29)⟩,⟨Z2451,Z5715,Z2451,Z2451⟩,⟨Z3327,(R Z6833 u4 4),Z3327,Z3327⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4750 u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1779,(R Z5206 u90 90),Z1779,Z1779⟩,⟨Z2635,(R Z5789 u107 107),Z2635,Z2635⟩,⟨Z3609,Z6990,Z3609,Z3609⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4875 u76 76) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z5351 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2792 62),(R (R Z5870 u56 56) u120 120),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3824,Z7472,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,Z7559,(R u65 Z28 65)⟩,⟨Z983,(R Z4903 u76 76),Z983,Z983⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5374 u90 90),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R Z2872 u120 120),Z6158,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R u7 Z309 7),Z4238,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1193,Z5017,Z1193,Z1193⟩,⟨Z2318,(R Z5653 u100 100),Z2318,Z2318⟩,⟨Z3120,(R Z6772 u4 4),Z3120,Z3120⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4618 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5143 u84 84),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2497,Z5739,Z2497,Z2497⟩,⟨Z3424,(R Z6866 u4 4),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,(R (R Z5265 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2666,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2666,Z2666⟩,⟨Z3672,(R Z7072 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3982 u76 76),Z7641,(R u65 Z67 65)⟩,⟨Z1076,Z4927,Z1076,Z1076⟩,⟨(R Z2160 u34 34),(R Z5391 u90 90),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u57 Z2945 57),Z6694,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4422 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5036,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),(R (R Z5678 u100 100) u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R Z3232 u64 64),(R Z6793 u4 4),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z599,Z4666,Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),(R Z5757 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3469,Z6919,Z3469,Z3469⟩⟩,⟨⟨(R Z805 u76 76),(R Z4837 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1950 u34 34),(R Z5283 u107 107),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z5834,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3735,Z7144,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4091,Z7730,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1108,(R Z4947 u90 90),Z1108,Z1108⟩,⟨Z2242,(R Z5410 u90 90),Z2242,Z2242⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6727 u4 4),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4503 u56 56) u100 100) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1427 91),(R Z5060 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2423,(R Z5703 u100 100),Z2423,Z2423⟩,⟨(R u126 Z3291 126),(R Z6813 u4 4),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4734 u76 76),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u98 Z1758 98),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2599,Z5775,Z2599,Z2599⟩,⟨Z3533,Z6965,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z853 65),(R Z4862 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1992 7),Z5302,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2761,(R (R Z5854 u56 56) u120 120),Z2761,Z2761⟩,⟨Z3780,(R Z7356 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z284,(R (R (R Z4180 u56 56) u84 84) u120 120),Z7820,Z284⟩,⟨(R u7 Z1141 7),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2258,Z2258⟩,⟨(R Z3092 u64 64),(R Z6745 u4 4),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4570,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1582 93),(R (R Z5081 u84 84) u90 90),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2455,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2455,Z2455⟩,⟨Z3337,(R Z6837 u4 4),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4758 u76 76) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5237,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2645,(R Z5794 u107 107),Z2645,Z2645⟩,⟨Z3614,Z7003,Z3614,Z3614⟩⟩,⟨⟨(R Z915 u90 90),(R Z4882 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2030,(R (R Z5355 u90 90) u100 100),Z2030,Z2030⟩,⟨(R u126 Z2815 126),(R Z5957 u4 4),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,Z7480,Z3854,Z3854⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40360 ok40360)
