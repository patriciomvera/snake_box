import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s33223 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162479) (lf 7969849215037097885734) (lf 90117)) (node (lf 29139809902627) (lf 123151745499176) (lf 29139809902627) (lf 29139809902627)) (node (lf 1035941177349128326) (lf 136347495776342) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16644907236) (lf 8560036924712169029644) (lf 16644907236) (lf 16644907236))) (node (node (lf 614411) (lf 136348502523944) (lf 8560262132181328658494) (lf 614411)) (node (lf 11068532857727317475340) (lf 1116994970222805044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972619) (lf 1103509463463952426) (lf 14966972619) (lf 14966972619)) (node (lf 136904835801273) (lf 7453277320681902964756) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 936845489248239752) (lf 1138774) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 3557187619) (lf 102261695627322) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769417) (lf 7969687068957837836296) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 7969885235038023893014) (lf 3260687) (lf 3260687))) (node (node (lf 711654513434574986) (lf 918820093004709916) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575583) (lf 16643981384) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 8781541966586139164680) (lf 1859683) (lf 1859683)) (node (lf 3162431) (lf 936853181466918944) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1204359) (lf 3539321) (lf 7969786166841337839658) (lf 1204359)) (node (lf 1368103) (lf 1116987273641361452) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593320968) (lf 136354475212896) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 15906676909) (lf 7453376395475658784780) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552966797) (lf 123154631229492) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 112157300195380) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329751244) (lf 5460866824533992112136) (lf 123159329751244) (lf 123159329751244)) (node (lf 2007277) (lf 8560199058696801173524) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 868363) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 112163071557696) (lf 12416508055) (lf 12416508055)) (node (lf 6510321755) (lf 6493992579054663139336) (lf 6510321755) (lf 6510321755)) (node (lf 3244315) (lf 828753601236353050) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 85769021243420) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691421881) (lf 112157300310092) (lf 106115691421881) (lf 106115691421881)) (node (lf 15638241507) (lf 6272559594774731063308) (lf 15638241507) (lf 15638241507)) (node (lf 3457353) (lf 7010510435711887654948) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 1105931) (lf 7674737344151785357360) (lf 2483200005)) (node (lf 57727112241161) (lf 8265060173910305767468) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1103509461182251016) (lf 59928551710733) (lf 59928551710733)) (node (lf 974931) (lf 8559964871516177481748) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 116557292929096) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 136347495612468) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076821) (lf 5682263782215928414216) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105569) (lf 855766396733489174) (lf 2105569) (lf 2105569))) (node (node (lf 10256777031044682629126) (lf 7527046286976412385308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957909034) (lf 954875276826345544) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 7969741112153366380552) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 8560262112390119358490) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 4832264232) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 1035944469373567060) (lf 1728707) (lf 1728707)) (node (lf 128108608643239) (lf 7969669056758351577100) (lf 128108608643239) (lf 128108608643239)) (node (lf 3490133) (lf 855785095276511268) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1122439) (lf 102263909990440) (lf 999907981276201030) (lf 1122439)) (node (lf 102816082649251) (lf 94565114265644) (lf 102816082649251) (lf 102816082649251)) (node (lf 1695823) (lf 1103490770423824406) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 972858889278324756) (lf 991349) (lf 991349))) (node (node (lf 1140957193) (lf 13691314252) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 105565599039546) (lf 35737416605713) (lf 35737416605713)) (node (lf 47834326425623) (lf 6124994647185017716744) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 828755799991205910) (lf 3514795) (lf 3514795))) (node (node (lf 118757323341960) (lf 8264979100320919928860) (lf 118757323341960) (lf 118757323341960)) (node (lf 12953559227) (lf 704584) (lf 12953559227) (lf 12953559227)) (node (lf 12986944728738600517712) (lf 891813890416492552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178801) (lf 1044926379994693664) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 5771952168) (lf 2617548835) (lf 2617548835)) (node (lf 125358017364100) (lf 1117009263874359380) (lf 125358017364100) (lf 125358017364100)) (node (lf 57731273498665) (lf 891789696731185164) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440993) (lf 828755801064947750) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3342703) (lf 8191246172719034187814) (lf 155659)) (node (lf 29139809902597) (lf 15033172008) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933703852103) (lf 15033172058) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 7305703363693911605260) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1663115) (lf 1008900883591462956) (lf 8781587036667273412678) (lf 1663115)) (node (lf 97318390292621) (lf 12885426228) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 1103492971191943216) (lf 16040845519) (lf 16040845519)) (node (lf 1121530463204868280) (lf 936849887495585812) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3422724115) (lf 123154631229530) (lf 3422724115) (lf 3422724115)) (node (lf 1466515) (lf 12482986042) (lf 1466515) (lf 1466515)) (node (lf 16711885013) (lf 792708304429383688) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 7969930271034297679894) (lf 3195157) (lf 3195157))) (node (node (lf 1286173) (lf 954848888949997596) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 116561923440716) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 7969930263337716285448) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 936857579513495584) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3391869) (lf 7453340383171314171946) (lf 1335435)) (node (lf 10847144907794660253702) (lf 864785693569187884) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291179273090748661770) (lf 136354743648356) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 8191291194421656813580) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046286980976582794) (lf 102259413696523) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488486540) (lf 116554273030196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123159329751184) (lf 6051162634893771505672) (lf 123159329751184) (lf 123159329751184)) (node (lf 1941693) (lf 8191327227616722354196) (lf 1941693) (lf 1941693))) (node (node (lf 10182836931262867980292) (lf 774704900767809564) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12819161239) (lf 9150539929242110165056) (lf 12819161239) (lf 12819161239)) (node (lf 6510321749) (lf 7453223270889304653832) (lf 6510321749) (lf 6510321749)) (node (lf 3391773) (lf 828755800259641370) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651873428) (lf 125354795368476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115557171377) (lf 8486511192379956658252) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676901) (lf 7305577262904345001996) (lf 15906676901) (lf 15906676901)) (node (lf 3342667) (lf 8560036937906308562980) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122437) (lf 837755296490422283) (lf 7674755358550294872112) (lf 1122437)) (node (lf 57727649128457) (lf 9150503889449974857772) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510062301387) (lf 747674511809495052) (lf 121510062301387) (lf 121510062301387)) (node (lf 1007667) (lf 7010456383720266088468) (lf 1007667) (lf 1007667))) (node (node (lf 1695889) (lf 9328869448) (lf 1695889) (lf 1695889)) (node (lf 12819243183) (lf 136347495645236) (lf 12819243183) (lf 12819243183)) (node (lf 12544308438262509879316) (lf 6493920521460625080328) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17248821441) (lf 999881586956828694) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302679) (lf 8412490002516081475612) (lf 1302679) (lf 1302679)) (node (lf 105016045559979) (lf 1026932871938015304) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913153249393756454942) (lf 6494019600652427411464) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 855774093314916384) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 426024) (lf 12819095707) (lf 12819095707)) (node (lf 15235342531) (lf 1008922871206723668) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 6125012663782550487052) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277145) (lf 7305766427282834440228) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122313) (lf 112159246352424) (lf 972888582535184458) (lf 1122313)) (node (lf 837764100167843978) (lf 1008900881645305900) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449747535) (lf 134705744511008) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 6493992585651732906004) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 116554004594699) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 12482838586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215151126) (lf 7305586267904576503816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 7674638250666331865110) (lf 3260681) (lf 3260681))) (node (node (lf 118759605043336) (lf 918820090991411228) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953559197) (lf 7114276936) (lf 12953559197) (lf 12953559197)) (node (lf 123710025212121) (lf 999900281473581064) (lf 123710025212121) (lf 123710025212121)) (node (lf 3375413) (lf 855780690384781344) (lf 3375413) (lf 3375413))) (node (node (lf 2886000675) (lf 112156226453544) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 7114276950) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 6125057699778824273932) (lf 66527500738601) (lf 66527500738601)) (node (lf 3391845) (lf 7969786164642314584102) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 8560226090190170095654) (lf 548883)) (node (lf 125905692565667) (lf 868392) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 15435874394) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941613) (lf 8560081960708442816524) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 105557411659787) (lf 8191291228506517274698) (lf 81000833945388945089052676)) (node (lf 103915460059277) (lf 6040387636) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 134705745166440) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007725) (lf 8191210134026410508308) (lf 1007725) (lf 1007725))) (node (node (lf 10403094675) (lf 1026943869403299936) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461703188) (lf 12483117114) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232909905995) (lf 909801896485847048) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162391) (lf 8560289131788860375062) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 1026906483659030556) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 1026932871938097228) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 8560262102494514708488) (lf 15504007331) (lf 15504007331)) (node (lf 3547567) (lf 936859778536783904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3506557) (lf 891813893100847152) (lf 1597603)) (node (lf 15503515811) (lf 94564040376364) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 1103458883646619656) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503516619794991923246) (lf 675621310113693716) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647185) (lf 1026922976333217803) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 14227767348) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 828739306377019400) (lf 6107603027) (lf 6107603027)) (node (lf 17248805055) (lf 828747003898052630) (lf 17248805055) (lf 17248805055))) (node (node (lf 117108525670547) (lf 85767678656540) (lf 117108525670547) (lf 117108525670547)) (node (lf 104465954029718) (lf 1008911876090445888) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241820701) (lf 8781388844198808289288) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 7969786158045244817434) (lf 3178785) (lf 3178785))) (node (node (lf 1302559) (lf 864785690750451752) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151792) (lf 1026932872340865100) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029942616103) (lf 8191020978444014092300) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 8560054952304818077732) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 85767678558219) (lf 8560226095687728234544) (lf 11074183301)) (node (lf 58827831877675) (lf 9150539918246993887276) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 1103490769752735756) (lf 130305886871693) (lf 130305886871693)) (node (lf 111830139851395718072385586) (lf 8191048004439824875540) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1302663) (lf 9329000520) (lf 1302663) (lf 1302663)) (node (lf 16040452267) (lf 1117015860944044084) (lf 16040452267) (lf 16040452267)) (node (lf 14295916693) (lf 7453151213295266594824) (lf 14295916693) (lf 14295916693)) (node (lf 3227907) (lf 7674584207470803320854) (lf 3227907) (lf 3227907))) (node (node (lf 12416376969) (lf 9150359765465805717532) (lf 12416376969) (lf 12416376969)) (node (lf 105015911276699) (lf 1008922871206674504) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269275294) (lf 7010555456314998652936) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195179) (lf 999889283538255904) (lf 3195179) (lf 3195179))) (node (node (lf 14966841503) (lf 1116994970222805032) (lf 14966841503) (lf 14966841503)) (node (lf 15369609411) (lf 8412724220483030745172) (lf 15369609411) (lf 15369609411)) (node (lf 1071984270166999238) (lf 7305604284502109274124) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3473755) (lf 7674737337554715590692) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605864921497911300) (lf 9060433960) (lf 1071971072872398928) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 1103500666968145956) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 6494001592850987663380) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436088337) (lf 14227767307) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 8265060181606887161914) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603593) (lf 8191029983444245594120) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 909828289865531414) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 85769021095964) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 123152416637000) (lf 35738356244527) (lf 35738356244527)) (node (lf 141302345490641) (lf 7453340364479616499720) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506485) (lf 999895880608120864) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 116554273030184) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 123152416637014) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751456828358694338600) (lf 6272640659568023879692) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539301) (lf 891813892429758502) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 8781695105466144456742) (lf 1138821)) (node (lf 1026915284114751620) (lf 94563771777068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 125359358771296) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693645) (lf 1044936278015803404) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552868493) (lf 116553870114827) (lf 8781695128555888640080) (lf 112711552868493)) (node (lf 130304007577765) (lf 954875276826345524) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396644407632502292496) (lf 1103509466014089296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105589) (lf 7969885233938512265236) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 12416606375) (lf 12885491776) (lf 12416606375) (lf 12416606375)) (node (lf 104576584825608357357895706) (lf 1044909887320227848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293463) (lf 855768595756744730) (lf 3293463) (lf 3293463))) (node (node (lf 10478164982626875768844) (lf 1116978477548617756) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 35738356162593) (lf 1117004865827684428) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304280612) (lf 5682263784414951669772) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 999917870841004064) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 94567060045835) (lf 1044936280431722544) (lf 1409359877)) (node (lf 22542605918217) (lf 11543314476) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 1103473177297993736) (lf 1679437) (lf 1679437)) (node (lf 958563) (lf 7305586274501646270484) (lf 958563) (lf 958563))) (node (node (lf 385055) (lf 12483387450) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 125351037157428) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 7969624018563054534664) (lf 14295916739) (lf 14295916739)) (node (lf 17181687998) (lf 7969687076654419230742) (lf 17181687998) (lf 17181687998))) (node (node (lf 117108525670533) (lf 85769020833820) (lf 117108525670533) (lf 117108525670533)) (node (lf 2039993) (lf 125357211287616) (lf 2039993) (lf 2039993)) (node (lf 15101304989) (lf 7010510420318724866056) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 1044936278955327514) (lf 3326241) (lf 3326241))) (node (node (lf 6375612447) (lf 1008900880973791272) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 1117004865827848268) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 6124994649384040972300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375445) (lf 7674638258362913259556) (lf 3375445) (lf 3375445)))) (node (node (node (lf 73735) (lf 10470088732) (lf 1044939579503476798) (lf 73735)) (node (lf 90068884532267569981440010) (lf 94565114232876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306155323533) (lf 1103490770289606676) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 101165002129428) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 136348770959432) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 15435874356) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 8559955857719852957704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 7305658333195195957270) (lf 3293443) (lf 3293443))) (node (node (lf 14563844233) (lf 1026906483658752028) (lf 14563844233) (lf 14563844233)) (node (lf 855787295844221082) (lf 6040502344) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690018337) (lf 7969786148149640167432) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 891803990382395424) (lf 3440941) (lf 3440941))) (node (node (lf 10625612834976808796176) (lf 12885426216) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15369609349) (lf 125358553464916) (lf 15369609349) (lf 15369609349)) (node (lf 1071983720075411622) (lf 747674506507845644) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 8560226089090658467876) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138699) (lf 327687) (lf 8560181067388035842110) (lf 1138699)) (node (lf 59926672416781) (lf 1116987273641803820) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448519) (lf 134702523793446) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583272) (lf 8560036929110215540756) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14026940557) (lf 123154362794070) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 954865382698156090) (lf 105564995960976) (lf 105564995960976)) (node (lf 66526426882121) (lf 6493947543058389352456) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 1044936278686892054) (lf 3326221) (lf 3326221))) (node (node (lf 87421711769747) (lf 918820091662532636) (lf 87421711769747) (lf 87421711769747)) (node (lf 1432179870104141854) (lf 15301640264) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1153045214564942040) (lf 7674737322161552801800) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3440955) (lf 122058139484192) (lf 3440955) (lf 3440955))) (node (node (lf 12013887651) (lf 123151745466408) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 15301640278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093924) (lf 7453232280287582666764) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359083) (lf 999900283486847014) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 8191210143922015158310) (lf 155653)) (node (lf 29140078338083) (lf 7114276904) (lf 29140078338083) (lf 29140078338083)) (node (lf 126457193447558) (lf 16643981398) (lf 126457193447558) (lf 126457193447558)) (node (lf 59930564976683) (lf 828755799320117260) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1155211) (lf 94567060275244) (lf 7969930297422576746566) (lf 1155211)) (node (lf 11068532859376786243596) (lf 105558888153140) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714443) (lf 134702523875376) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410180968664) (lf 7674638249566820237332) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1204243) (lf 136348502523990) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 12482953274) (lf 3557187603) (lf 3557187603)) (node (lf 12691792317210438565960) (lf 8559982879317617229832) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293455) (lf 8191246163922941165590) (lf 3293455) (lf 3293455))) (node (node (lf 837756402579759242) (lf 112160655638556) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1581247) (lf 954875277229064268) (lf 1581247) (lf 1581247)) (node (lf 7181475939) (lf 7674755336560062316552) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 972881979022753824) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3187075) (lf 936849888971980842) (lf 1335431)) (node (lf 10846892702916925472774) (lf 837764095804915756) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663051) (lf 126459138850916) (lf 1663051) (lf 1663051)) (node (lf 15906480301) (lf 7674737324360576057356) (lf 15906480301) (lf 15906480301))) (node (node (lf 6346382602072256233604) (lf 125351036878859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 13690830900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322190992) (lf 5534653800828964536328) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 7969930269934786052116) (lf 2007261) (lf 2007261))) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (node (lf 12819259559) (lf 9150503900445091135552) (lf 12819259559) (lf 12819259559)) (node (lf 6241869909) (lf 828752500516749320) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 7305658335394219212826) (lf 3277083) (lf 3277083))) (node (node (lf 103914386137229) (lf 10469720092) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421873) (lf 13690945612) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789605) (lf 6493920523659648335884) (lf 15369789605) (lf 15369789605)) (node (lf 3162443) (lf 7305658340891777351716) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9463472261) (lf 85770966990876) (lf 7969885249331675054128) (lf 9463472261)) (node (lf 26940786647049) (lf 8412634126500250615852) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285601153036) (lf 1103463281961631756) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 974899) (lf 6051225691885624573972) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 9060401224) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 123151745499188) (lf 7449600047) (lf 7449600047)) (node (lf 12544308438262711230546) (lf 666607513789169672) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2105537) (lf 891795194289324054) (lf 2105537) (lf 2105537))) (node (node (lf 1252047977422446598) (lf 7822194192156302082076) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 11585104751532957909018) (lf 112155958018120) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034775) (lf 8191102041038283653128) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 747687700647411744) (lf 3211559) (lf 3211559))) (node (node (lf 6375596055) (lf 5771788328) (lf 6375596055) (lf 6375596055)) (node (lf 1859779) (lf 116555346788436) (lf 1859779) (lf 1859779)) (node (lf 131407277777095) (lf 8191029985643268849676) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539285) (lf 891813892295540772) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1237127) (lf 105562176487464) (lf 1044943977549987910) (lf 1237127)) (node (lf 6862972516324592599178) (lf 11543461932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 1103490770692259866) (lf 5436465227) (lf 5436465227)) (node (lf 958565) (lf 999880487445200916) (lf 958565) (lf 958565))) (node (node (lf 2214731789) (lf 13690830859) (lf 2214731789) (lf 2214731789)) (node (lf 35737416572945) (lf 954865381221662778) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641372183) (lf 6272568599774962565128) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 7674611229068567592982) (lf 3178761) (lf 3178761))) (node (node (lf 118759605059732) (lf 837755299711893532) (lf 118759605059732) (lf 118759605059732)) (node (lf 12685107373) (lf 136347495612488) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517664) (lf 909828288926007304) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244337) (lf 891806189405683744) (lf 3244337) (lf 3244337))) (node (node (lf 2885984291) (lf 123151745351720) (lf 2885984291) (lf 2885984291)) (node (lf 125358554235012) (lf 136353669906516) (lf 125358554235012) (lf 125358554235012)) (node (lf 66527500755017) (lf 936825693675978764) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 828759099599880230) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3482023) (lf 8560181054193896308774) (lf 286731)) (node (lf 55528894308389) (lf 15301640232) (lf 55528894308389) (lf 55528894308389)) (node (lf 57729796874311) (lf 1117015860944044122) (lf 57729796874311) (lf 57729796874311)) (node (lf 109412288176133265261412394) (lf 7674638245168773726220) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1155085) (lf 11543830572) (lf 8191327255104513048646) (lf 1155085)) (node (lf 103915460059301) (lf 112155286896692) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297862) (lf 1103496269726875696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007723) (lf 1044936278552674324) (lf 1007723) (lf 1007723))) (node (node (lf 5570207763) (lf 125351037190155) (lf 5570207763) (lf 5570207763)) (node (lf 12550824099) (lf 123157785346106) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 101164196823048) (lf 16711950553) (lf 16711950553)) (node (lf 3227925) (lf 8191291199919214952470) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236565) (lf 116558702215196) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325087) (lf 9150539935839179931724) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 8191291192222633558024) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 972886377069330464) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3416479) (lf 7674737340853250474026) (lf 1597579)) (node (lf 10847144907794593103878) (lf 918828887084433452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 15435907174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 8560226075896518934540) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7527046286980775231620) (lf 102263910105146) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8707709974640019669132) (lf 1008922871206674484) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123159329734800) (lf 6124949611188743929864) (lf 123159329734800) (lf 123159329734800)) (node (lf 1810621) (lf 8560262109091584475156) (lf 1810621) (lf 1810621))) (node (node (lf 10182981046450943836164) (lf 85765396955164) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 104465954128038) (lf 1008911876090413120) (lf 104465954128038) (lf 104465954128038)) (node (lf 6510321741) (lf 7674584199774221926408) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 7453250302382673575962) (lf 3440925) (lf 3440925))) (node (node (lf 990895282651873420) (lf 126454307012636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197695665) (lf 1008918473831350348) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229092) (lf 7453151215494289850380) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457357) (lf 8781397866791225835556) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000375941) (lf 85771235688476) (lf 7969903263730184568880) (lf 10000375941)) (node (lf 10920940888539839889416) (lf 8265096202707324796972) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 114912724082829) (lf 747674512212148236) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 7305604288900155785236) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 123154362794056) (lf 1302667) (lf 1302667)) (node (lf 16040468655) (lf 1026943867054456884) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262711230484) (lf 828743704423596040) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3162371) (lf 1044917583901622294) (lf 3162371) (lf 3162371))) (node (node (lf 10134659209) (lf 8486276978811053899804) (lf 10134659209) (lf 10134659209)) (node (lf 105016045559963) (lf 13690830920) (lf 105016045559963) (lf 105016045559963)) (node (lf 12913153249393488019486) (lf 828755799051681800) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326247) (lf 891802890870751264) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 136347495333928) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 116555346821204) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 6272586616372495335436) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 7674701308757696561188) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926016521) (lf 116557292929064) (lf 972891881070067792) (lf 40134926016521)) (node (lf 837765199679471754) (lf 123156845821996) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5302214727) (lf 1103478676735262756) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 7305649324896429572116) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 116554273030155) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681310224) (lf 1116994970222919738) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511405016791359471638) (lf 7453160220494521352200) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293449) (lf 7969786155846221561878) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 85767678918684) (lf 1269787) (lf 1269787)) (node (lf 12684992669) (lf 737352) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212113) (lf 1044936277747367944) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391797) (lf 891809487940616224) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 1008918473160097832) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 737366) (lf 47833655337027) (lf 47833655337027)) (node (lf 57731139051561) (lf 6493992581253686394892) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424613) (lf 8191147093527231856678) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 8781587019075087368230) (lf 548899)) (node (lf 125905692565637) (lf 16643981352) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 868442) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742821) (lf 891813890684928012) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017446539126980612) (lf 9060286516) (lf 8560226109981379395658) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 123151745351732) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750363153) (lf 1103496271203270726) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007709) (lf 8560145015501272629268) (lf 1007709) (lf 1007709))) (node (node (lf 12013707411) (lf 1026943867054456843) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 136351925076026) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 936823494652723208) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 738675003700281370) (lf 3211543) (lf 3211543))) (node (node (lf 10478164982626875818004) (lf 1035913683047989276) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564847) (lf 1035940071327055948) (lf 1564847) (lf 1564847)) (node (lf 1035953273856082082) (lf 8560289124092278980616) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3162439) (lf 972888576092618784) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 909828291610361904) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 1008900880974020652) (lf 15503581351) (lf 15503581351)) (node (lf 113263389532298) (lf 1103463281693196296) (lf 113263389532298) (lf 113263389532298)) (node (lf 16040911055) (lf 6051207677487115059220) (lf 16040911055) (lf 16040911055))) (node (node (lf 253963) (lf 102261695397899) (lf 253963) (lf 253963)) (node (lf 3288719399) (lf 1117009263874179124) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 7305541231908302716936) (lf 6107619411) (lf 6107619411)) (node (lf 16040845503) (lf 7010456384819777716246) (lf 16040845503) (lf 16040845503))) (node (node (lf 10537312389) (lf 85767947091996) (lf 10537312389) (lf 10537312389)) (node (lf 104465551376534) (lf 105560230543424) (lf 104465551376534) (lf 104465551376534)) (node (lf 6241755165) (lf 6272640657369000624136) (lf 6241755165) (lf 6241755165)) (node (lf 3211553) (lf 891813891624452122) (lf 3211553) (lf 3211553))) (node (node (lf 2214846491) (lf 954857684640038952) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231119024) (lf 125358016593996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 57731273252903) (lf 8559955859918876213260) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 828759099465662500) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1220741) (lf 85767946993675) (lf 8191327243009885143088) (lf 1220741)) (node (lf 90067113590792198824411146) (lf 94564040491052) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832771277) (lf 1103509461450686476) (lf 14832771277) (lf 14832771277)) (node (lf 2007267) (lf 8559982885914686996500) (lf 2007267) (lf 2007267))) (node (node (lf 1433735) (lf 1105992) (lf 1433735) (lf 1433735)) (node (lf 12819226791) (lf 125351439925300) (lf 12819226791) (lf 12819226791)) (node (lf 14832836821) (lf 7674512142180183867400) (lf 14832836821) (lf 14832836821)) (node (lf 3252619) (lf 7969732112650693017622) (lf 3252619) (lf 3252619))) (node (node (lf 14563860617) (lf 918820090991247388) (lf 14563860617) (lf 14563860617)) (node (lf 105015911211163) (lf 1026937269984591944) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 7305703361494888349704) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 792724797103849504) (lf 3244331) (lf 3244331))) (node (node (lf 35736342749213) (lf 105557948629032) (lf 35736342749213) (lf 35736342749213)) (node (lf 15369674947) (lf 123159530176596) (lf 15369674947) (lf 15369674947)) (node (lf 1071984270166999206) (lf 7453178237092054122508) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490139) (lf 7969885242734605287460) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205152083120300038) (lf 123154362794024) (lf 1044953873154637912) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 9150611975841031946284) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 1103509463061299236) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 828753600833699860) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436219409) (lf 14228217940) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 112162668904506) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426882133) (lf 8559964864919107715080) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 936849887629803542) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 10469572636) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244511) (lf 15033172040) (lf 35738356244511) (lf 35738356244511)) (node (lf 123709890961617) (lf 7969849198544423469064) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522869) (lf 1044931877552914464) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 1008922871206674472) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 15033172054) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282196222757367775272) (lf 6494001588452941152268) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3457383) (lf 909828290939273254) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 828759099868315690) (lf 1204357)) (node (lf 125355399856260) (lf 1008900880973856812) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745161) (lf 9150612004428334268512) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 7453340366678639755276) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293049477) (lf 5771788299) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 112155958018100) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632502259728) (lf 1103509466550960216) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2105581) (lf 8191246162823429537812) (lf 2105581) (lf 2105581))) (node (node (lf 14161207443) (lf 15301640203) (lf 14161207443) (lf 14161207443)) (node (lf 12416606359) (lf 1116998268757803072) (lf 12416606359) (lf 12416606359)) (node (lf 104576584816600607743361050) (lf 1071931485487104008) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 891797393312579610) (lf 3326231) (lf 3326231))) (node (node (lf 86322065875085) (lf 1008892084881145884) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 1008918473160212556) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604255219359170596) (lf 666609712812425228) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293511) (lf 1044953867785797664) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 112159246352395) (lf 1071957878195994672) (lf 2483101701)) (node (lf 57727112241189) (lf 1116987273641525292) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162635) (lf 1103478674856214536) (lf 59928820162635) (lf 59928820162635)) (node (lf 958547) (lf 7674521155976508391444) (lf 958547) (lf 958547))) (node (node (lf 647199) (lf 105559156588555) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 126450683002932) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 8190984947447971807240) (lf 14295916691) (lf 14295916691)) (node (lf 140753462083774) (lf 738672804677025814) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 954848892909928580) (lf 10469310492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711688377) (lf 126456722931776) (lf 16711688377) (lf 16711688377)) (node (lf 14832804045) (lf 7305658325498614562824) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 7453376403172240179226) (lf 3195173) (lf 3195173))) (node (node (lf 2080595991) (lf 11543085096) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 136353133035596) (lf 5570617411) (lf 5570617411)) (node (lf 108203214755541699262988326) (lf 6493929530858903093260) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3391829) (lf 7969786163542802956324) (lf 3391829) (lf 3391829)))) (node (node (node (lf 188423) (lf 10469212171) (lf 909835988728627270) (lf 188423)) (node (lf 96218878664867) (lf 11543429164) (lf 96218878664867) (lf 96218878664867)) (node (lf 14832738445) (lf 1103500665894404116) (lf 14832738445) (lf 14832738445)) (node (lf 1728691) (lf 855765297221861396) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 112156226453515) (lf 1695919) (lf 1695919)) (node (lf 35737416622125) (lf 868404) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721031) (lf 5682272789415183171592) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 7674593214670058078230) (lf 3318163) (lf 3318163))) (node (node (lf 14564139157) (lf 10469408796) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844155546) (lf 123151745466440) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332689952801) (lf 8191147077034557440008) (lf 53332689952801) (lf 53332689952801)) (node (lf 3457325) (lf 936839987327189024) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884652048) (lf 1116998268757737512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369674885) (lf 9150611997831264501844) (lf 15369674885) (lf 15369674885)) (node (lf 1908841) (lf 792710503452639244) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 8191327236412815376420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 106507) (lf 1105960) (lf 7969930293024530235454) (lf 106507)) (node (lf 59926403915789) (lf 136350985551916) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966989007) (lf 101166210834470) (lf 14966989007) (lf 14966989007)) (node (lf 1693419988264583256) (lf 7305676346494193844244) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879456905) (lf 125351037157387) (lf 11879456905) (lf 11879456905)) (node (lf 105564995944592) (lf 116560715481146) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287332425) (lf 828747002958528520) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 7674701301061115166742) (lf 3162383) (lf 3162383))) (node (node (lf 102815008792731) (lf 918820091930968092) (lf 102815008792731) (lf 102815008792731)) (node (lf 1432179320012783646) (lf 1117018059967332424) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1153045214564942032) (lf 7969885227341442498568) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473723) (lf 127555697704992) (lf 3473723) (lf 3473723))) (node (node (lf 15235113123) (lf 125351037157416) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 126450951569494) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638249700) (lf 7674593209172499939340) (lf 15638249700) (lf 15638249700)) (node (lf 3391851) (lf 1044936279760633894) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 7674737338654227218470) (lf 286725)) (node (lf 29140078370853) (lf 737320) (lf 29140078370853) (lf 29140078370853)) (node (lf 126457663250566) (lf 1035951066443415642) (lf 126457663250566) (lf 126457663250566)) (node (lf 61030076604459) (lf 7453250294686092181516) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1269899) (lf 94567328710700) (lf 8191291226307494019142) (lf 1269899)) (node (lf 97318390292645) (lf 1026926274868150324) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 1103486374122078256) (lf 14966972615) (lf 14966972615)) (node (lf 1153058410180968632) (lf 8560081965106489327636) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1543675923) (lf 123154362794074) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 1008908577555562554) (lf 1532083) (lf 1532083)) (node (lf 136904298930389) (lf 738665108095631368) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326223) (lf 8560181045397803286550) (lf 3326223) (lf 3326223))) (node (node (lf 837755303000948874) (lf 9150503880653881835548) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953575599) (lf 8265096220299510841420) (lf 12953575599) (lf 12953575599)) (node (lf 7181492323) (lf 7969903241739952013320) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 999903577189629984) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3219847) (lf 972878685991010346) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 102266124582956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 15301689444) (lf 58829979623499) (lf 58829979623499)) (node (lf 130307430383788) (lf 8191246158425383026700) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7526974222789667537028) (lf 425995) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486564) (lf 1117004865827602484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912791199888) (lf 5682227753418909384712) (lf 114912791199888) (lf 114912791199888)) (node (lf 2007229) (lf 8191291198819703324692) (lf 2007229) (lf 2007229))) (node (node (lf 29139004465171) (lf 16643981323) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819259543) (lf 8265096213702441074752) (lf 12819259543) (lf 12819259543)) (node (lf 6241869901) (lf 7010501413119470108680) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 7674593216869081333786) (lf 3293467) (lf 3293467))) (node (node (lf 846763051944411276) (lf 8412724189696705167388) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691389105) (lf 1117004865827717196) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906709733) (lf 828743704692031500) (lf 15906709733) (lf 15906709733)) (node (lf 3195211) (lf 7674593222366639472676) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 774704907143184412) (lf 8191246178216592326704) (lf 10000343173)) (node (lf 57727649128485) (lf 918828889097732140) (lf 57727649128485) (lf 57727649128485)) (node (lf 12249124504285802504204) (lf 666609718919331852) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1007715) (lf 6125012668180596998164) (lf 1007715) (lf 1007715))) (node (node (lf 1302673) (lf 9060433992) (lf 1302673) (lf 1302673)) (node (lf 11879702699) (lf 7114276916) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 6051198663690790535176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17249018081) (lf 936831191234117654) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256777031044682629126) (lf 774704903586414620) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104751532957843482) (lf 112156226453576) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001999) (lf 8560036922513145774088) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 765702099425329184) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 6040223784) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 14227783764) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 8559964867118130970636) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 936849888569327652) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1368199) (lf 9060286504) (lf 1071965575314260038) (lf 1368199)) (node (lf 783720904639398026) (lf 1116987273641672748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465223) (lf 134701180551200) (lf 5436465223) (lf 5436465223)) (node (lf 958549) (lf 1044916484389994516) (lf 958549) (lf 958549))) (node (node (lf 3288473613) (lf 13691347020) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 102260353335354) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 65426780905495) (lf 6493929528659879837704) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 7969759134248457289750) (lf 3211529) (lf 3211529))) (node (node (lf 972878684649324680) (lf 102265050841116) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12685107357) (lf 123151745499208) (lf 12685107357) (lf 12685107357)) (node (lf 12986944728738332016672) (lf 936849886690279432) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3309873) (lf 909820588183601184) (lf 3309873) (lf 3309873))) (node (node (lf 3422855203) (lf 589864) (lf 3422855203) (lf 3422855203)) (node (lf 1026937276964814980) (lf 123151745499222) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 66527500754985) (lf 972854491231813644) (lf 66527500754985) (lf 66527500754985)) (node (lf 3514795) (lf 7305703377987562766374) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 7969930279830390702118) (lf 548875)) (node (lf 55528894341157) (lf 1117018059967332392) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453641) (lf 125351439925338) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288167125515646877738) (lf 7969786150348663422988) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 42334217805837) (lf 11543085067) (lf 8560262136579375169606) (lf 42334217805837)) (node (lf 95119232770189) (lf 116553870278708) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1103509463866605616) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 7305766418486741418004) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 737291) (lf 1812127763) (lf 1812127763)) (node (lf 12550824083) (lf 1026922976736215098) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007636) (lf 855758700152094728) (lf 136354476007636) (lf 136354476007636)) (node (lf 3277077) (lf 8560226081394077073430) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236557) (lf 9150539909450900865052) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564859) (lf 112156226535500) (lf 1564859) (lf 1564859)) (node (lf 15369789603) (lf 8560226073697495678984) (lf 15369789603) (lf 15369789603)) (node (lf 3506497) (lf 999907975236206624) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3441021) (lf 7969885246033140170794) (lf 1335443)) (node (lf 11745419427) (lf 954857684640268332) (lf 11745419427) (lf 11745419427)) (node (lf 113813212455107) (lf 136354877866086) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503516619794991923246) (lf 8781587004781436207116) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 253969) (lf 954865381221548043) (lf 253969) (lf 253969)) (node (lf 8707709976289488437388) (lf 1026937269984591924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 6272523563778688778248) (lf 1728595) (lf 1728595)) (node (lf 1153055660864929980) (lf 8560289130689348747284) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 10537312403) (lf 918820090991149084) (lf 10537312403) (lf 10537312403)) (node (lf 104465954128022) (lf 12885606464) (lf 104465954128022) (lf 104465954128022)) (node (lf 6510321693) (lf 7969732104954111623176) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 7969759136447480545306) (lf 3490077) (lf 3490077))) (node (node (lf 8117414155484147122316) (lf 10469851164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 123158993305676) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 828755800930730020) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 954848891969896476) (lf 7969930285327948841008) (lf 11074117765)) (node (lf 1400875) (lf 954857686116761644) (lf 1400875) (lf 1400875)) (node (lf 14832738507) (lf 1103478675124649996) (lf 14832738507) (lf 14832738507)) (node (lf 811059) (lf 7674539170375017906196) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 125353654517832) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 123152416636980) (lf 11745452199) (lf 11745452199)) (node (lf 14564368595) (lf 7010429355525432049672) (lf 14564368595) (lf 14564368595)) (node (lf 3187075) (lf 828752501456273430) (lf 3187075) (lf 3187075))) (node (node (lf 12416376981) (lf 774704904928591900) (lf 12416376981) (lf 12416376981)) (node (lf 103916399583387) (lf 116554004594760) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321423) (lf 7969759126551875895304) (lf 15101321423) (lf 15101321423)) (node (lf 3457321) (lf 936838887815544864) (lf 3457321) (lf 3457321))) (node (node (lf 12819095703) (lf 102261695397928) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 14227816532) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 828747003226963980) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 7969849213937586257956) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740061023700435124228) (lf 9060401192) (lf 999913478834339920) (lf 9740061023700435124228)) (node (lf 1417261) (lf 9150593961442522431532) (lf 1417261) (lf 1417261)) (node (lf 6375989323) (lf 792723702625468452) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 7674584206371291693076) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 14227767303) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 918836584336949306) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 7674521149379438624776) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 8191147084731138834454) (lf 3326217) (lf 3326217))) (node (node (lf 50029859676187) (lf 85767947354140) (lf 50029859676187) (lf 50029859676187)) (node (lf 864795044787617948) (lf 136347495645256) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 123710025179345) (lf 1071957875511640072) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424565) (lf 936845484885409824) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 13690830888) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 136347495645270) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500509225) (lf 828752500785184780) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457381) (lf 8560081975002093977638) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 8560262118987189125158) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 864785690750517292) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333810761) (lf 136347495776346) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742797) (lf 936849886958714892) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293082253) (lf 4832264203) (lf 8560262138778398425162) (lf 95118293082253)) (node (lf 103915728511141) (lf 589876) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 1103500669249847366) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893021) (lf 7453376399873705295892) (lf 893021) (lf 893021))) (node (node (lf 14161191059) (lf 15033491552) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 105558888218688) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357961290) (lf 972852292208558088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 747682203089240090) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875817996) (lf 85769021210652) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564831) (lf 112157300277324) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 8781695088973470040072) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 972891874627551264) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3383707) (lf 936849889374634032) (lf 1089541)) (node (lf 1035923583015338118) (lf 1026915279751938092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112163810721930) (lf 1103464381204840456) (lf 112163810721930) (lf 112163810721930)) (node (lf 16040911023) (lf 6124994653782087483412) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 102263910383674) (lf 385035) (lf 385035)) (node (lf 4228259887) (lf 6040502324) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 7453115184498247565320) (lf 5839151171) (lf 5839151171)) (node (lf 17181819102) (lf 7305604289999667413014) (lf 17181819102) (lf 17181819102))) (node (node (lf 14295474325) (lf 1008892084880736284) (lf 14295474325) (lf 14295474325)) (node (lf 1581241) (lf 12885639232) (lf 1581241) (lf 1581241)) (node (lf 15101305045) (lf 6494001586253917896712) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 936849887898239002) (lf 3244321) (lf 3244321))) (node (node (lf 2214846487) (lf 94563771711528) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620096901296) (lf 126457528238156) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 61029808365639) (lf 8781316788803793485836) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293521) (lf 7010555471708161441828) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1351813) (lf 1008892087498440732) (lf 8560262124484747264048) (lf 1351813)) (node (lf 90068884478223274941366282) (lf 1008900880974135340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513101) (lf 1103472078591655956) (lf 15906513101) (lf 15906513101)) (node (lf 2007219) (lf 738671705165398036) (lf 2007219) (lf 2007219))) (node (node (lf 1695879) (lf 1138760) (lf 1695879) (lf 1695879)) (node (lf 16040452263) (lf 15301640244) (lf 16040452263) (lf 16040452263)) (node (lf 14564368533) (lf 7969660047360073564168) (lf 14564368533) (lf 14564368533)) (node (lf 3260675) (lf 8191093041535610290198) (lf 3260675) (lf 3260675))) (node (node (lf 14564139159) (lf 85767678754844) (lf 14564139159) (lf 14564139159)) (node (lf 102816351084699) (lf 14227767368) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690051161) (lf 7453277314084833198088) (lf 53332690051161) (lf 53332690051161)) (node (lf 3309867) (lf 101166210138144) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777233) (lf 105558888153128) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369674957) (lf 9150593983432754987092) (lf 15369674957) (lf 15369674957)) (node (lf 1044962122311188646) (lf 7969687071156861091852) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3539291) (lf 8191246171619522560036) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9731907717) (lf 126453166161960) (lf 7674737351848366751806) (lf 9731907717)) (node (lf 26941055082509) (lf 126455380754476) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1103478676869480486) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7305658332095684329492) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 9060434006) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 954865381355978810) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332287348809) (lf 693629111553441800) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 972878684648833046) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 1116978477548503068) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 1117015860944044104) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 141302345441489) (lf 8191210127429340741640) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359035) (lf 108863999754272) (lf 3359035) (lf 3359035))) (node (node (lf 12013854883) (lf 116555346772008) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1117015860944044118) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 828753600296828940) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178857) (lf 936849888703545382) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 7305703380186586021930) (lf 1335429)) (node (lf 1026915284114751620) (lf 94565113954348) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101532535098593321030) (lf 15033253984) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 7315497005) (lf 7674701295563557027852) (lf 7315497005) (lf 7315497005))) (node (node (lf 112710479093893) (lf 6040223755) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577741) (lf 112156226453556) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573325) (lf 1044953869060997208) (lf 123709085573325) (lf 123709085573325)) (node (lf 2105565) (lf 8560181044298291658772) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 15436144742) (lf 12013756563) (lf 12013756563)) (node (lf 12819308711) (lf 918839883140268096) (lf 12819308711) (lf 12819308711)) (node (lf 104576584825607806998102042) (lf 6125057697579801018376) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162395) (lf 972862187813208090) (lf 3162395) (lf 3162395))) (node (node (lf 103914386186389) (lf 1026906483659063324) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 1026932871938129996) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604257418382426148) (lf 6051198665889813790732) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3342663) (lf 6494001601647080685604) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 9060401163) (lf 7305766433879904206896) (lf 1409392645)) (node (lf 26940786663433) (lf 7822338316140471222316) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 134702523547656) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007735) (lf 7969669061156398088212) (lf 1007735) (lf 1007735))) (node (node (lf 647215) (lf 12885426187) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 7114244148) (lf 7449468971) (lf 7449468971)) (node (lf 116562394103954) (lf 8559919828922833928200) (lf 116562394103954) (lf 116562394103954)) (node (lf 15973728446) (lf 747680004065984534) (lf 15973728446) (lf 15973728446))) (node (node (lf 1237015) (lf 774704901304713244) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1116998268758081600) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 7453232278088559411208) (lf 14832803997) (lf 14832803997)) (node (lf 3227941) (lf 7674737332057157451802) (lf 3227941) (lf 3227941))) (node (node (lf 4228112411) (lf 1116987273641295912) (lf 4228112411) (lf 4228112411)) (node (lf 1630403) (lf 116554273046612) (lf 1630403) (lf 1630403)) (node (lf 131407277777123) (lf 7453160222693544607756) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424597) (lf 8191147092427720228900) (lf 3424597) (lf 3424597)))) (node (node (node (lf 319495) (lf 1116978478555529244) (lf 936857586492899398) (lf 319495)) (node (lf 102816082665643) (lf 1116987273641639980) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480269) (lf 1103509461987557396) (lf 15906480269) (lf 15906480269)) (node (lf 134155586912434) (lf 891794094777696276) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 7600842271574581133446) (lf 112159514902604) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416622121) (lf 136347495776308) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775720983) (lf 675614713043927048) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 7969741119849947774998) (lf 3326211) (lf 3326211))) (node (node (lf 14564139145) (lf 7527109337371195686940) (lf 14564139145) (lf 14564139145)) (node (lf 846779546229620890) (lf 125351037157448) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332555735073) (lf 8560081958509419560968) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506477) (lf 972868784883023904) (lf 3506477) (lf 3506477))) (node (node (lf 10625756967207516225552) (lf 112155286896680) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125358554316994) (lf 126458065109076) (lf 125358554316994) (lf 125358554316994)) (node (lf 66527500755045) (lf 101164465258508) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 8560262117887677497380) (lf 3375457) (lf 3375457)))) (node (node (node (lf 221195) (lf 327691) (lf 8191291221909447508030) (lf 221195)) (node (lf 11068262641749675245580) (lf 102261695397940) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 1103490771497566246) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988130267224) (lf 7674611227969055965204) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14026940553) (lf 1106006) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 1008908577555529786) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 7305604282303086018568) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 7453376400973216923670) (lf 3211535) (lf 3211535))) (node (node (lf 102814874558611) (lf 8265060165114212745244) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 15435874376) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564909264) (lf 8191246156226359771144) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506491) (lf 891817184522125344) (lf 3506491) (lf 3506491))) (node (node (lf 8338730055520019054755) (lf 7114244136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 15435874390) (lf 127007486173379) (lf 127007486173379)) (node (lf 136355080093924) (lf 7969741114352389636108) (lf 136355080093924) (lf 136355080093924)) (node (lf 3441003) (lf 1071957877524906022) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 548869) (lf 3309935) (lf 7969885243834116915238) (lf 548869)) (node (lf 55528357437477) (lf 1026943867054456872) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177349128326) (lf 123152416637018) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 109412288176133265261609034) (lf 828759097855049740) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1400971) (lf 94567328825388) (lf 8560226107782356140102) (lf 1400971)) (node (lf 103915728511147) (lf 105560230330420) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714439) (lf 1103490772168654896) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410180837560) (lf 891813891221798932) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1812111379) (lf 123151745499147) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 102261695660090) (lf 1466531) (lf 1466531)) (node (lf 15101272277) (lf 747672307484590088) (lf 15101272277) (lf 15101272277)) (node (lf 3178773) (lf 7674755344256643710998) (lf 3178773) (lf 3178773))) (node (node (lf 837756402512576650) (lf 954848888681562140) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575583) (lf 954875278302806092) (lf 12953575583) (lf 12953575583)) (node (lf 7181459491) (lf 8560199052099731406856) (lf 7181459491) (lf 7181459491)) (node (lf 3309887) (lf 1044939574134423584) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204363) (lf 3375485) (lf 1044936280029069354) (lf 1204363)) (node (lf 10847144904496058220550) (lf 8412580083304722071596) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99739700883462732043010058) (lf 1117018059967381604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 8781559983183671934988) (lf 1957999) (lf 1957999))) (node (node (lf 7527046280383705464964) (lf 1138740) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707655931444491223180) (lf 116554004594740) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1008921229322190992) (lf 630578716770140168) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941725) (lf 8560226080294565445652) (lf 1941725) (lf 1941725))) (node (node (lf 46732801187861) (lf 16644137080) (lf 46732801187861) (lf 46732801187861)) (node (lf 12013854871) (lf 116561118134336) (lf 12013854871) (lf 12013854871)) (node (lf 6241869853) (lf 7305649318299359805448) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 7969741122048971030554) (lf 3375389) (lf 3375389))) (node (node (lf 990878240020267148) (lf 123155772080156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744817) (lf 8412724216084984234060) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638241445) (lf 7010429357724455305228) (lf 15638241445) (lf 15638241445)) (node (lf 3260747) (lf 7969741127546529169444) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11074084997) (lf 85765396856843) (lf 8560181059691454447664) (lf 11074084997)) (node (lf 57727112224777) (lf 112161729380396) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432139) (lf 1103472078054785036) (lf 14027432139) (lf 14027432139)) (node (lf 1007699) (lf 828747003763834900) (lf 1007699) (lf 1007699))) (node (node (lf 1433745) (lf 6040387595) (lf 1433745) (lf 1433745)) (node (lf 11879702695) (lf 737332) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486623764) (lf 6124985639985762959368) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17249018049) (lf 972859988789952534) (lf 17249018049) (lf 17249018049))) (node (node (lf 1237139) (lf 774704903854850076) (lf 1237139) (lf 1237139)) (node (lf 11585104749883086422042) (lf 1008918473160097864) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001951) (lf 8781397851398063046664) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 792723697592205344) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 123151745187880) (lf 10671579287) (lf 10671579287)) (node (lf 14161600707) (lf 1117009263874195540) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 6051225687487578062860) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490135) (lf 1044936279626416164) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 9328721960) (lf 936859785516154954) (lf 1630343)) (node (lf 837765199746654346) (lf 8412724198492798189612) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6376005711) (lf 134703462531104) (lf 6376005711) (lf 6376005711)) (node (lf 958517) (lf 6125057704176870785044) (lf 958517) (lf 958517))) (node (node (lf 5435957261) (lf 116557292945492) (lf 5435957261) (lf 5435957261)) (node (lf 11215841098488869093392) (lf 1008908577555415098) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 828744803935240200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 7305703369191469744150) (lf 3227913) (lf 3227913))) (node (node (lf 118759605059720) (lf 105563585773596) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953559213) (lf 125351037190216) (lf 12953559213) (lf 12953559213)) (node (lf 12986944727638820388896) (lf 972878683709308936) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326257) (lf 1044928579017981984) (lf 3326257) (lf 3326257))) (node (node (lf 6644080675) (lf 112155958018088) (lf 6644080675) (lf 6644080675)) (node (lf 125358554316932) (lf 125351037190230) (lf 125358554316932) (lf 125358554316932)) (node (lf 66527500738633) (lf 999876089398689804) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375461) (lf 7674638259462424887334) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 8191291208715307974694) (lf 286739)) (node (lf 88255274378863047984037892) (lf 15435874344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745223) (lf 15301640282) (lf 57730333745223) (lf 57730333745223)) (node (lf 109412288176132714901618730) (lf 8191147079233580695564) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 80999653353768227677749252) (lf 102258474123275) (lf 8560289158177139441734) (lf 80999653353768227677749252)) (node (lf 130303739125925) (lf 5771952180) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 1103512762401538096) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007675) (lf 7453340371076686266388) (lf 1007675) (lf 1007675))) (node (node (lf 10134659219) (lf 1138778) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703204) (lf 125356808634426) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52233044189259) (lf 891787497707929608) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293461) (lf 8560262110191096102934) (lf 3293461) (lf 3293461))) (node (node (lf 15944730714125) (lf 85767947468828) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 1008918473160179788) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 8191327221019652587528) (lf 15504007363) (lf 15504007363)) (node (lf 3522881) (lf 1044943972181000224) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3473789) (lf 8560262121186212380714) (lf 1597587)) (node (lf 127005338427555) (lf 94563771940908) (lf 127005338427555) (lf 127005338427555)) (node (lf 927853687049044106) (lf 16643981418) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1648378493358686254) (lf 8560262104693537964044) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 385041) (lf 102260621656075) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 116555346772020) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 6493884492663606050824) (lf 5839167571) (lf 5839167571)) (node (lf 17248936127) (lf 693636808134836246) (lf 17248936127) (lf 17248936127))) (node (node (lf 14295408787) (lf 954848888546983964) (lf 14295408787) (lf 14295408787)) (node (lf 101167016493206) (lf 1116998268757917760) (lf 101167016493206) (lf 101167016493206)) (node (lf 6241820749) (lf 8560027915313891016712) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 7305703371390492999706) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651824268) (lf 136349911810076) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1153027620231151800) (lf 9150593979034708475980) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029942616135) (lf 7969660049559096819724) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 7969759141945038684196) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1155205) (lf 85770967367708) (lf 8191291214212866113584) (lf 1155205)) (node (lf 25841543503907) (lf 116559775957036) (lf 25841543503907) (lf 25841543503907)) (node (lf 13758980237) (lf 792710508485935116) (lf 13758980237) (lf 13758980237)) (node (lf 679987) (lf 7969687075554907602964) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 9060565064) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 15033172020) (lf 12819226795) (lf 12819226795)) (node (lf 14832804051) (lf 7305577260705321746440) (lf 14832804051) (lf 14832804051)) (node (lf 3195139) (lf 7305649325995941199894) (lf 3195139) (lf 3195139))) (node (node (lf 14563860629) (lf 94568469331996) (lf 14563860629) (lf 14563860629)) (node (lf 105015911276715) (lf 116554273030216) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321375) (lf 828759097586614280) (lf 15101321375) (lf 15101321375)) (node (lf 3162411) (lf 972867685371379744) (lf 3162411) (lf 3162411))) (node (node (lf 14966579351) (lf 12482723880) (lf 14966579351) (lf 14966579351)) (node (lf 14295867587) (lf 1117009263874228308) (lf 14295867587) (lf 14295867587)) (node (lf 131407143297191) (lf 7010456379322219577356) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440987) (lf 8191210142822503530532) (lf 3440987) (lf 3440987)))) (node (node (node (lf 9740205138888510980100) (lf 9328836648) (lf 1044949475108126800) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1026915280154820652) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731147) (lf 1103490771363348516) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7969732111551181389844) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288604689) (lf 14228185172) (lf 3288604689) (lf 3288604689)) (node (lf 106114751766673) (lf 918836584605384762) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 7969669054559328321544) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 891813891356016662) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 1008892084880998428) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 1026943867054456904) (lf 1564735) (lf 1564735)) (node (lf 141302345490649) (lf 7305766411889671651336) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473717) (lf 972874282441244704) (lf 3473717) (lf 3473717))) (node (node (lf 12013838499) (lf 116554004594728) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 1026943867054456918) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282128667113555558440) (lf 7674584201973245181964) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3506533) (lf 855785095410728998) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 8560289140584953397286) (lf 1106053)) (node (lf 125355869642914) (lf 918828887084269612) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852041) (lf 16643981402) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 999900281742016524) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479126669) (lf 9328721972) (lf 8560262142076933308496) (lf 112710479126669)) (node (lf 97318390243469) (lf 136347495497780) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396576851988690042896) (lf 1103509465343000646) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711434936395595868) (lf 7674737328758622568468) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10403111059) (lf 15033171979) (lf 10403111059) (lf 10403111059)) (node (lf 12819308723) (lf 1008911876090298432) (lf 12819308723) (lf 12819308723)) (node (lf 104576584825608357357961242) (lf 999873890375434248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 101165404782618) (lf 3277079) (lf 3277079))) (node (node (lf 10478164980977407000588) (lf 10469687324) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581121) (lf 13690912844) (lf 1581121) (lf 1581121)) (node (lf 13134604257418583777378) (lf 5534689831825006821388) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3227975) (lf 1044949469739221024) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 9060024331) (lf 972878686393663536) (lf 872488965)) (node (lf 26940786663461) (lf 94565114118188) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263322349706) (lf 1103472077786349576) (lf 113263322349706) (lf 113263322349706)) (node (lf 131407076245678) (lf 6493929535256949604372) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 385031) (lf 12482723851) (lf 385031) (lf 385031)) (node (lf 7449485359) (lf 123151745466420) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 7674476113383164837896) (lf 5839151123) (lf 5839151123)) (node (lf 17181819070) (lf 7674539171474529533974) (lf 17181819070) (lf 17181819070))) (node (node (lf 14295408773) (lf 1026906483658653724) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 9150593972437638709312) (lf 16711688377) (lf 16711688377)) (node (lf 15101305037) (lf 828753600028393480) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 999900282681540634) (lf 3277089) (lf 3277089))) (node (node (lf 4228128799) (lf 94564040146984) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 13691076684) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 675616912067182604) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 7305703376888051138596) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 1008892084880637963) (lf 972881985465417790) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 1026915279752052780) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027432077) (lf 1103478675661520916) (lf 14027432077) (lf 14027432077)) (node (lf 1859795) (lf 747678904554356756) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 136348502523976) (lf 1433759) (lf 1433759)) (node (lf 16040583343) (lf 1117018059967332404) (lf 16040583343) (lf 16040583343)) (node (lf 14832803989) (lf 8191020976244990836744) (lf 14832803989) (lf 14832803989)) (node (lf 3285391) (lf 828753600967917590) (lf 3285391) (lf 3285391))) (node (node (lf 12416360585) (lf 85767947190300) (lf 12416360585) (lf 12416360585)) (node (lf 855787295844221098) (lf 1117009263874179144) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690018385) (lf 7674638242969750470664) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 855775192826560544) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293661) (lf 1026926274868150312) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295867525) (lf 1026937270387376212) (lf 14295867525) (lf 14295867525)) (node (lf 1071984270166769830) (lf 738667307118886924) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3162463) (lf 7969930278730879074340) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79174032212100) (lf 9329000488) (lf 8191246185913173721150) (lf 79174032212100)) (node (lf 59926672416805) (lf 11543593004) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448523) (lf 101166210785318) (lf 14027448523) (lf 14027448523)) (node (lf 13872496543863466164312) (lf 7674593213570546450452) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11879456909) (lf 6040502283) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 8265096210403906191418) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 6125012661583527231496) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 999900282413105174) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 7822338307344378200092) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 125351439925320) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1013431976714764496) (lf 8560145008904202862600) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391803) (lf 114361557975072) (lf 3391803) (lf 3391803))) (node (node (lf 15235080355) (lf 14227767336) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 125351439925334) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080093924) (lf 7305658327697637818380) (lf 136355080093924) (lf 136355080093924)) (node (lf 3228009) (lf 972878685722574886) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 7453277332776530870314) (lf 1597573)) (node (lf 125355869642884) (lf 11543150636) (lf 125355869642884) (lf 125355869642884)) (node (lf 99135754527527676485877768) (lf 1117015860944126048) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676941) (lf 8191210129628363997196) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552835717) (lf 123154362794036) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 1008918473160097844) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556881) (lf 1103509466953613406) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105533) (lf 7674755343157132083220) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 15435874315) (lf 14161240211) (lf 14161240211)) (node (lf 12819308695) (lf 8265060184905422045248) (lf 12819308695) (lf 12819308695)) (node (lf 1810525) (lf 6272631650169745866760) (lf 1810525) (lf 1810525)) (node (lf 3195163) (lf 1044919782924877850) (lf 3195163) (lf 3195163))) (node (node (lf 103914386186381) (lf 1035913683048022044) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926222913568) (lf 1035940071327088716) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604257418583777316) (lf 6124985642184786214924) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3408201) (lf 828753601907441700) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 123154362793995) (lf 8191210149419573297200) (lf 2483134469)) (node (lf 57727649128487) (lf 918828888023990316) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132458688525) (lf 1103490769484300296) (lf 51132458688525) (lf 51132458688525)) (node (lf 974947) (lf 8191029990041315360788) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 112159514787912) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 704564) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (node (lf 2105593) (lf 792716001010778134) (lf 2105593) (lf 2105593))) (node (node (lf 1252017190627065862) (lf 6862963500321660567580) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 34638576050203) (lf 136352327729216) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 7674593206973476683784) (lf 14832738461) (lf 14832738461)) (node (lf 3309861) (lf 8191246166121964421146) (lf 3309861) (lf 3309861))) (node (node (lf 6375596059) (lf 105557411659816) (lf 6375596059) (lf 6375596059)) (node (lf 1663171) (lf 1008922871206690900) (lf 1663171) (lf 1663171)) (node (lf 128108608643271) (lf 7674521151578461880332) (lf 128108608643271) (lf 128108608643271)) (node (lf 3473749) (lf 8560081973902582349860) (lf 3473749) (lf 3473749)))) (node (node (node (lf 581639) (lf 94567060045864) (lf 972886383511928902) (lf 581639)) (node (lf 102815948431523) (lf 1008900880974168108) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 1103478675795738646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 936830091722489876) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 1008918476045942860) (lf 1187857) (lf 1187857)) (node (lf 35737416605737) (lf 16643981364) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 6051207670890045292552) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 8191102048734865047574) (lf 3350935) (lf 3350935))) (node (node (lf 101165137297544) (lf 837755298638151708) (lf 101165137297544) (lf 101165137297544)) (node (lf 855786745484361882) (lf 7114244168) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287299617) (lf 855785093397463048) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522861) (lf 999890383049900064) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 116553870278696) (lf 1335331) (lf 1335331)) (node (lf 116561924341892) (lf 14227947604) (lf 116561924341892) (lf 116561924341892)) (node (lf 57731273498697) (lf 855760899175350284) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 8781695104366632828964) (lf 3408225) (lf 3408225)))) (node (node (node (lf 352267) (lf 1138728) (lf 8191327250706466537534) (lf 352267)) (node (lf 11068532859376786292772) (lf 12482723892) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 1103509463195516966) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185305) (lf 7305703368091958116372) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14027202705) (lf 704523) (lf 14027202705) (lf 14027202705)) (node (lf 3959857203) (lf 1035930175722405946) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 7453178234893030866952) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244303) (lf 7674737329858134196246) (lf 3244303) (lf 3244303))) (node (node (lf 6862900449933387776138) (lf 8412634117704157593628) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953575611) (lf 868424) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214430691536) (lf 8560181037701221892104) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3522875) (lf 909831583300042784) (lf 3522875) (lf 3522875))) (node (node (lf 1351717) (lf 704552) (lf 1351717) (lf 1351717)) (node (lf 113263053914246) (lf 868438) (lf 113263053914246) (lf 113263053914246)) (node (lf 16644907238) (lf 8191102043237306908684) (lf 16644907238) (lf 16644907238)) (node (lf 3457387) (lf 7453340380972290916390) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p33223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e02c91fe8dff02fc37d86ff1046204c371879723ff01bc00383f4a3fb03dc8fd4437811210da8fdc065058e03728e4c089239147e60de807d231547de06480db05e947d601b80928e0702fc38191f38fb6201c31751f181920be28f7d1810ea54776075846b23b947ae2318059077247aa8f6c05923d710341fb51e7a3ce02fa8f4c08705a209ac0188483086d479e37f918100e14796003806e8e0b1c1405f51e380b205028f0c0c501ae0bd28efc60508554776124841322e701648b951db817e1c04402878506e947662718144a3af1bec05f51d5867e0dea8e9d13f0449203e415880f0ca1474602c8239007601b28e7c72300e54736074823d056645228e5c39905d547261df8436a38f156c24d51c58362031406b837923870e5c17c514980b245a43ed87490446003c0029148a2d30164375871922d147064028784a37f09b41785153802a02fc8a986ce8eab1f6c3aa51bd81b612a28ddc55b08ce43328dcc1ed05511e763c4879ca36f0e9417c47258f0e1f6c39247418e8202fa8dac04d051a46ce0f682148dfb1bf405f50cd817e126c86686faa363460c0ec51af863a0ec28d6c05901c2023c03791aba3021bca8d4c10d027d094e19f8252a34f148425985430a2d467606b919ca34b01fc12951a385be0e7a3bbc82b0eed468602c80e9036a076409f919f8e2a1cd28cec0c505f1465e07b919687ff019c23c83bd07fd466e07b829705e1466616382f8a2f3020c07b829722f11b6e36d87b68db31f6c36c5197852e0bd28cac67923271a5c40b882b10511d36405874c8dc31b843e044ab8956158a3e6c82b0f99206640d8818a3231c0c05f47bb90561eea8c7c66705fe0c428c6c2ff061d462e0868144a31311f406e41f78cce0bfc0fb51878b4e08623a8c255017e454c3a8474f90461d3a8c2c1e90b6e08aa3a2c8130e89460e39a918190261b9a8bdc05d047a45ea8afc05b027d051602d80bf22be05128bfc0f3017d07de18781f706851dd641a8774a2fb199c187912f0cf145ee01c806c8de320943785139a2720b9a8bcc04d01451b4e05f86ff0da61d141145177904a1d428b7c05d22dd45760d9818d017e02443a0c6fb10461bba36fc79d0db702fc36f87048d9b1d043a486cd0db61b8c3cd915ca2eb1bfc05f5173817e1bec37f86cd0da61b8c3cb915da2ba01c28b8c8130f2d45be0f48224a2db0ee427183faa2d7284412889cea2d301b4001813ea2cf011c8675165811211dc06e5163a2be02fa8b0c6d7017d1c564098714a2bf1c5440986fe8daf1b5c38047658db61d928aec00707ed1c464118710a2b7082c50f515980b600ec074913780da1c8e05f91370dc51c5e40287228daf1b5c38b813ea28b45143a05157837604fa8aac8230e811c7e412871e8f27208c3c95153904a1bf28a8c6cd229f1cc40ed514d817e44dc3984183810a060a8a5c717100a1d1a8a4c13f00da451e388914590461b8a8a1c7330e132094384421f810e087a870c08921c1450636d87488ff720ac3fd513f8e9202fc36d8702843f0b3c1334217842e007410f4187810a061a89ec1e90445061e08b8186a2770b9489cc0bf0ec244de41186faa26b019c1de8402a267007c0188214a18f01248634827904e1a5a891c085030d07de891877483eb07d40fb865c8dc31b8440f513182de064a897c8170ed720ac3b5512d8d9a1ebc24b512b8ce60fcc27346878cd21b1c19b8686a25307bc01951278ac21eec41587dea24b075c1ce5123906a1da2871c3110edb1a5c871876c8cf7198433d47bd90361ef23e5c7cb106a1c9a890c7d30fca1df288fc7b9223b20d43e5511b8f9620d440a51198f721f1641a87c4a22f1cac88ac81b0ed9444629f9110a22707ec1688264a223025c0d5510f86d21ab2886c2cf04c5442e16682648fc31584255c81910361f82250c4a1019212aa884c6bf0d09441e33284f1095e130a882c01b005e0f7a881c35906ba021c0f682cf04c944060f6828b04c543fe1bf8358885f0f1421750fd811211fc1e28436a1f743ec6c4840b1af543ee20a8d8d081e35e287cc2e70e82208c3b050f786c60d7287ac0c5019215423c0c1cf0aa10dde15a82e906ee1d844118780a1e71b0c878c3670d59105620a84091afd43be03383fea1db1e64875c8050e2d16fe2df865ca1d3033c06a8032a1cf198c2cf90e58d2e1fac871c81b105907be0f781f10cb943862408436a1bf29ec1b18b12a1bb122406e50db8a6e117a86cc4630931435e017813a8faf208c3eb50d58cd21a1a869c47b0951434603080fb00ed433e0308076a19b208c3d7442f811211fc21750cb8ae215ac35650c581120efc86250c988f212a2863c06101fa01da200c06108f21002862c44708ee10ba861c47907fd430634b839b105220ac3c550bf8a7e0dac35650bd8a7e1ab285dc5250d1a109430a851521731a5c3e58835104d42de1688266a16b07cc13150b38d1a1854212860aa163198433c8599215f205c3f4c82b0fd109fe13f90ad8d2e1d6c405882ea15714dc35650a98d1a1494212851aa14f148428b50a5822a047c0d450a3823e060284fd09f17a642862798bf2a13f13dc27e8bc4a13b12e425d80329657185c5084b178a421a342a184b30a292c5658a84f709f22c5a58acb150a022caa58dcb2f166e13d458d46778cc219da84dc3f30839) (ReplayFast.packedGroup 6 0x169c30052a187521ab294fd1ab01214a763db849aa29f1c448a7529b86d606b294cc52110194a5e16582f0a52b0b2c17a5293857a45d2948c53b0d594a3e19f81bd02e54a361d282c905f14a2e16481d1242943760e890dca513076c04892878de21cca942c3c307c54a0e112801307ed4a0615985b10c59437616b90dca4ff1214202527d8e161bca93dd18303b549e61de9277890a43ba8f1d1810e161c548f1806ea4eb00dc036527385fe0d02938c1db0e6a1c5409f526f8a761362936c031043549ae2e18406a4d305048a5822aa4cf11e425152658b4e1a04300526385420a7c35652618b5a17fa92fc3bd21dd497601883e083ef07dc09450f9856616c487c8224a4b7138c0a052598fca453a92bc56d095149560c4813aa4a7008c10a525184da029a927c4870809472e07584172395493637191550445492e22c80a6854f121c06e42a3854e1aa41515249a1ca1672920d2410ddd491e2d383e2a48b1f1c3285243a23a1452920c71122ad48fe08681b3247b1bcc38a915ea477023c90bc6f3230201b28fcc0f908ae029a8fac3bd07c547b63aa8254a3c704ac2788140a3bf1a5c3c7839c87870f0c1e0865ca3bb0134150845d014d475e13680a2a3a701b48e6d14722ad472e2348496a38f1afc86a51ad8dc64616388915ea2db20b43f185608e8301ec3a0515d80ba474a369c05d0da54566071915ca1af014c86b50fb8102477236fc46b0dbd1b3602f86cca14f06d48ac425380fe094a58dc467238d2c5615a91ca906b02048ef4833857e47e2418c05f230920be236916c905701ec8d648298bb643ea412cb15163504fe0da813e80ef019c03b482380ce485a40dc1b523c5204e0da91cc901711948f6480980f647d20fbc68f03ed201e0288214882b105c20a407180b201c2036c05900d901be02c806e80e70164039460f8d16183a305c68b0c151836345860c8c131a2c30446078d16181a28ec68d0a39146634685188a2b1a3428a459b8cc6166a2cec6630b3905ce03e817284470174111409380f6024a12ac07f04a905d603e817482ef01f40bb43f780be0fda047c07b011d10a6040842887eb017c1fa43fb80be0fea1fcc05f07f1089e02e822684570174115422580ba0892114c05d0451050602d81408287016c0a144278102109a048c07b01210c4e33383128623199c18843158cce0c52263c665098d132e33284ca8993199426444c58cca1312187c667061d096603f82588857020421546798cc219e21a0c68f0681146e346851a8a2f1a3428b48058d1a429a1a3c68f068d0d16347834486871a3c1a1467d8cc219f2261c6650985095e03f82568b3f198c2cf45978cc6165a2ccc6630b311fae40d87ea900320ac414475790561d5a394c82b0e511b4640986d08fef204c3fb473d90261cf2385c8130e151f9641191d68d97208c36547a3904620023c8c8230f451e3e3c8878e8eff1e443bf47738f221dca3afc7910ebd1cbe3c8872e8fc71f943f147d38fca1f4a3e3c7e50f8d1f063f287c08f5b1f943d6472d8fca1cb23ffc80b0ffd1fce40587f28f57202c3d547a190161e823f6c80b0fd91b7641a86dc8ff320d43fc47898f1220223dbc7890f6d1f6e3ed88068e7f1f6c39f47d9900a1f623e4c8050f911cde40287368d9f2094367473b904a1cea34bc8330d2d20b64188696905320a434b4811905e1a5a406c82d0d2d194640886508dbb203432840158dba005236ac6d500291b4636880148d9f1b3c00a46cb8d9600528d8c0e900b246c291cc33f037a0aec1ba513d80ba44f28abc10d00b6455a917c1b3245d4636333918ca34f1a348d35113810e444a885c08722154436043910ca21319a48845101810e4402861c0672185432607e90c88157020c05540a78106029a2d5c66b0b5510c60448430886b022421a423580ca08d2135c08704d5098e043826284cb021c1324267810e099a85ac087216909a604382688d0719a434144d98cda1362052c0830149028e04180a28153020c05446858cd21a12344c6690d11428e04290a2830302140c0417f810a05fa0c2c0850309100e0338402880b019c20250d1808e434291bc0fd22cd48d636086aca467187c35651b1a36201b2918c26d042948be03e8107031605ca916c457094945ee140876f0eb7202c3ad46e78dce204c3b191ca834f03ac8bd41a5834e1aac0d2519f837a46a48cf81d8a35306f402e91a8a457169c1f0517f8f5e1262203c067080d454638a87828f0f45a41d9c7db0f0d0eb61d9869f07591ea63c487a88e3b208c38e474980f6039413a803f011d1b6600a86d90e911bee077808122fe157c8a886fa827f041409f52298556489e07b82f8a44b0cd417c5223810a072c90a5221841642c290fc1eb043542de0f582188f0b0cd41d74701810e42da05fc0bf0e0220143c28378a43b154c0ee521b8e0202fa90cc151066545fe231917ea42f03fc23c80dca42b03fc909c47b01b91d063a08092a4230b2c17c470d900a1c3236bc059017e016436b520f84da0b9a906c3bd0065482e1cc81d8a41308f48a4520780fe0512896c0bf225a1bea902c7930dc51b7e02c80810dbe47aa8ecc10d03764762901c4390949477e1dc91dea27b0ae489e47a5904a1e92900c087058a0372219c089086547fe02c80bf0df6208c3718071000a474a8f2c05923c9)) (q (ReplayFast.packedGroup 6 0x1df648088fd0d821ad4313863301ba1df42928527172e265c24f93e08efb2ffc321863d0c7e4e2452d877d172e188c9f6477d8c7a18fc3be451d920223f436086a90a3a1ad4313863301ba2ffc9f68b970a4a1df6212861510221ffc303451d8d520dbc48088fd0a82153406e842397fe42ec5cb849f27b60d0c3be87d30a2e14742938423132e025c86d477b8ce218fc32086430cde4d345968bfd120223f4360863d0cc21ae435b85410a9e1534313863501ba2ffc3bd8b0321660d8c1b28abf14b6265c30b85270d2e2044413878f0ee61ffc88e830f0622182428b826f03160e7a859c30517fe240447e835706b209340b593eb172e42a485987d18ffe1f429f5c0dd093e4fbc13280990c464faa9f7c0dd005a08c40c083330656025c0a692ca8ef72ffc85d8b9727da1aa43118a5b0ef605ac0b79111132d4fb624f8bff27b61dec52d809927d7472486d53db82d605bc4cb91c927b54d3636083830d6e189c5ff93eb16064d341b48367132e296c0b7877aa69b1b045fe8383275e153c35b86350a9a240447e80dd17fe0e5c2a983b105de27fc55f8a5b040a185c187934d0ff21da29f5c3610f094d365f98b2d11fa24045fe93af0706153c2a686b717d6189c31a80dd17fe181c3048425049a2e5c9a68a5b04a22c0c99dc36126754fa6031806102c11f2e0328235005203720cac7cb03294f9e1b086aca1e31b2487853e589720f829f1c5830b2d4ece320864327654f8629c857aa75f0e0c9d753df8f5a1fba992c5ab00aa4c929eec13125954f6e29b849f012e4444354845ea7b3013c05553bd8cce4ef29ebcfe11fe618147fe53d58d8e142486a52b5a56a01c29e9d0271c3209c481c53d18f8a13a29e7c50b21a94f3613a8e02a797081c2cf535fa6be158a328c6510f82130a9e4c53f08bd391e72c8e47031a36929e3c8170ed6463a9e2c083010e0aa4151862127414f0e3f6876ea7830da49cb53bf9caa06346ce53bd8eda46329ddc76b23194ee62c18598a76f109428a53b5896213129d9c4c506224ec63b987c2a75f1b0c35c45bd8b7a19729d6c36701060064043802921e64eae96682aa8ef7185c12883470c121ffc3bd53a990221fb42cb53a78ffe18229d2c2a92747033406082f8a5b711ac96d53a1803200a410d5393a60618226efc68f2711373e6e793931cb6063c6ef4dcf9b9e3c629cfc29905e94e761dc9356a73712a422f539985fe438a9cbc083010a14e40d546e18dc213129cac0cd01820bd2724d3230985373e72481911b9d4e4e0c5818d1b4d37960c78de4a7230b340f98234a71f0b1c9c1538d809e029a9c5c63f0c96139a13dc6670ed6200413d8314a713185c12888270eea0d029c3c1f903f619729c2c07f056246429c1c1eb04694e06994836b01494dfe02e81e10d954df623783b90b6e0fea9bdc08108da1f929bcc2491ff54dde15f81c522e94dd607280ef194d4dce2ac855f1b154dc607b8289014d4dbe0e4835302fd4db616282f4a6d711e42525369858a0a140f68262a6cf42bc33c53658b061672713ce2707e94b5e232840d25ae0fe29b1c037087a02429b0c513084d37c615882b31be14d7e3f1882ca6bb021c16780dca6b743146d55359820a04346cc411d823a448a9abc6cf0dc947be8f791a4a6ab09c40f491a4a6a7169c10d535180aa00ca0f1c1e304e646929a7c58f0cb94d3617783670c460264154534b8562078c1378254a69311cc2d783f6a68f036c0648235003a433a995c47f2655458e0da916302854d161a9910ca68714a42b087df26831eec265533f86de09341ab533d853a0bee07b80a685e70bec06382f2a6770df41828356a67314fc99bc0a1035d4cd656f89c90bd22b52999c4af09de1312998c11102fd4cbe39487dea65b0cec86a532b878a101a1f3c7eb0ff90f761ee801f07cd4ca607c80a6a64f013c2279325877e0f7a991c7c110594c862908562a63f184c97a460b904e1fe4305531d90221ffc306531b8cae16ac02a83c107bd4c663bc9115231d4c46279931109894c5e396882ca62b1f7c2b053138b1a00ca988c7c1261f207c33d530d8b1a162c01952f18a5a4bc2985c4fd09854c261b186aca5d3148c9745307826a13620cbc127032d4c1627992f2a6071ffc408530182b606a297fc6970c7a19ea97ed1930ced4bee3d587d0a5f30bfc1a352f783da099297ac08100fe4baa979d1930cf54bc603e807b03ae0652977d1a70f9e4bb640c867aa5d7160c30652e98962146a973c05d0f3645c48a092e5a2ea002c11252e3810211bc3f252e18036085296fc04f01494b76028821aa5b70ee420992d987ee4b5e9028070a1db016c271882f21da050296ac03d00b6038c968813f25a71c4437752d18322023a967c2b507320dd2966c66b0435476e15a839923b54b2e29c81ae9c4f48140374e219c4e16dc71052c9859611f431b52c7810a153406e92c580420602961c1c7022e05fa2bec57d0d3a15da943c08f250e076a960c0fb257f012486752bd873206dc8d852bb8382457a95cc2f501b6129236cc6d904494ade07f82f48b93172432e43c98a7a1ab21e3c3c9078e197295ad14504494ace16483a525494ac61e183dea55f11e4203524b853a492a956c3a305ed4aae1b582aaa55312c428a52a78a86076a926c1e1249a474291fd23f011d4a9607f82f8a547) (ReplayFast.packedGroup 6 0x3942666c0d501861292664c10d036a03a421c84571b6233160c68e24986701840328cc701a6030c15f82b3199a46dc664486399aa1024669431780c2330c0308cd71b02018403181610ada334c283943f23363314012801707c616846658021097a01840328cc71866034c061865d066a0c5c17c8ccd19920e6411b88629b030184a028cd68acb035406180610aa61c342b28d8128ab12a466954538f3245c48759175001205026c0c5530d8e3604386856501aa030c030945309523592a29c15b0aca018406a80c30e1a12a46c454338b06184c2cc54218b1216aaa0ec03f22b14116a0e8d449103034c06186010c420bd2435c3f104491f8603e91588acb1f842b2815b2089159643585db0fc21c3401194330822220433e881f0fc615942b0852d289e5082a28c2bf2291508606a80d30186019403184a91e1240347eb81b5007608e48d8839728420194806806310263c22440d433082221ac3f0870d0d8e03540618065004612a4806944f1fae08e4440544f8b4e4b72a19c6c71b021c3406a80c300ce513a435c7e1208a1c3406a80c300ce21aca19841b02b6513e2549082a8671b1c6c0806702b64232435c41108261f84822870d01aa030c0ad84a9212d1f8638680d501861f844358413280312a475353438ed60c52435c70d01aa030c033886a8fc31c3406a80c300ce1f84435c4a91d2d1f86386841127fa21ac3f086c70c011f860328e770bb61b1c1ea85a71cda08e444088690cfa14ac3f0486b88224ff40328e77233639b411c886aa4fb009400b866d0cd60f8a923c1b51b2d411638680d5018641142548e88a08b018c03081670d8e41128cdc025002e491a435d34310d540260d180a291c3008400b819d02751c36363806700c223843868d61082e417c8048e87208b135428650098e1a3e327eac12b097e14327c6c06300c2048c0af4f3f8b4e5002386c8e101aa034403380630e1a1544781470d91c2513c06a80d100ce1c342a88e9a9c4b00dc91e80908e1b1b1c249849111c22474a19850d097e0344033802100720414a028f8d036a3c6c712870d0312062c0c08f3e8e1b019403390090072034c095870b0e1a1cd437481d923a2069c1cb8fd52336411278dc19124f937466e88f1b031e37826e8c19103163742a19c41701aa0344a19544f81aa034448e841702b650ce2a89432a89b0a6c1785449857e458a6c9c6e30e22050a48ec6c7123a360628084f512052476470806100ce35f4420806319d2123c24980571af6056c6678d0f020a06d48b0806500ce018469d82c1057e36043598d6e91c31b1c204840b124619f440b87bb11c223bc294910711f9238624888e1123a1b1c1ea8600923b102c204840d091e124c0308d931ad63644a1e815b19b20414030840b00ca10346a2943d1082019c47e943b07e606d448e94470bae0afca24544b8d8e1432a24c6b31aed511e02b9160a88b133428654438772109aa20c1bb231548be0688021030242f489143418962130c3dc911d0eea145c0c5922f03b20dc41a0542f902e502e3b5830ea807082c8c653c7a78e19f2660ccf5198632840c68cc099eb500c653818f19e9500e0c8818b19494ffe3f4820d0c36167a93ec09124fa04aa41dc06100f6020441d8cb1089e358a363d3ff285e1b1c88c868111a6142406980c300ce0194a058ff110f60be4a01540b81a6030c0328061004a005c2068d3707c621ec2d382f9281550fe033806119b2102c66752d98026001496c543d80ce018c0308cf3081633a2a1dc06700c234642058d0ea2330ce488446c7867650bc28486c70d0a234ca1d85f5286e048c477942f09da4462a1dc025002e0f8a9e5c61b279550e6257912aa233245448e88fd0a5212bc8959119266550de030806302bd423e01280170b4a0f8a6c9c06700c2364c84784191af9364e206840b1b2550d631086aca867019c0308d8f081a422aa18c4af098550be03180610672059aa16c2f91aa53e8e033806500c234ec7d182431fc950ae033806500c2102420b8d3a9f4b01940308d3f1f4a090c7f3542991a613ec48a5427846e08e46ac5425a7860c3aa11c23d10f5508617c904ca83f019c03180611b1e33c426f8d7ca83b08dc6ae533986d64ce2a0dc3f310d9506629e853f07bd505e683823f1a11505606980c305f1504e12082491ea550467428cc9048239c2a07d3b1231d50360328063071a0c141994d2b80ca0184a06940f1f4a0904695540f80ca018411d82471a7d503603280611b1a404411c8fd8a817348c11b8d4ea81308f411c8fb2a7ff0ce4a0293fea80f16242ea540581aa03442a8540380ce01846b0823d2061500600b802304354ffe83693fd81aa030c25453ab8d4a4eaa3cbc6e90f3210343cb52cf836e4b3a9fdc2b322b94fe63668224a7ef09ac13293f5860a4fce1b18358a7e307849f7c2c104494fb68748406a7d7121c20353dd9eb210347ad53db9ee608f47b05389889e10ca85ec365217905de2898176a69b06ec0868140a663016c0e19190879b0f3432e50b3857208aa6efc0f5219d1df60ce93308ef7127c2bd451d86d606ac96581112245108e3388beb0cde19c45fe86430c8218f431f86610ef60dbc1c98395071a2c0c28e877d0a82153448088fd01ba2c0c5ff842321762e5c3118a5b1bbe148c2938bc5132e025c88893dd2245))) (q (q (ReplayFast.packedGroup 6 0x30f26a4c06300ce3c14032900b1026411c06980c3244934a611c924c9a07030c06a84a5087238fc18b883b074234042b586c1004649f4a27845508ae340c68f887a9a4f09d490b88089a3f0b6411e8fa29a071ab4068806700ca018c68193e707521df47f28ee71ed638247db8f2f01d200dc11c91d29a07019c03294151fca3dac7048fb701d200dc8e886e50de22024048826d04e606240c6901d06da0d347974d018d82019c8458417210a385c2bc43a1907638fc18b83a10d8233f62bf8cf9804a005c26b8cb98a6e0f7a654c06700c235846b384091ac90e8641d806300c2059c06a80c307421292445ccfd10870d8c0bf43f18566078413a83f09073030c00b900887e31d0404983f10de61d14112483387524a922b8c23727f50e8671f831710763a9422a927d21960e8401080170046201c96e836b07aa04ea1d0c565062e38fc41d8ea50872111c22b845524fa0e842b880d3018620e417c806700c220ca41cc3171c7e20ec7528439088e115c22a927d0742432c06980d10186008400b884306ca04ec96388389087115c68f831701a249f422a8e3f10763a94865877d074210e42238021002e20e409d836b111520e6032806126ea015c09a88431072350468a8d85197234b468082b3010211aca0e484380ce01940308d3b1a1e32cc6938cfd046e0634421483980ca018c030840f19e6351468c8d871a06137c15981b5010211ac8c545718ae215ac9f38ca9107215ac01190f1100d32a6033806121960ea4419cd5d1aa6103c6ac43a1a4fa115422b8447087238fc18b883b1d4a15c42b5856501a2019c032806300c2008ca278d4927ce20e486583a107521df46a88d531a6a35646848ce51aaa32bc67c84df08d6038c4194839872e0b6441c8367055920e668f806126ea034c033806300ae008c1318839195234cc7568d2719be341469481b51be211ac8a64ead80ca018c030803f01261bd437b87370eca0b9411b8d0719c237c60da81dc9a67019403082b3056234ca654c06126ea019c032806300ae32cc6538ca9196a32ac6518df1036a08dc235913a9a3f034c030802304da098c68f8ca904de32b26a4c023062e513c93e845508ae111c71f883b1d4a034c033806300c24a948658ead06c6352444588fd24aa09d46938cdf09be34b26a4c06700ca018c03080571aa634d46ac8d0919ca355465781b509be020423580e3289235441a5834919f2352415c918a9d5b0c5c93e84551c7e20ec75290cb01a64a94011944f08ae018401080171ef20f5409d836b04c6222c756806111fa347c92ac06700c6018465c8cb309be328a7bcc3390c01347e13882751a3d3ab66578d2104e63522752d41f11f9385e012801708a6135c1ef4c3d88aa129241dce3f062e018470b883b0ada30f241dce17062e018441d8c3d82b635a241dc3171c7e385c7528f790aca034c061806500c601842b4856f1d5a056c2838d3719ce30f46858e7d0d5a238467d810d10760ae415f82b31a96357c6a78287255920ee0308025002e0f7c21c883b00ca34dc6b5919b1a460784078806319ce06d423280d30186015c3f281450e620fcc0ee915d072e08dc17c8d4ea11f034c06182f49d5b0c5c70b80611d593de6030840b1d5b056c6b24ea59c2e0c5c033806102b6358273dc5232769385e71f83170aca019c032806300ae009400b8e170ada15a42b78e7b01d2056c28383e31cfa19ac35688e11d3641747798f351fea104c03e810d20de466c7e2803b03c2474437187110d960fac40d4e9b802e03a4033806500c6008420684191dde418c7f881b523363f0c8e886e90e6e49540ed4e7d804a005c1f1861f07bd39ee033815b1eee10347ba4e179c2e056c7bc4e1780ce385c0ad90609c2f103473d85730aea141c0748063004a005c1f183df0cd6187c21c84570d5a056c4708f371dee385c08681bb198939ee0ad906c9cc749ec8e84e5184723f1271fc565122922261b5888899af190c1884cd5a89e335c4884c5980ce0194803942b200924467e984171fa112d625a84170832423225ad0830836421a18bc56500ce01940308025002e0c5c73a8ccf19aa3a5c20c8e9d18b212d41f085a71c7d12d62b2831700ce01846678cd51d2e106474e8e87082e3a643408c59123220fc07680651cea015c72883d511f212d44884e5180ce018466784191d3a019473a919b1c7f335c7354c59862e019c0308ccf19aa3a5c20c8e9d082e3a640768c591d36018c71c80651cea15940618025002e15a42b78e5d036a141c8cd908f07c639ac35685950076078411c91d10dca1ba439d8737041e076c0ee826d03120e5c1b680a31b5206341398e4b069a39ea712c5232682205a25ac6710cee205c40a87e90f8a4e2c273859b096a12dc01d81e126ae47426c0c50707bd33560308067062e3a6c0318cc999aa4ff218bc0d501860c5c2068413082233247558ea724ae3ab2664c3170aca33249fe840d1b023cfc7364d8180ca39dc66bc23910e5332618b927d082210342b280c300ca018c01280171992335c71d8e771d4615a42b78e5f01d206d4283919b211e0f8c73686ad0b2a00ec0f0823923a21b94374873b0e6e083c0ed81dd04da06241cb80a306da36b40c682731c9a0d3473e4cd780c6018466ac56d02c1332693e80631d523a9471f85751cc6333422a8cc9245e) (ReplayFast.packedGroup 6 0x15d43568025002e39743be8d8090770344010912310730d940c0477d80c2019c66780631c7203a40e1855301a210e422384571d2a36a4040846d006e135c725877d03060624944477d80c2019c66780e901a6030c02b833d06c20d8c1a582f71d1a476c73f44d781d2135a2b2d27d0742078c06a80c300ce018c01280170aca1df461e883907be10e422b883b1d0e3bbc70981c3107a12a241fc773062920f603080671ac203840318eef0aea3dd435688e109ae3cca41dc77d004a005c41c83df088e30f42b2806124fa0e840f180631076332c6738d6309c64ff42ba86ad11c233ec28988f49077078c3be8839074203540618063082620f477c84e3107612a241ed43708261df4012801710720f7c2238c3d0aca49f41d081e300ca018c8cd93fd0aea20ec35684e311c23bc476b8eb11d9a144c11c8870907713b428588e7120623d4712867c90730e8426a94368efb0e8403380610efa13546658e87081a3a223bec06103c60194031877d107235947798ff50826070c271906f23363f147bb803b047203a46c9806c9073078c3be856500c215042068d0b0ab620e4360857a90730184031883919cd1df60f180671d0e41747ba855b00c2019c6b08e9b1ee9159693e83a103c6019c01280170d4e1a7426983df0a6e114c226922f0efa159482e905b1e66144c482855b1ee91df603086a7004a005c26983df0d3a49f4917844d08a614dc6b28d6319f6144c482855b1a15159601280170742134c1ef853f08a60084206813b1d110e862b28025002e0e842bbc5370a6a0f7a2b5c6710cf50e861d0856501aa030c22984a289af043466243a18aca078c2a0806700461df42be83a10ad6316425a84d721063e2c2ad8cd489af019c0319429082e3bfc26b84dd11cd0e862a0857d074250a426d84d711cd0e861d0806500c6008c41d840d201a3c24a2784e31fae08e4436456583c60194031806100461594431877d107e23f423883a10aee35646c48cef1a8203cc15984e3107a513c9988d2d2282078411b82228aef23f42a080610812136c2bb886b11f123f603380610a82018c6bc8d7b19d2155c26e857711f120fe033806311fa316441f84171dfe410426e8c94907f019c25a8c590a82018c011908320863c04233823d0566513c48885771f16156c41f90a691fb01940318411081a40347848ca92099218e2b281e301aa030c03180570046218c47e8413082234046818e3d1dd63c3c075823d289e3b4c2528ec7007610e422b81b907e23702681c1e30bbe23f2680c06500c6177c76e48fd83c6019c03280631a02401c47e8ed89a03078c2b2886301aa030c033806300ae008c6808f011c723b9c20d80eb047a0acc782944f094a3b3c7618447007606e477e806d26f61b8a680c1e30aca019c68088fd208534061598863047a03ac0f181c3229133f633c912f062133e6075823d05661f940a286e3000601b2654c4e3192b08f4436486383c6019c031806110c635ec2ef8cee90c7078c033806300c2218c67488fd89ba23f2431c4db11f9217e2ef8cbe8efb019c3be885f1d32105c74b485f88221034751477d80ce01844318cce8acb078c2b2885f07521df2435c5591a250ea61d4941490bf1a7c2a080d5018615e425445658aca018c03081668efb019c654877d08221034835477da0be105c82e43a180ce018418b8829074210246c6456583c615941d594148bbf138c47e4565a4fa150435685790aca505218bc411062d15969fe8061074a177c3be883b08120cec44085649077018c0308d151b1233bc2ad883989c623e23bec47100ca018c02b840d08223e548068f0920f603a4271883d2891177e9fe80670ad612d419d88808ad71504033806300c2343c6bd937319d2137447c4565881e10446c643a180ce01844148d90862f1034209909683c70c5c71f883b0d8233e40f1857f19f249f4360806300c230f4356816701a620ca0f1ce3f10761b040f1857e850f07a48ae41e390760e8414384110826019403181e31f364054787881320a9078e18b8e3f10760e8414384110ad60194031802303c63b1c7758edd289e08f41598ed30aca20e46e0827510bd1596031841100ca3b740f080e901a2015c1b1877d1d7201f40d991d10dc6455443587e483c70c5c41d83a1050e10442b280d100ca009400b80230bbe3fa47b7944f01d206d47dd803b047207848e886e30dca1ba43a7873b0e6e076c0ee839703c609b41b1820f0efa165479883e1031a115c70641e3831201947f4883906da383419e818d1e620d3481082b903c5177e18b883b07420a1c208856500ca008c07585df1eba513c0da8fa70076090c03686e90e6e076c0ee8399200232541b1834b10723c9c0c68dfc992b0344032877d23a63c9a403d3c30b3d177ea1183a08ad749f4360857f187a1ab2143c3171c7e20ec3608cfd062e38fc41d83a11a021b04033806500c615ac681905f1e02401c7c58c9501d235448468c3d0d5a352403380230752201c7e9803b00ce0194803824101a6030c03686e30dca455439d82f703c209b4143820f205a177c6a9c2b922dd201e14a88069aa320ec03180671a063c0418b83a11f1606d40748065200e15940698023289e3f4c8e886e90e6e07741cb92a51a93204c8214d039076018c03081670742106c0338d031a923e3a61ec0d50186)) (q (ReplayFast.packedGroup 6 0xe402b87c7109f1b8c426c711027d1f1e03180671dfe019480280e901a6030c8e88fd105e20a5c136923f1c4513ae276841f03c603a402b841911f2154c283850b0f8e2134427885d037212bc33881db0cee1cd440a87150f8a04fc2754c5981a24b12619c68110d515160da810501d200e402b86e30dca1ba438887e50e121cdc40d812b03b612fc2a985452895248e22c841f03c603a406880c300ce01940318021002e06240c8818b1246401477f8e231e7a06d4051817f04da0cf4619917905123f4481591d103c20ae48f74c3380c6019c77f8065200a41046199208924700840c480d103c6107c0c08922987f134c1ef4c3380ce008415982bf057240f49b7901c9247062c0c480e900ce030c032806300ae005c6318dd11e463ccc75a80a5036a116c227845d1e7623d404084631e5e24660d382b30e451f1e27685070a162134427885d095e139e33884e70f8e4c3a47cc87b10a9222e1d5888a91cf3e340f1484381a2030c0108017033e210c051445988b206d4031806703723c0c0f180610246332222cc0d50186116425448e1a356069a445c0d3018651323becd1f00ce3e8c11c8fb688b3107c0f180e90072048c061801711f21cd48c0806d0efa222c22c938110b2034c0618067002e008c99c82f5042a246222cc88b230203a401c806700ca018c4708ed918fa04148f18459200d238607480610246018c8e888e102c211662b9845891c3019c00b8023259a31ba3bec41f03c603a401c8735230201b4246812300c601843be92cb11c20584276850b109e217433885ed0cee20743d0841c8efb107c0f180e900721cd48c087330de2035406188e70efa480c04849199a3e3e8c8e88fb69223005c929490581a6030c47ec3ab05e11df635586a50d52019c06980651c2637dc0d3877d1c11239e06980d10186019c0328021031206446e88df702fe069c1b0836311cd23e62a9841f01d223840ed48e785e23822470c0d10312008403381e3111606046e8488b8312030c00b8457014921ee2ad870c908306444204863807a21060718090883f078c091841f27d115de01280170aed107e4318025002e141c20f8cb910f5107e0f1806100ce218c20f8d791a1e03c40318ce9036a154c02b856f1afa119c93888630d920184033806319d206d420f8d790aa6019469d81e301a6030c00b8189032232cc0528439285a03c4159805710821b6a43dc1e300c2019c43185531a1e107c6bc80f110f630fc06180170d5a222c0c481911966029431180a29117078c0308067083e35e4078806319d206d4431855300ae49c243dc06100ce018c67481b500ae49c40338061032232cc06880c300ce018401080170312062c44580a290e30644944441f90c6078c091841f27d2142c03380611afe248c2f6887a883f078c03080630246107c0b0486d807a038c78d441f8bb60184033848d1ac213b4340841f0f42207433e892290c7035406184a900c2019c6bc8d0f10bf217c2ad891490bf1c3448a483d89ba13d427c86c7123111662ba86ad01aa030c22c84a48efb0eac9524565a4f601b21d0c27501250d2e40e867c83c70e84012801706960f7c26a81e30efa035406180630aca103425285df1c7515961d08017004a0d2c03083df09aa1df40f1806310bd0d2e2b283a102b60d2a26bc06300c206e40e18cdc87e301940308d3f01e2341a1a5c43903c61df4238856524fa0e8406980d10186019402b883d10c614dc1f881c309c621b443884131d4e39e461e844708ae15d47508db31cca1ab404080e109ae33e4a248e531d0a3a4c1a583ab05ee4ce40c1487189c6070c2a9847100ca018402b8cd3198e336422385b319a220bc3cc87d90a9521b60f1877d0742159441e886307e2138c27685db0d0221b421087a1103a19f4481486d8742159434081e30efa20f443183f109c6070c29b847124fa0194435886d10e2115c2278e771d0623e474f487180ca015c6d68d9f1b46111c6d5808119f121b693e8471087214dc1f881c30d0221ac438844701c201ec27181c308e218042ff85a70b5a2384032805719f2399c121886c91c3019402b8e711d0239a4417920523a121c64708e8290d7220447a43f18a6e10e4238927d01a6018c71d8c3d08ae15d46cb8e310d5a06e41f888331c6d0fc60318061197e038401b84131c82019471a8057002e008c11e82b307e21d044388e3290c720f43be81e300c6218c27193fd1c75218e41e81e30efa11c42b2927d074201940318863082621ac9fe8e3b1cee070c4738dad08b6113c22e8e9f11ea3a0c47cc08100ae33e2473d27d27fa1a0421c88e11d06220447388f5a82a0eae1d592a091cf018c71d843901a2008429f81811cbe135c72648e181c200dc0328e7700ae005c011823d05660fc43a08e6d10e309b48c3486b81aa030ca00486380c203540619454907b078c3be84710aca0184206883d0ab6330a41ec061107a30cc0318cbf038610e402b86db01e2330a36dc6db093120f603d80811942113c668477d8aca0e840f180670efa20f474b806700c2333c20c8e9d10d61a040318e390386119c07680651cea015c4319175230218042d391d11cd521ae03280671cea0acc15f8e7f1d1a0e94a0a486381aa019c03d80811b524e2474a483d8aca056c1d0477d8aca0e840f193fd02b615cc033927d187a) (q (ReplayFast.packedGroup 6 0x15c0f28c61095206d40748039020a009400b85530ada141c39f83df087221c40f3841f2576387c9598e0e83cf03a406980c30e2a43ac39a86e903ba47441cb82f91c22466c6f541e581d20dd414e841303c600e441e93fd0a0e142c39f883d0ada154c0da84ed03c6041414e806500ae009400b83df0872111c1f58565233621c46258c491bf237fc6f4846b0772138c20f89030e261c6c33e87a50d9e1e7440b842703ce079441785110cde203a2b2c1051c02405c42092d3083d0fae03d80811bf10dd614e8413081a078c01c883d11ce019493e856510f630fc074884f06ea404434083eb00da21ac79f8fa487d71034032810501aa03443718711083e1544807437581d2103493e805718c22414387868106ea474462c437580ae3184206927d0072041437186e50e221c2440d837507d6117422788f520923ee4040937e8e1f03a4209840d0072041402b8d2b1fb201b40f086e30dca1c3c388844f1036424c1f580810d9d241602b8c61081a49f420980c31e7e47748288297120931860da80e9020a069c11e82b30dc64604388915510360fcc1f792e4909f1034209884f18c23cfc7154c61832203a401c8057002e008c09f87130de248c4047484f81d2104c2068039020a019402b8c61109e40444918fd898c303a420680651bf637bc11c91d10dc61c448aa841f10364aec71483f31c3a4fc43598e2c909f1a04074840d24fa00e40828191109e318403686e50e123f52630c86b1f49213e34080e9081a49f401c810500ae248c42781a718b321ac7dc484f80ae213a491c07b124530fe206927d082600e4082806500ae3d6c7cb8c3f1bc601ec0708f3f1e9a248e0f0892323a20fac9ab4c3f987e3cfc7a64c3f80ca3d6c01c805704720784387845d089e23d47c88f6d01020ee49ab81a69247078411c807b01c24744371871122aa4dfc0a083ed0172089243dc1e3053a239c41e85650826103401c810500ca015c012801710f63d6c7cb84d30dee466c1ef8de31e9a113403d80e123a207849ce8f9090f70a74209840d107a078c08284d30dee21ec20f944a90f7009400b83df087203a401c80650e2643ac37886e9108201b46fd8e2b0472466c6f748738f76130a2b2c5770a0e154c206841310e60cd4a0a80390186019401280171eda41447f380e9036a0f8c8cd85951f7208e48e881e10aca1b940c481910e76382c8eb820e90e7141c209840d10e60b64032823d2022466c7d248738826103403288732022204c7cb48738a0e3cfc93e810501d600e403686e30e22107c37286f10aa610340338065004a005c1ef8e7d087221cc9ee900f036a1594420856f031637ec35688431e4921ce075840d0566204c9268f4c90d312f432e485d8322062c6ea483d83c6048c9f4477d873e159c3f1878c8ea700f408281b5247a210239fc0d5018648b2387c0c3004a005c1f080a706ea1654136870f0e7e083a37bc025002e116c61f44eb987a49f406a80d301864a9425284a905ea114c8784459888e129220fc1c324b50dd60618025002e02941ef818910b90bc613a808e852b0a54488429d883e078c033806508b23dd47ac84eb1ed60bc4847829d06ea0a5c7a582390186005c052806718ce035447a88690a72128c43984911f110dd6847829d00ce319c22d88f485e3019c0318ec3020a01947ac8039004a005c6f080e105e20dd4379808f012209b421c89111e96474437287090256151625f83de86eb0bc40338de101c2018c761810500ca3d6401c91810e1601b48e8812b04823d2c25f919b1f1d0bc60338de101c2018c761810500ca3d6401c80d301a2030c01081891ba205fc19e86f71efa070415f92bb22921c6411c83b31e960dd41cb82f104da0a142a28f628def0084068817f067a034c0618067074a4dbc7b191bf0a8b01940338f5903d20ae40708025002e46943a9875523021bdc03691d1101209047a5843924563e3a275c1e300ce018c22c8ec3020a01947ac841f01a200840d382b30dc61d3c38892bb1efa13ac0c485451bc237449b7817f1ec60cf49aa454583c6107c22c806709d606240328f59034e1bac3b282b3047a03ac0618017241e028a275c06700c63b0c082812300ca3d640d386e30e224aec7be86e50e761c2437880eb007204ac25f84eb1f12019c012801707be10e422b80911bc113ae03280671eb208f407580d30186009400b802308323e3c8cd83df07c63d2c21c859503c202441078de104da09bc22d80a31ec6098c9a28365035111660f1841f0072019c032806301d2116449184eb0a8a02e405d81b51db23bfc77387c7034e08f437186e50dda455438487b70efa12fc095800f04451df6012801707be10e424c4545883e078c074803900ce0194031877d200a3bfc8208105034e08f415986e30aca1c442a9881b107a420c41b85448efb107c0f180e90072019c032806308321f1c0ed873523021c2c036877d18b2069c76c887b201531660338063208e3b9c43dd19b020a217625f812a89d713ac47347c78aa621ea275c1e3083e248c42e841909d6105c3e3806700c6009400b8c611e023c14340941910d521764918459083e078c03380631dfe1f1e0829415072e4682275c92308b2107c0f180e90246019c032806300c2057c0b08c5909d6401477f8f3d0f8e0e5c1d2919f20e91f1e03180671dfe) (ReplayFast.packedGroup 6 0x41c9bf42f183220bc20f3c01511ce0a740f185650896104c2b6806500c6135c05c80ad0bbe06e47888edf03ce3cfc77685771da9177e05680b900c6019475e8ecb03ce3cfc75f8ebb0aef08f492644d7882600e42b6806300ca015c26b8ebd1d963b2439f81e708e236dc75f807b01c208f415991368ae71b8c03644d7882615b407484d7199a018c03280570e7e111c6e28db91b8636f40f38471010224646dd44d781d200e42a9887108723332225c56500c6018400a8c35187a13ac39f844b1946018c03080150aca0a744738c3d0ada33c426b847119ba15cc2a981e3007a038c0c8857719e6177c13692868bbf018400a806300ca338414e85b308e230d447380d30186244466f81e511fa33922bbc06100c60194670805703ce339415986fd0de20bc40478cdf04da24422b8c6f30e7a083a1a6c2630186018c0308057002e210c0538cdb089e041c6758cdd077206cc8a9426381a6018c030802300fe01ec03e8ce31946336c148834d04c51596031801500c2159467688e7053a50f42bb927d0aa6018c0308025002e141c66e83df1cfa466c21c8cdf0ae223d4672457180c2018c0328ce103c2119415982370ae203c48bf4571a2aa506c1124565853a00542bb927d00c6239c0f180d300ca009400b8023007210342098f0d1db61a0476280e90a0e0f8c8cd85951da208e40f091d10dca1cec107826d10d63ba413782651dc5109e29184b109850fbe3dd87df0acd0dd629184b110e50d0601e887083cb07842b84015907a078c08288e7053a01940308025002e079493e88590682005403d808b007a039c1ba83ef0d4e1a742bb84d307be466c91784390a7e33d447c80911a0e344468283f18dde0ee49bf43ef83c60a7441e88e703ca21641a0801506ea039c045807b08ca123493e80611866109c283886307de34241f881c3109d109e012801707be39f422f43f183c60a74473883d03ca21641a08507123a24521bac40b00c250ec6c3843d0ea5005614e81e311ce20f40f288590682102c232848d24fa0194030801507e2341c69e8cab1a8a1f1c04086f70d020dd44358d3486eb01840328d07036a041401083750282051438a82b51a661cd469c81db0312062c9b78cf686eb01840328d0709c6350c1ba82b5056e34e43598d4686eb06d40829446802b078c14e88e7107a079442c834124fa0414030805706ea141c2bb8e7d084e3444a1d801501020ee48cd88f507e63414684804103c208dc15986d8884f0a740f1883d11ce079442c834106ea009400b850707be015c213871b027d109e14e80f10872154c23287b70931005673e846524fa041403080571a22329ca1d808107721bdc8cd88f51a0a342402081e101e60acc00a81450f3a070c0e0937d1a2e34343598d1a86eb0a740f188e7107a079442c8341122a177c3864341a4fa0184012801706820f8c1f084d30a0e0dd421385651b06344c65b845d020a018436388f51aad1b1e235808101aa034403082b30a22138c2a88d8a8acb0d04012801707c6141c1ba8427020a035406880610e7e32d4653808108d61b3c65782b30a22138c2a88cba884f01940308d3f0e7e32aa1bac017004a0f8421c80d5018601843a984a91a250d06082806100ae009400b86c7007a0d0468981910ea610e41ef84bf0256213438343418d8e49f42b2843907aa0dd401e807b09da0414032806100ae22046838d351a7a06d40c880e3108211ac1dc88711e361bcc37786f50a521c2c38a86d10e3a1e443f287370252107c180842705620d02440c08b00c21d4c6848d1126ea0acc23588810386345c2b6944a9103015c03d810522c11b1e08280d501a2019403086c70e7e32d46538cab010211ac3678caf056614442718cbb10f715b42a846cfa4fa0dd2363d27d020a01940308d831a7e344c65b846b077206d437b86cf1aae1b1c0a0871b0f3a0fec2d98c331b191b1e37b806124fa005c2718d8b10f61b1c28683d5267a23d243dc6f724fa141c2b78e7d11161ab2367c1b500c2360c235808100ca34fc082805701de1b3a431c4911229216601280d5086d213e01e806100ca341c15980570e8209d479f8d0487df06d40f281e3020a0a74032806100ae00f40c880e310c621c437887c707de34fc1598d568e1f12a4275c57309d51b3e15991608aeb0d248804511836a03bc0a244eb8aea1ab2225c07d00f601fc06980d100c20084011844b194a32b41a6826306d605fa225c07d0102030c030801710864e042258cfe87df1c4c37e83ef02810dd606a80c3094a12a484785730aea188c06980d10186018401083ab0d5a0bdc1b5829b06c605fc67a885883cf035406980c30d024a9444084a90c020bd42b9866b21e107961ba873f03ca0dd414e841303c600e441e806503ce3d846ec8f3f0aca03847a1843909d63d4c1218d2683cf0dd441e88e703ce49f461e856508a623d20f3c1e506ea20f414e81e303ce03840758dda83cf159421c810501aa030c28881a70dc61c4420f81e724ae379a2b2c0d50186009400b8d810945079e0d386e50de200e40f380928a23104c01c810500ae376c7b989231e7e3d1a0f3c26d020a069c371871125761b9437884130072015c0108023124602441388189031e079c79f8f1f1f0e4d147b341e79e923d149b78f1283cb0dd414e841303c620f447380d50186))))) (q (q (q (ReplayFast.packedGroup 6 0x355e30b882c9aab05ac126835c9aa312c468f4d49a22a3516321830e9a87148c2948ac29a7f148c2978529173534f630b8a269a77194c2e84d399b52138c6d84cc5849a3312699c5ab07b24c4a695d3c30629349e3e094309a3f19947244d1b8cf6205c3f4888894fb179c47e47ad8d6a189c30340ab809a02aa1e6c6150cca20b44068a7d0f5a1fac221827311110f2e1e583cc907f20fc34b4a438c26290a50bc6170c2a285a5d8c361060a43fa522cbb10c3618645224bb194de18745d84a438c2e18545214d1189fa340e0938ccc9a03075c8ef4cff89fa33369d98ccc99ef022c15649f5841627d267ac7710ee61f0434b8647099133ce1c686b8962b049c58a84c899e3199c9794cef860a4d3a676c6131001232e00a88ca99d743942cc4ce989ee2fa2673c50109f22fc2672c6bf0d71338e00a88d6919f00544674ce1a2420d1a49bc671126d337e162826a99bb1f3498a4cdb8cd21b143564cc58c264baa633c38d0d7920f640b87bb2615203e34585850cde203c662463b8d1e199c9cc4639907a18e431d860d0fa2146a41ec82718ce447441e41fb83f607b42d54cd789e613fc5b04cd589fa4282669c32d19a3071c667c1170301333633d8b1b902e1dac3dd8b1a999350bc33e4cc5902e19e2661c801101a205c88a8cd70cf132fe0eb819899774c8c2644cb98d02342a65bc38b06592d3627b8501169910569a18816862f0c5c20a4cb589624ba488f84c29967049c4d04cad8bd24882653c4af194d1f7688e87dc9953007c10d43ef89de049c0eb83ef10e5329e0938671262132963b98310994726bc0938be2992b19843328ab298fb016c8b14c6f89de3002633c68b2639318e19a8330912700544494c6189f613f45bd48c1802a230262cc66314f9312e0eb8192989307cc166826a987f049c0eb8e58987b044409d4c3583ae2cfa5b1c4fb09fa13bc5b14c33935a184c4d44b3781e644e2594c61317b129f6345861314f92c967308ea30ab63aa258dc4c5162b193c1884a7d8b064c724acd1930cf92526347868b14f9182e345860a927b13ec27e8a96926f13dc979492b95aa184c56d451d8a72147226bc0ed09ad0bc607782f08683038c1a049298d424eaa3cbc0ed0f2d248ea0993da85d703cc175491d80ba4dda48cc0e903b5245607692d69223070c876490585764752481c23f21f11b7e07686de874300fc1d04177837e05da47ec61327c523e607f936a91cf00f496842538576094a470c0f11635236e0778b14906b11ac41a4831857a20c2417c05f105d20ae01b882a889b0154226488b83960602020c0f70081210601e88409113184c9b2488186764f52439c529266521c607c938090d703e4925413f80b604fa431c0fb00ed202607088088e7f1b0c39f420f8396083a2bac2cf0ae9217e35f868290bb010c6ef48598396428a42ac6bf0d6d213e16690b4909b148429588da908716dc386483d8c96146a41dc07d00fe4be23efc9210fbe2292414c48905a2037239ec2430e791f7e33387df0d161844446881100f601fc3ad8281040a21f23efc68b0c22188448d930325e91f1e10682808ea70c14195473f87061ada37fc6ff00020034713473d80724af239dc48305a218da386d2d927f11c1e0f490b28def1b0435c46d980a204ea363c5230d8d1b3e3678c250c322eda367c6150c262eca363c5310a5e25ea2efc85d1bca3c722bbc53509b115962c485d0862f0c5c41444b586ba0a148814415862e363420a8d90862f0c5c25a429d806e0a7226bc4170abe126a269c1e1057e088a226c2850b4e112e0f6821887e3149c89843ed8cba0f0c1d4c59100650d362e193ea851f07cc885428b8b4e015410c860105160a3c33f84eb0d5a114c250429d81c248ea107c11f2245079e0f3820f127a082c4a4420f840a081c4ac41e7925224dc106892a83c7078c59284f3166d078e27784f71651069e1b481738d860eba06ac2c70469015e15a80f321990106144804f0145009630c8596802f16dc9f74015907a018c0308015053a079c00b8cdd01aa030c254840d00c63b1200bc04103ce018c00a88e7053a078c032817300721034209927d002e10e4012805727fa3b6c7868dbf0d0221ac42088e11dd1015e93e86a70d3a48bc229853b087201940318edb1e1a36fc75b844d233601ec42081071e0e0fc47684025802e1bdc06a80c3095249f4074840d00c6019402b8edb08ba113c47a86ad1e0e3ba4040846b0566069c37187e5036e06e477d86b11e15005e93e80e90826103401c806301aa030c0328025002e128c76d8f0d07be0f8434084d30b2a169c4358ed11dd208e40f091d10dca1bc439d82f1041e49446df42638a7e06ba0b9c061002a018c0f393fd10be33b2020c8e703ce018c0308015053a078c06a80d30186019402b802307da338466e8263008233b4251873f0872111c6518ceb007a064423588410dde1c7441d8cdb020e06cc8ac817305720cf41358ce28083018400a806300ca3384473829d03c61194a1e87c701e23cfc66f804103c20ea467282b30896328c421834d19b60dac0c5885488971f1c0f1819104ea222447c43ed8d561a94354806300ca00e4206841327fa3c3476d8f3f1da208e476280e923a21b8c37286f107da23d477443eda2aa018c0328edb03c20acc11283ed05e236fc4218eb700fa) (ReplayFast.packedGroup 6 0x469c5c28bc2970f07ec5c44b8383f62f4a51ecd3f1705285e50b861d0c2a293250bcb870c2e28f22aaca170aaa2872402c4b11009230e5d788c3181642a460f4d09896242a2603c01d00620f7a5e5d33b051e36125d5c68d0d16301a5c2c4250c712e0e5c2852b0a422e0a5c2cb850a4a2f225b1c6411a3d2d4633585890cb92d065a0852b16a12d367248773061e192432192f294d329a430a8617148129a65d5861d14d12a36126808b0501231600a88c4927b45ec18748d797be185c52748cf8d1a1a2c5e548cb85be0e6a461cc0b09622f52450c8a1152e2b4427d8ab29143228449e85011519228654984ff1555220e29f861f03f60f441ec889311062282449c08301120304067939a9107227c4678893002a230434588cb1186220c46b85290ce2185c67848a199ba1f5a44fc8a116c62d3444f4d05979a469c5e24cdd805a12f471a4bbf804607f413080dc91432efc85088a0977f2efc5ea84f916a12fc687785d6964b02140148db6963b148458e48a196ea13c45fa489f978e13d45ab41fb86ca14f45f883d307aa0f6c0fd866b0d7e1ab42d2885f1c3a13b471a8b251142227c3eb4bf187aa07ec5678b2517e2140427a8ac097e32a5c599c4f7151d2c962a58abf15462b1c56d8a95084a12447194b1da34e150c66e4ac58902120c6f24aa18d1a1a2c56249158a862b02469c9c90bda2a52412c66112b1155630e8aa08a9714ac2908a9c83f70f6c1e983d506ca14f4335855503f5089e1ac835b010e0c320fdc2270a7a0f541ed83d3026a234c4128b3f11a62ccc58e8365035a29dc333940d060a0e342a587d706ae1ae434d81fb0bb62562469c3650d860dfc0d783b101ee4e32113c3db07a60f5429e83650cd6089c2aac6bf0d5a169442f8e1d09aa38d42aa47d786ca0c34019873d82fa36da113c53d026a089c1ea854b86ca37dc0bd855101924e340d7422787aa1284333854b044d1b3600a88d28c1729948d38a5c8aab0d940d681af03524e340be80c30065152e1b2853d026a06b41cb83d307aa10d453b83db031219aca068305071a38fc6338cf31c7a0d5c313869b099a4274126828f03f607b43a9834d02a20bcc2ff81af0b5a4e3406f854b0e7a1f5c2aa86cd0abe0e6482745558aaa15640e285570c163d347ad8f6d010211b40f247d796be30ba39ec73d20fa157c7c2473d8ab2155c7c0454b964a1f5c692854b0e7a071423689150732156c82649159a0a3dba3ebcf8320f6156c83f430d86160c3401941ad810a020c0d6450f8b1a07f2113c3d506ca14f453b839717e2232c09a83d3086a0f6c0c4866b060a0e346fb8e3f18ce33cc71e8357010a189c34d84cd049a0a3c84e875303be07ec0f6815105e617fc1a681af0b5a4e3406f87d7044e3a3c72d850f1d211f5e3eb89150d9b3dc47a88f5f0d9a345a48ac399036e3fac7de8e631ab51cf67ed8d8f1f321cf482947d78942199c0e287d7010211b428789151a0a3d4c6848d07857e34a2682c081056a07947ad8d070dbe3d6248acf471e86341411e93fa8faf383c30546cd856a34a22a5d04b07323e4a113c4a1122a35cc2a5907d207e41dc6ba900308ca089a2a5c4a11ae211b42878d0d1f023d5c7be8f69044f105c12186cd044d143e236868b0372076c39887d70a961524610850f084a387c5a34d719efe35c472e8ffe9ae73e0c83f90011ae639760dc8e6297e32fc460f4d259e9e0e647dd49159f9e3f347e58fb51f9234947d084db007208f448a4e598cce438a729c37f075d393685491a71731392e346868b18292cce346868b1665392641092fe9c1f383c6044e4185a21ada71fc305071a36e41994e3d860a319c1c68e3b86ae444c32e4e398256450c0ed4e37904e44748544bf19756301c5b88bf10a4a1a3470f4e358cd60c2c2c6865c9c67150c66e8b1694ef29dc30a8617148d38c62488b6a9c5b12445bf4e2b9826185c5314e29985e185c53d4bb99772185430b8a48977329e430e8bb89c4b17d43444e2394ee18545d14e1f8ce213e46784e1d899a1a0a6c2c37d1b09385e102830e9c1f14945d64e0d8462382e2ea85d31c13121c8774dff8a4a2e3a6fec66b0c3e42f26e1c30506ca370a6fdc16b1bef0c141c683589be30c141c683569aa31a346a84def8f160e7a6f5c1d71b8a06626e1c357051e370a6f4c20d21cd379e13a831494ef2edc30e8a769bcb1afc35a4de382d62ec26f0cc250c3629da6efc67119e1376e1df84349bab42c440b864d2815374632194248147012c0514dc58cce1cac39791150d2e19241884c4b8a5a312a5afc4f70a022d7a6e1c3390ea53706106820b137136fe6df85250a422eba6dfcc0b0a562e926ddc5910cb92b0e106820b13792a7e54f8525158536e614783569b27195c6c94db786ba0d641678264966319849794b1f8922158258ecb1d163e14945984b1d8a4214ac58e4d93846217626c6c66125f916763f5859c9b1728cc27c8a54940f08145034d2b9a56222269ec207138d2e9e3098d3c87130c141c48356934b2694295852d12fd24d62998934934b2e9c29989a49b1318545c84d878cd20c1432e4d85866a1d4a6c1cb17178d3606182835e9aff184c9b393e29afb12cc5e34aa7962e2a9a65ac523196926c6106820b136135ee87293e29a8b1dcc6a24d798a4614a46034d5d89f6130a6acc05507c5)) (q (ReplayFast.packedGroup 6 0x230c5378e4b182a2f3c5328bed1816204410684af0f821d6c26281231be22a3496547d7958e37846a88ab0813b0d942c887d7013a014c13149b9896235f24dbc3c3097924de1c78e4106ad1d6624f849d01b907ee5f784f916dd078e0f18ba703c6230c0fd8759184e26dc49b8521181926de27b8bf6926f07ec0f1875917ee07ec46181e30eb2309c3388ad31a7e3784678475983f637843ac868b03c6363c5fc87d18cc224da3acc1fb03c62cf2305c6070fa214620f1c60b03c630722cec68b0a4a38da1e6cdd10b31078e1e687590c16184c2c181e314aa19c465689b883c71d64309859d03c50ea62c783a8879b182c1e64759936e1d643058a1d956e13e454949b78c162b343ac860b14362adc3388a288eb3182c4618ad08c171d643058a1d09ee26dc0f18a590c3616723acc60b143a140427b89b70eb214843468a2f0c26198c1068c1e943b28744db87590c1607ec290868d14a629646f08dde94a7198c30d8aa4943b26dc3ac860b0c2614841b28a1d0a42198c6fb816b17aa26d41058b4c943b184c3318aa4943338748d349b78eb21484346866306ca26dc50e861b105a1f4c5f28abc936f1d64290860b06ca078c6fb89b702d62f5450c49b78a7a160c309868d0cc60d946fb838d1be238fc0b58db9026a09340aa84d9095a2a0a49ec4f70a022d623accac70c1638ac3ac8a6114a6160c3388cad136d1d660f18e2b158e1676106853d06ca37c409a824d035e022c3e3893d0eb219342ce4889a7a220523f5c5411705182e5e58d1b02d6230c1b28d050a421a345378663101a209c3f5911d234e182c4448c009a370d946fb4d058a42198c56e8a211582302c3e98be59bf6469a5eac4f717a92f2e4618c1694df186c3098a7883c7078c5378ba783f63062537cba703c607ec5ec8529179629bc345866117ca295a5e5cba703f6078c5ec85290cc20d9469f8bcb17ee2f966f08b86979734fc27e85290cc2185c1c68df71be205ac1268b8725e618fc3208a8317cd2e9e0f181fb167b230c6144b2f82d60934541cc0b104e1f4c3fc851715061822564c0f3092d2a961068b4c950f1e44377434b8fda0d2a541c5410c4e1af2514c613138e34f42f48e4c83c72f2c0f14555849a189c30441e383c607ec5e983cd0aaa2eac6e08de1145235e429189590ce22f92514cdc10cc639246a4880c92b3346c2608d2a8aab078c5e983cd0cc62b3455b868b0c26350c5c343cd918630820f1c1fb1bc23414294866303c613f41e68b4d041a35c45c38a5a879b34140f184fd0a52198c46181fb15424cd44ac41e383c63414294866311860d9472583cd101a1fac2aa84ef1802222452e45558cc614a44618e4b06ca0f3441687d3118607ec1b2838d1bee38fc6dc816b02aa182c10b82f3041a34947e643cd8a52198c5108ac115922b746058543079a1f043e98805154a21cc0b5853f0aa9078e0fd81e30c362e9c51441e39a0a078c46181fb09fa0d940c4838d1c7e36e40aa8321029a054410b82f3150626c47d38d2d1e9e39bc7e68fbb007208f495e4a83942a2a1c54189bf266a19c41038e4c83c7341429488c3165e2cf40f184af0d16184c68f4d0583f60d946f08a99119e37dc0b586631a09393633b90af2771392684f866325e535566aa90a89c7b2ee43b44e35a4861f9a1e6c68b079934f61068d3c9b730c146dc87528e7b0d94016873c9c6730242918bd2940327ac2928a009c471afc35c8d0d0aa1387e31985fa9c3b05ac0d44889841a22221e6c425079937866f086170c2629c2707c1350a12136249ec20d1279370e2c186089b1f14846074d83803a0f8a6bdc33921a935d63458d7a953314a454c4d7389f6109a6b8c68d0d1629826add4252771355e346868b182534fe346868b1819345e4088583274d341641687d31a09343635f885519bb122435c4cc58902154265ac483079610da153c067054d29162128427196a1efc0b587ff198a0d72521ca43148931be6db835d005a31ba64ac3c7080d31be01884bd270d307e872888898171a2c6ab4bd58ce24bba5e4c6270a8237925e1c48108652ee688e8516956b124427d9127084d2ace346868b174107ee46181fa955f1504555c36f19c92aa619c8684954f0c741ab4a998a422f3248ac02d006212f2461c38d1b850b860188cdc85b70b8416d921a910712042184555824606a20fdc88303f628f44618c950aaa245456481fb15522a845c38ab4922b07ec4618a991566220c5528ad1192a12c456e891521752a6644188c303f632545558aa103f628f45578c0b0aaa2a64212882d0fa62a9a3d6c5410f592e0e31386b4955f07ec6058aae955707ec51e8aab0aaa2a845c38ab69187220c5c18c171c962ee433381fb147a0d9441687d3178612c45e48bd5118637dc0b58e4c918707ec51e8e4b0cce2ee441687d306ca37ec4614bd598de307a5e4cbc303f628f45dc8d50978707ec51e8e4b0cce2ee441687d317aa2f845c584251b052e0e4418b8303f628f47118bc3179213f4711866703f628f4609868b16c64bca5e4c1fb17992f0e5d581fb1792199c5c38be49707220c5c18bc3181707ec51e8a7709fa35425e1cc1d14d212c4346866703f628f41b2882d0fa62eb46fd90a8970f19c49824b858a821ae25c1cb87170607ec50b868d0cce28f41b28df71be205ac126882d0fa6) (ReplayFast.packedGroup 6 0x337431b4e5785a209aa727c6c3070e1ae26e6cdcd1b3d391600f90ce9bbb36bc727818d1cc13736722818d1cad308e6ee818b1b9917860c78f168bbb17742f08a12939728344e5820d13792b5e102820715ad17766118a0b0bba283a611c5e50bd2308a2f0cc290bc230b2765c5eb185115c601f82750ae20e82700c23d1c013ade01d8eb69d9309240394ec7807601ba762c1f504693b0e01583e09d7f00dc0474ebd83e6171411a4ebb8206060275cc6750c013ace0db8eb29d6f090c0364eb589be140a756c3b908d60fda754c03700dd3a9e06280d909493a9629a85070afd3a8e03f807d1b953a860c6803f01213a7e2c485f50b553a7607d91989d374b9c1fb8dd5801a004c8ae463188ea18c21e6cdd50c7e0f326eacdd50cf13336093853119993a662a193209d2f015410e4e958a5a4d7a1c0c38107593a4e19a83ac9d23149c4004e8f80aa2b9a555c54115560e7268bc6631a2d3a362898f209d0b2844741c61513d93a0612e81e29cff188c1794e7d80b2479a73bc5c7080939d601c8107031603a40ba871f00dd39be18c8c949cdb03f403081d1242539ae04382cd01b939a623583b907e9399e08381b302e939962ac81b91231398e08b888a9cbf4b4c09f4e5d81fa15b44324e5b8a12471a3cfc7bb0f3d394e8c78e4da76221ca5c2c36f170933fe2328db889d314a467f44b7820a12dc274435986ca0d62725c53d260d0d0e17f83429c933fc4720c4e31ff138fe32c832e8dbb1a3c17f86dc8dc31b8433b4e378a5e50c2713c7bb286117562ea86590665383e2e78a8c85e300f417842eb856e0baa482c1bd120934963618d248c0f184c3034dfb8a7a383a6e1c6131b8537be36493e0874303941d048e781c6239a6f3c6bf1af130563108c149bbf1b1419c93ce9ba30b0c8e24db980b645826c7c1b723b52e9e02d9452903706d45d347978e8e1ba40368005044909ee3cb840d21d6206c00880031c4d09e66c7869104f209ec6f74d8f900220343c591151bce0e7a6c6c2ef05da03726c1c525101935f602992b09af31ad416b86b89ae318d435b46bba5921aea6afc85d0545354633c911b0a2d353e093918e9a9314bc8834d438d824f3a69ec05307bd34ae1f89117231d15de2838576870f0e1c1c280dc9a4b0d84729456383ae14b42b14d1b8bda2842682cc2f0c2a2eea67cc2ad05560bb41354a9f828e0cba2a5c54b153d162e2d5858b07bd338e29188008e3f1c7c3724b41968214a42978b46995b42745974c6f8a561f42613c4bb2245307e29e8135035930562c682110b55302e7f782391abd089e019817d044d300609a85070af2069410784d8841308248c64af198022c142928af0980314842958aee97db0214043835c97cb1a7c0d74be1a0364f347d64ae781122b9a5e7c2c504cd2f2e0e4912295ef00b49704ae7877e00ca56ecadd15ce13fc57b4add89fa2b725dcc14100121f925d3c10502812e96167826a95032a0451042558c0a09525c1cd67206e08f47fb4b59865605541994b4f85a608d2392c107251e1c94482417982f206a259ec17d03512cbe552865c964b00e40374a299452348ca048f9e95bb14045714ad3840a4632568c32f02361972540ca8104a22b72566c40b0832358255ec50d02d128b651984fd14592a961838aa4956f013c8fc4a6d947629b427d8a5094cb0bfc407c661101d28a65328a28954b0c24019486588f6128a00ac01510c92a3616a8234950740bc840833f1e8129e602e8cf894df14ac248856694cb090c11b8d3694c335ac81c823d1ff5296629e909d006604c426c4a5382b20692524c0a12791291627f8ae494533f8ca048d4e8dff017c37f49b98226045432e49b7936e3f8c1208d4e8a3b037404a851c936f08fc1248d369183027427688c092b32afc27c8a94885b10b486d48c186ca0c1459281e30d8237c41c686b707220b44460442da39210b487048ef91de13fc2798b5891df2ef427c8b4e918b12c42918592900f201c18748c384ea0a7204ec8c303c614e404e866d06ca1b04356862508aa15fa460c8c10d8214e43ac857e9187027428381e28c0f160c30345e78bce17a44f248c180460992262c1e30d920d941be8784813b0c146f0809d0cc6078c2118d57098a23bc46188c1118a304a477ca1f14c623162918cf09187355c33188c1041a256467848c19aae2b1c29192f2898b355c0f1842307222f344778ab119e214942628b888faf19c46c6475b979a14945c4409d860a027239eca7b041a2b7a2c9cbb9104d0e3e362850b265902761c7809d0eb6164c29185251715164e5e7852f174902761c7809d182e148c5f1409d8e7a19a44db809d118a148c460409d8cd2027432e439186ca0e440bd8358898b078c3608365164a14e471f8df1071a1adc1688db90eb205542bf409d8cd20d9459283c3013a360c2c9438f871e0d94262875b0fae294453c8a4514911f5e262838f0eb626e43468a430cc60d943eb85831bee37c41c68b2e8faf347c5f0475b86ca078c29c862519b50e3e3eb84c5118629bc1c78d5114a10e3e3468a6f0cc6209c88e88110eb626e40f186c106ca2c941068a2902d605ec28b85410d720e3c9f08ce30eb128a60f186c106ca2c941ac8db706ba4444637838f0722008c126935d0d421d64140854d01161ad424190da898b1f5c33181e306ca))) (q (q (ReplayFast.packedGroup 6 0x45c43ed847300be103424d85470b5a4e449c18da105a64e146d381c11593365c2f7c3211b49151e2068473101647ac1fc85ef1b56151c5648db09eb30c746d24f5798920d4c7a9d1571b310a1e03f82869ea306c40dc8db11e9f11ec43d457384521b4c8aa80010ae53d360778d9a9e9708dc11e8d9d19423cbc91b8dac9e5f16dc23980f31e8a32846d2815d1b5e366c73884090f6645c41fb83f9076e0ee42f784db1b5636c42408f2f0861004e2db847322e21d141fb8013002d3d266d78f4782ba36927a2c0f3058208f47a1c40d1085079607781b903c939b623584651b5636b40448e6c920716c411f8d530e961e2448186051e7536de0d98d9a92074a042bac47308d211bc6d48dad085f10bc6d541e58b6208fc0f2807f00fa002c6d08d9912060d4c167826d04cd0796159805d22ba079489c81df03d236741368da10aea4d14886834f1b6d10be223842e9e7f000400592b49e7b020423191fe9e7743f46d54f31a292365a797c1b1036a06cc6cb8d99022e398c891836504c52b262328f2f0f461ebc564843917853cbe15b84650c5d3c966d383291b2d17be1dc8dab001a0adc079846500be1c1489687b708720ba45e18db085d74e446d042e991c2366a02bc2b701e6119402f840b1e5e17bc175823f1b4a367c18e8d9b1b4e06dc1749349076e00341dc8057225a36ac2ad84391e490ba679785ef05d636946cd823f1b3e0c746d381b701e60adc174826d08ca017c8b8917500fe3cc22f7c5ef047e36946cf831d1b360e646d345ef8b5e102c15b84650bde0fdc8f9879a8bdf0adc2d784650bde200c31745ef8026001c15b80f31e5e0b9c13685af081646043a287f700e208942f78ca11b3e165402490b71b3a09bc798c28f1b413cbe2d782b708ca3c9e3b087a30c5d3c964418db09e47369478fc15102aa32842088dae9e3b0f0c0194f1b82a236921a1d31906853c5e14b8ab69c8f0dac04a81ae960f1a2c58345e18bc2391a789c24904863f72782c0e903b132ae1b18caa960f1a343478b069dd7121c7754eed8cd6487a775ce0f0b9e00c42034e79836a137c0a14e7188ca157c204849a803f007c2034e1180fe3c12700d1e5101537ce025813a9837013c335866d183534d6029813a98370efc60d4d31837643ac38b873702824a9c0ba4d2f81da105c4b54d23a7224e3c1554d21809e3bb23bec52d0ef934760a28ba7197b00441fa4caf995e3f1c7fd82391ad532be65782410476348a657cf9f048e34da341c50b0d0532ae87b81c906ad29865308cbd195e08fc6554cbd848209246f94a619c22380465e49b7936e2982491c923282e346266cc23b048234c2663d411198e336411e8e78998f39c411f8cc693af34bc69a8eeb1a3a34bc69a8eeb1a4126fe4df89b113ad34d66978245048e08ec69a4d1d847e3472788c3e31d2f00c474b4f0d803a3c2e01883e28b3b18542ce4f0986ce249e19a83af8d860e0c1d7490991aa24244934ddd84a202240418087010a02347028dcb084a05bc45a45df8bbe3772484c5ed10fd237e29c923491bb242446f852111b92426292852b12113c1e2a1916c9e0b0aec6dc4e71848209247384f038c4642fa72ac6590ba134062968d009c874efc7214dd79bae3c4c0c78e549dff033c06585050aa13bae1208249048e3e7276cc4b30a2d376630f88929b830c145f64d75810e021418290f69a67063c6ec4927924e32962ed911897eb021c042838d1b012fbe0c681da973313541f14b05a2e20fda1adc087010a0d8c1ad4acb85f20a8a533c61f1a65286e34586150a6620023f8c8fd1afe1fc43218ca4940f1a542f4c5e91db125864b08b050a5a257a4b0c5270a4225824fec2ab01ee0292092c303024a0c424f3cc4113ce3262404d1ab1011279e2068c96938f1fa44ccd40b0c9a166a4b5c06f253a1bb232fc9c71596081c50d43cd879a2afa2cfc05524da0f8a222cdc1140e299a1e6ceff024e0f344cc84ff12d50f3677f8669079a13f460143cd824613b477f84c11dd619ac1e6844517f23bfc2608eeb0cbe082c4f386191aea27f2222c6a50d4606bc3359339088a37045f744458d461a6422b857e879b1a9435181af011613b434c8bf50afe115c3358bf909da1a8c34c857f091a19a422283cd1731111630c844527be167a1e6c3cd0c322e5a5fac66b0cd22fbc5fa83cd0c36186452a9339171d3c06326830e9dff19b45e24efd8cd619a43004efb8cd6011c10d81ed042e1a94350885d21a20aa2778d2051cd13b8e30d8ee298c306e41a04c1b889e0f925e3c45725bd2666334899892eb049c4ba4ac18c2635d24cccac10cd219b45e3812713312f6e5ed8c6118352f4627f8bd096df2dbc6308b5297a314045e84eed8cd619b48fa4eeb93fe19a4601866b0bd22fe2305c615084a14943054e3b85fe09441a3435586aa216471d4ee98cda0dac1e44ee7937200ca771c20d07993b7e32e83230bb13b7612f90f69db7007492e4ed984160f3276ac6210b550fb655283ec9a5f3b548228d2e9dab3b5411e82391f7d3b567d482431fd93b4e02c80eb0562486a768cde52516215271cc105036a38e2767c6a70d560aa271ac04d2651009629184b10b0600942128e34984712cc9db45e19d9e17846114ecf8322308a6e4c19103163722766c2bf0451210e23988429cc306dc078870499bb) (ReplayFast.packedGroup 6 0x50c6cc8d9b039603a44098db11a52368c26e8da51b3a4adc4198daf05321c3a269c06b1b3e0afc0d880d70e320ecc8a084d3047a368c952839706f1134e0358d9f0362035ca2884d3227a03ac6ce8da11b460a1614292b69cf339e47ecc0e91b3539e67ec806b1b3e09040d88fe51b5216cc2098e9b057e369c73c914700e53f9606c925e9fbb4e1c1354fd980d6367c12080d9018a02c47ec8db108da116622c8daa9fb71b8c0394fd980d6367c0d881cf03a2365ca288da69ee711b49958daa9cf306c40e681c903a2365c9ac925b1b61032e0758eb680d717bc03580ca8e07171c11a406b9e8e366c0358163063a0cd46d38fcb1b460e644ec406b80d6031495f45cd9cf236b2035c0d7194201ac9c18d9d1ee6032e6cb8da5063a1732035c0cb1b66328402c81b10b5a17142e38db51b5211cc0358d97039a071c6d38d991b360b0c03e80e90e0501ae0658db30b8a36d42e38da908e632840358db103a217362e68d9a80d736a42718db50b5a06c40a1871b0f3a39bc1fd806b001a00446dc8fd585863f3a065cda506420c746cb80cb1b353d4e8638ca09cdf138c1fc45cd819636cc65080e91b4e03646218da51ea636d42e68da90b8e39ba7a9c0d901ae171431b45cd83620b0c23985cd09c636c40e58d9926b21bfe03e8db88b9b2e9c63e807f071700346d083fb0b5a4e42065cca101d2369c0658db5071617341238d9d271e3f642d68da908261bfc6d881cb1b32455c38d90eb0f3a1ba4037800710160fdc6d6846b26b5173665080e9036203642e68d9d0076474c0368d990dc6072c3888db10286138c6e8d25f1b5117360658db5194203a46d38fd91b52104c37f80731b621b8c0e587111ea50e2e6508da70362368c15a8786819732846d381b10716032c3c38da281a33adc6ce40cb994203a47ea8d99039636c46d380d10196310c6e882471b3a36940f586ff271e0c646d485cd0cba047c7b74dd19b4e03a40d89169076637423c3c0e9073209243c383789fb3035c2e793828dff03a40d880c501ae104c27184710dfe0ad415d8da31b423f5e14282f49fab0e2c6508fd71b5211cc7ea4fd7871632847ea846f1b560f1406c90ee9fab043403e81b10dad0e2e65080af057a0b0c15b8da11b4e368c0e681c91b2e36641c58d9d0076091c8e9438b87164da2481c067121203749ae82d3059236846cf89031b453f4e302842e9f270b04230862e8ecf07cc6d081eb1b3a00c40148023057a36d43b390dd1b62138c6d485cf27d51d9e15e8db50562368c3b38f929fa324247e68fcf9eb2369a7e6c2b50586368c6da80ff08fa47ea73cc0f11cf239c43db871a9f9703ec1638fc9a44a36927ded38f1ee636727dcc065064e19741e1811b213a12f2722c00922bd100672284009f6f0e640ee4fb58382016c0059175028a1d14007822a8017002400592689f530b4c7978d9e9f4b0abc1638d9f03d23e8e115914b26993e861cc87e50e6246441d98321259e48e46cb833d1b3236e478281031d993dae0da8fa08ecf01fc2e78da900be17146d980df0192031406380c11f46328407e8f8d1b5a366c6d18465056209bc122913905ce1d9c3db8f6a9f47173c6d485c51b66037c01d8413048e01c437186eb1f461d946d182b104de0b9a7d1c0ff1b5a3e8c23284691b52173c6da4fa39b3603fc6d680df0e221e4c2d6807f1f2e36a440580111f4602e415d8da70652457c6cb4fa380b2429c3f28fa19b2e06dc7cec3291b4d3e5e064925e9f2703fc6d68f9701be03ec6508f931b3e031c7ce8da91f333e6411a4f9d9b3603ec65081b500fe016407f8dad01be103413d84e31d8e36c437191810fca275415e8da70d6636d27ccc0310192101a7cbc46308ca3e566d5932b1b513e4e15c8d289f2306e46cd4f8f86a6083c62193910646173432e4bb98f661ebc38a8bb89f1b018407d80dc9f130ca48ab8d969cc7398c9658365030d3e1e6cd89d300b201a406f816906420cd418f8d9f1b4e0afc0db87e51a5201fc6ce8f859b423e0e14282f29f0310342088dad0ada36ba7bfc33d1d9b06240bf4e6d836e0ad43f249d580fe0aec8ba49d393a627544edc1551b49274e0a989d28453451411449d39886276c6d689d31b4e0c947c08da908e639b416b8db493b711942318f3b1b5127562308c43194205a4190831b063e367c6d389d513a609046d68db308ca11a46d48db50b8632524eacca1016211846d78c4302d20c6c18f8da713a636b423284171b5201cc64a86e30b5a3b324e9cd9b1b5e3dfc07f80fd1b4632840b4839906420cd419c8d9f047a276c4ea84f913a53dfe0a480631b5e310c78d8ca102d20c8418d8d9f1efe36a47c0c3c721853b368aa8ecc9eff02c405e8461082211ac2398dab1b6a022406e82d1059636846d181e9047a3df61118f79a28a01ca7b9c2391ee336941908d9e9edf0f0c9a84f1d80ca310c75b806d1b3a00d40f58f1c9edb0c846cb4f6b836a365c7388f629ecf470c0ee4ebd855e0ac415982b71b42367c75e8db481e70acc232805f01e612242418db11b5602046cd81b922ea45c47b38f6988123d227b3ce6909c6136c6cb8f6382a636ba7b0cda3048603cc15b939105ce09bc6d045478a8e126a7afc3a51b4939b62388e6d1b613d7607680709eb703cc24d4803836e366a3edcf2f1b3e03cc3d187af1006)) (q (ReplayFast.packedGroup 6 0x45c6cc807d0236046405b802f23221d948a080171b4e236c6cd40139b6e017408b8d9900fa02dc8ba817501b600bc8778da91e46004a00bc0db018e0b3c6d081e9002e240c6d44db7822e36dc6cc490380d6310c4818db30b7e101a80ed2b31b4905d60ba8fd59b4e0c7c6d24ec9848201ca3ecc1bd016e00bc14387a788d61d1e21b8daa8a9301ac11f82411b463e346504175822e366408c817523820dbc0168ec9120a36820ead3eb1b5105d60ba8253022e36640de85ef1b3e017403e811b023202dc621921b03aa11942318da91b56172499541d5805e046408d8175022e36640de807d016e17bc6cf805d04a6486c013802100d6118406e85491b621d1c1b7802d1b5a485407e8da3194208f431b85ad1aa607522a4cc4308e236a42e493ea84a70084013806b01be173406e847d1b5905d608b8d99037a0dbc08c81030042009c016806b1b6a094c06f85cd01ba36b423c847b08ee36a46d88dab0a2605d43d3883503ab3b246d041758b9a36b423d8db108ee36ac28980b10e2e1f640ba854903aa366a129cdb51faa17bc6cf802f04a616dc2018da89f2b11cc2378f949fab36d42d68253822e36640de836f0bde367c02e8119016e00b47648da103d23f541298da504da0544650901d050e08e457b8d9ca03b00bc23484731b5a430c6d44fd580fa02dc8bb85750df93b2613593f304c905de6d680ff01fa368c65084131d9102de05b81771faa36d280bc40d1ed23282807c9111b2d05de05b82af005a05dc1358da105763f3a0bbc027055e008405b802f003600b4621830d02ee08d425ac5cb0cb905de157802d023e05da1a4c6b31b6105de1c693f71b0102de05782af020600bc00d8021004e01ac6cf82c1057e0acc15c8db51b4e368c6d080b71f1a3284807833d061a0d4c1a48d99096a36743598db1086e36ac8e8871f02ed403e6cf82af05723684806c02d04d502de6cf82b91b420abc016826b058236d42418dab090e36a41dc84891b62008415c8da10566368c15f8da7016e02d4081802f0036009c19e830d06a60d246cc81770e4212d46ce81e10da200ec9608ca0a017071418f8da6a01300c42014f25838607147924f93837246ea6ddc5b105820904112874b0f123e4a431c62703be00c400e8c430b5a16441838dbb0462174c6cf8863058208ac65091550dc6430c6d685cd23a236742d38edb07c643bc87e84cf01b603249cf845e9b270c1c6c98dba9f470b0427185b71f45401e234847308de36b46d48dab0112208a3c3c2cb01ba0be424493ae86f3366c0da80df0182368c16a806b00d204046d2831d1b4e3f341cc878706f236cc3c185c5230203469c180d09d9b06d4081800326b23b348d850038382460402d85cd13aa36843718793001200443f282bf056a367c6d18fcb19424e442d685cf101636a2175c1c100b6173480090030dc646043c9871122be00240088fff1b6a3bac6d48465101627542d682eaa007173462183c300de103420c8da91b66171c20150018382016c2e68001000e000c01d915f1b3a1c6c38a938f0f3a16b44058da90b9e36d47ffc469058645d27f6c05d1b4201fc37187e51007200c6d34ebb890e01ac1658f8d0032218a37dc4dd00ba02040dc84670b9a01ac15986fb288205140c48ebb1b313fae15980ef03c208948a092791b62119c99880811e753f9e8638dad1e9217346cf8da903c2005c3a587b71ce2366a7f2c2cb23113ef611b92371b393dce074806e9c033e4420685cd08e6017c15e807f24361f9438290eb0dc61e747b98e010b6e367c9c78d9d007601c47de8d9709c632f665e841e9c0301fc15e847300be1734382879d0fca1b8c2068e009ee7017c2e687050f3a1f94371840d0b5a380212ac2bd04a9348e2d68f731b3e0b1c17c82f506ce348c31085f9066e36927b9c5ad0b6e36d42448f53859618da722c2bf00c6365c0e09415072e0de43c191c10e2a391490d4e7980fe09bc89c4b5b974e0fd253cc06b055e0adc7c68da2847708ec11f8d9d21a2368a419d1410e0d1e5e2e184048dff1edc24a406b80d63f946d445cd81e2366a0a1c06f000e0fda035c06b1b3e17346cb81cd1b4e0afc0a18dad1b3603c43cb8ca1081a119437f88330e1a08e41208d9d1b4a49946d948338b9a365c0358d9f039a073c2d685b31b6633942ff47978b9a365c0a986ff828636b42e68d971b36073c6d8855b1b5e15f420484db16b517360a18dad08ca01ac6cf81b11b3603c42e684e31b6207440e58da71b324d6415f86fe8b9b050c6d68d9b08ca03c413d8ca11e92366c0a185cc8e1f3c6c650414382863d4a142c471050a36a2269c15d1b5d050e0a183ff1b510a1623a846d1b6a20cc6d541438286369c0e48d9900fa366c07481d11b6207346cb935900d6367c0d880d708e2138c20f8a7923b243ac6d182b90dd236848e882851b39050e73c8db300d6367c0d880d9018a035c15f81431b2e071c0e78d991b62366c03e80e909a6368c3cb8f730e621c3a7b9c06b1b3e01740d8937b0fca36ac23a84711b6a36a4419c3c506991e5e1cb92a489a7366c074806b1b3e06c406c80c5047a0e64269870f83ba154c25444d38286365c6cd80e9038e366403e81cf1b6201ac6cf82bf00ba06c439887370fca1e5c23885ad1ee636a20a1c06b1b3e0afc0d880d9018a035c62184d32352) (q (ReplayFast.packedGroup 6 0x367c11e8fbd1941094e6cf81d585aa17143e540d588221e5c6d440b7877a0d32058c47d188603fc16584a5015a369407f92a50756188c17a40ad894a14dc2544027815a009c6d040ad8e220ca47ab8d96804f11bc30287a3004e16b431640278c0a0b4c388874f000201ac11a81df04b20cf48918f891b3100860dc937a802703fc7f2400b9b363284009800b1b46019c6d4846b1b5602c405e80651b3e369406980c308c2310c6948d9d05ea0a5414c88f5219611242534013802e01ac00982cb2429005e0008029003200ac04489091b5636cc2358da90b864fb2005c0650015004e6cd8ca11b46004c230806b01ba204c1bc8d9e80270b54005c8131b3d000601781d51b52000423087a68003366c05680011b6a0ecc0058db1002e094c0098d97016e040c0da81448003002c6d880ad002e094c06a8d9903aa36a40098d97016e040c010802700d600046d192231b5a366c0da827b19423e342408dab01020512000c1d51b5200046cf85b7001636c4056801704a6004c6cb80b71e9605440bb40ad84a600046cf81d51b52004c6cb80b7015a0e2c6da85b71f6a369c16482cf1b4636847a58fa91aa636b43a5879d26fa4d6a056c2530002367c0ea8da90026365c08180ad1e9a368c16582c5028236d46d087190b6e20ca1c5c2530026365c05b810305ae0b446d38da10382481a129c00b1b6207546d480131b2e01ac26f8daf04a6173400b8dad01b621ea129c0131b2e05440098d97016e040c6dc800b1b6200bc04090e11b55048689f87068003002c6d88001059a368403f80b7058e368c7a680131b2e016c1698da703821f9439880db00d6366c1cc81c1243a1542000c121001636c400b80131b2e02dc08180011942366c0da82531b6a0ecc6dc425381aa366408f81d51b5200bc00d8021004e00b46218235165e170402bcdb31f96015c6d140018026365c090800b1b62005c05b810300021b5c0e08fce800307546d4840d001636c4017806b010200046d5806f090210c4376855108721edc2a984948243002c6d8801703aa36a40098d9700d636b423d8d9b036a048426f887b1b5d04860098d97016e040c0a2808126b5005e010802700d6037c2e680dd08f636b2005c00b1b3e005c16980131b2e070c0ea8da909c603546cc80b7020604840a2807f1b420d4c6244121805a04842d68234802f369c0ea8da90206004c6cb841f0e361e7438a800b1b3e070c271805b016e005c0a289d50715005e06a8d99023e310c7a68da3058e3b142d68120801717246d181d51b52094c6da85b7002e004c6cb81c309c602dc08181210016051200bc1d51b52004c6cb8103058a368400b841e84a717246d180131b2e070c0ea8da909c602dc08182cb04a605141d9c02f076517260098d97038607546d484e3016e040c7a68d9b0dce36d40a2802d00fe36842e48e568dcf3d340098d97038607546d484e3016e1b4e2db8f4b02ed172606a8d9903aa36a40098d9702060cf41a98da7083e454496743b3810236ac241843682ef4b9c6ea83fa81ab03541d98db50026365c0dd807d03aa36a405b81030042009c03582cb04a605dc06e80ff19fe36b20bbc3b31b6a004c6cb81bb00fa07546d4805b016e1184241848908fa1c146d58db11b5a1e741dc84e3202e0fd206acda30b923d3406a8d9f02ee07546d480131b2e0084013806b08c2119406e8dad01fa32844098d9a8b933d340ea8da9005e036c3d38176876717246d18f4d076517262e480db03aa36a406a8d9f0b6e004c6cb806b058a36840f48fa51f46137c1d98db11b5e173443d8dac800b001489b43b383aa0ecc6d445c983aa36a423980d51b3e16dc0098d97037601f405b81031b7204860ea8da90026365c0818021004e01ac06f85cd01ba36b423d84771b6224446d540d5805a04842e48f4d01aa368a2e4c17703aa36a40098d970042009c035846108e611c42328db51b6236b416a921501ba03f41bc8ca082433d6409085bd9e9a368c9608076824304846d985c503aa36a46da83b388e605de0098d9700fa06ec08180b71b7104866d3816b03aa36a40098d970042009c03585db02420b5412983b308c2119406e91cd02ed0ece00981d502d6176c09082d504a6365c0dd807d00b602dc8c883b3120a0dec6d0833d1891048672a85d10cae0482111c0fd24f236b42338db083ab07542428db10026365c23081c308f236b42e68103016e11fc6d580811b71075601790ee82eb01c4002822282a306d46cd411984823cfc3694017a2961c1a009c02f002636d400b81d502ea004c6da82cb1b460b546cf811905ae369c7a680b71b4a05446508f1f00e61b9c6cd4119847a1c3a00bc175002636d416a8d9f05a236841658da31e9a0b5c6d380db022e366408d8119188616b42e485bd1b5236cc11f87d8802736dc0ba81171b3201f408d8119016e310c0098da3058a0b1c6d08d9f002e1d0c3a385ad1aa63c6c65082411b66240c2df8da89207367c02e84731fb21bf23a3c01702ea004c6d182c71b3e017408b8d991b6e01f405b8f950dfa3c6c03bcfd91941005e08b8d9902ea004c6d182c91b4e0b146d0833f058e367c0f480db016e00bc8bb82590c0a1d1a009cf7102ea031c00d8013047a3d2c65080771b51004e7a680171b6211d40094017802e11cc93c8da8802f01747a68db702ea) (ReplayFast.packedGroup 6 0x310c07d8da30446367c0068245050f36746d281eb06323dba006c2231b3e0bac6d980fb1b4603f46d680571b52102c2328d9b001a365c1a68f5b0f6a1d9446d8f9c801b088c6cf82eb1b6603ec6d180fd1b5a015c6d4840b08ca037c0ee85ad00be366c0308001036a0a1c7ad87b30f6a1ebc8b8876507ee0fe446d800d0772369c3f28dab00921d9c573428783ba007c6da80fd1b5a03ec6d180df0b5a015c6d482eb1b66366c622855b1b620a1c15a86b31b4d0a1e0da840b08ca017c14387930fca00341fb4287836a102c23287610f5e1fd417384970be618746378ba707f1088e02b8da905d636cc07e8dad0816119407d8da301be032406381dd0b5a24246cd854905660a1c25341dd80ae36a41758db31212366c1118d9f0b66077406380c901be03ec07e85491b4636b425382b308ca102c143c34d248e3a6a0eec0571b520bac6d982231b3e16cc00f8db51212366c030806b00ba07746d1405d9b3e015c00f8db505d636cc484806100d608fc02e80dd08fa03cc6d6405d85d636cc11f80571b5216cc00f8db51b360b4416b8da11b4e01746a9422580ae36a400f8db505d636cc4848d9b00c201ac0eec01305960e2c17c8dad01ba36ac1cb85cd08ca102c24483b91b620fdc0dc855b0f321cdc0ee4223803e36d46cd82d527222a349c18f6b1b4200746ce90cf00fe015c6d4805f05d636cc06f80fb01fa368c6d682b104de0914232913880af015c00f924f1b69015e1758db3003e36d475d8da31212018400085ad0b9e367c159823f00ae1d8c3a2822503be07846ce80472419015e1118da1003e36d475d8da305d636cc2e78d9f047e0acc2d6805701fa36b47a68d9b1e360b9c6cb826d050e3fac6ce4287808e46ca111c01f1b6a3aec6d182eb1b66173c6cf823f056616b402b8f4d1b363c6c6cb81b504460a1a02bc01f1b6a3aec6d1848705d636cc4848d9b00c201ac06e82af05aa0b4416b8d9f1b42369c11f81e900ae16b4112805d8e8a1d8c46d40579b36007c6da82d71b4e06dc1688da100fe3aec6d182eb1b660b546cf823f00ba0abc7a684011b5a236c3b087e508c636ac1e293ea803f0bac6d980570b5e36a42d88d9f0b5a007c0638f98803f0bac6d980570b5a16bc6d485b11b3e433c9a3801e880303f4200405780ae134e8638dac8767368c6ce8379858a3f5a11dc2b722e9079617a826d04a9015e7a48057123e07946d482eb1b66102c2e6847300be24246cd8e710f661edc8b883f707f20ee426d84df1b5636c46cb8379090229e4382405783ca36a431382eb0bae0bac02b41e583ca032495f41e585d636cc48480610002079411d8da3047e09146cf8d9d008e07ac906423b83ca0bac6d9890900d603ec8fd823b1b3d07961758db3121201ac0f28d9f0766368c07d91fa876707946cf83b305d636cc4848a791b363f3c23a8f2711b507961758db3121229e46cd92791b6206e40f28da70b92368c7a684d311b5172693c8db11b3606e423a82eb1b66242453c806100d603ec9008da11aa60a1c3a585cd0f1236b47e9863083cb11d41758db31212366c03581e51b460b247c644d380ba0bac6d9890900c200043b187610e8a4b8c11293f11b56077c6ce83c5008e00ca253c2b308ca102c2d98f5b0f6645c43a2928285d7129c6da82eb016e36a2175d2c11b463af478d8d97218e36b46cd85cd1e9211940da840909be0bac0068d1c894f4b046d18ebd218e36b42e68d9b1e36365c0da805b08d2129c6d48f471b5e39c426f8bb885d7102417544a7876636942248d9f1e764b046d190c71b5a3c6c6cb8d9b0df6134a224c5c7268e10121d9d2791b610e2e24182cb1f190de66cd806b037206cc6d88d990902398c2a8434d9b36157c7b142eb836a137c5ad41759b3611942448db11ed2156c7ad40f39b52367c0ba8d9d01e636d47a28fe7194105d6159805f0b9a11840648f2f1b6a120c2448dab1b62020480b8f9123221f948a086e302ea459c65040f38566120c6d584891b62405c04085cd08c203cc650803b1f2239f214acdb5091236c402f85cd08c207ac0f98d9d1b420ac47c88e78850b4024381425380d6094c8fd427b9b4a09ec6d182c7057601fc7b580e900ca01ac19081551b2e36b41428c7d1c224d640429223104634e2142c0ff058e01ac230900723f6005c6da427b8576093403f8f6b01d2019402c800100d60b6412c8249048636946d98d9d1f4207ac230805515ce39dc6d5846b1b5109667b58da31e9a00040358f591b4e0e6413d82591b4a0c8418c8d971e3a3b348d6427b9b4e36840428d991b020cfc43042599e9a000419e8305259e1e0c8c08f1c84a703fc114cdad02ef36940aac321063a0c646cb82eb1b4d035619081688163365c0e08f30802b005407e8ca10162368c6d98da502aa367c11e82b31e9a05dc2d680d51b5e1a0430085a71b3a078411291550dc63ada06acdb30b5a005407e8ca10162368c23e8da502aa367c11e82b31e9a0354114807282ef36cc6d283390bfd055619083791b2d005623e8db300d6094c0588da3056636cc12c8da51b363d3423e80151b5e1a0425485ff0ada16b42e18db11b520a140dc817709c605546cb40159b6602c46d18259257e32846cd8f4d08fa035403986e90e6e3d3423e806b0952219c00a855301ba0b5c6d381b71f6d096623e806b03aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x542013c0231b5a007c0068ca1004e104c00a8db51f220adc23580811e9a0034650805922ea45c402b882f1591015e15b8f4d001a328402c92e30dc616b4068402788d602040118dad00ca007c7a6800d1942015c00a8db5056e009c8b98e7d0b5a00ec9c18d9c804f003465081c51b4e009c7ed4057803e0034650806b1212037423e8db50b5e0adc7c890fa8047008c0068ca11b66106400f824913c9008e00f800d1942008c6d4846500ae16b42e28db5056e02b403882431b3a1f6c31740719e9a00346508071006a001c01d880b1b3a1e6c2d381eb0eca483c10c40ad88ca0034650840d1e9a1b8c37687930f6e151a02bc0231b52007c16c800d194201ac9c18d9d0076090c03886eb0eca3d8411a82950f95008e2e38284803f368c00f8db30046015c6cf85c72269015e0568dad1b46008c033806b02e2015c23484631b6a36ac165808901b9015e0ba80bf1b420ae403f800d194202b46d685cd1b46015c02c812082eb36946d1928d100505c605f8da103d20ae40068ca11b4a02b46d685cd1b46008c02c80db08c2121423f84871b6236ac6da81712016070c6cb417180fe46443aa81e4817f003465080bf04720eca05fc0ad1b5a17346d1802300ce015c0358da502e2480405f8461090a11fc2438d9d1b6236ac6da81e101024fc4160914102ee45720b8cda5015a36b42e68da30046019c02b801f1b660034650805900d6368403f82b91aa61d148a0817502e203742308485232236c40bbd00b2662365a0b8cda1011221d40b88daa82eb368403f85cd001a328402c82cb059236d46d388031ffd05c62e181519b6a181443b40bf86f2368a056cda300d6007c6d9802308f202fc6cf80ad00ce48046d081e9002a36d402b82f304da1c1c3a1917704aa3cea05fc2c70b8e1f2a056c02308f202b405f88f8804707740118151094a02b405fc455017d0546129802303ba11640068ca11fb2020400f8023002a36d41608da908e600346508059203a0be417982c504da200c6d091910c0a07a48f6402383ba36a402b806b1b5a008c6d581711b42021c90091fb1b3e05d40318d97001a32840a886df057e05da0b8cda900ae00346508dad004636ac8f5879b228205c43838d9e82e308941268da900ae00346508dad004636ac8f587950f4a077400f8db300d607548fd933b1b6a021415e8605106a366436f8171116908960118dab1b5236b41128253a332367a112c057001a32848f5879522ee07a415c86df242236d44018255059246fa011cda91b5a11940068ca10b9a077402c806b011247ec6cf802302ea368417c9211059236d46d3880313aa1d14418417580d65054900402383ba01ac04491fb1b3e36a423285cd00ae0034650805902ea36d416580dd004608946d0826b06fe39146d3422588ca003465085cd00b236941d28da71006088e4ea87450e0d05d6232800d194210342e6805700b20b040ba82391b3a36941d28d9b1b4e06dc1bc8da11fda27548b8814283bb036c7e441779ebe369a0bac00d194217347a140d3801a05dc65040bf98860eac6d24071881a3d7202bc071242236d402b8d9f0b6e36a42d6913480e3015c6cf85ad00e24a5417a8db501b616dc03bc4051b5101c600f82ed0b5a36cc2ff80711b52348c7af8ce480e3007c2d680571b3e01dc6d6806b265601c424280bf090e36d205fcdb11b56118c04085cd072e0034650805905823d7c6d381c5017d01c6033807101b901de2d6806b002a36d42db8da908f2208c038c02b080d015e2d6801f1b660b1c9c7939100ae36b495282f506ce0aac31085fa80af16b400f8db32722368403580571b6a44d46d4800d194238046918db080af0b1c3e580cf00ca1e1a00fc00d1942242400f85ad00ae01dc6cf8253271e16f46ce803b226a36a42d784131b6a01c424184890dc636ac6d887931cd236942718f6c80ef007c484806b0b6216cc6da8da905960a9a00fcda5003e01dc06991b680ef003465080651b3e09040318fd91b4e0afc058401f9212003465080011886007c1208247050e367a00fc01f1b6a24242ed800d00d607741118d9f0bae05d490080dd1b4201dc164807f1aa6369c3a292790aea24746d8422383ba007c48485db00d647ec23082251b5239541118dad08ee11ec7e88dab1b620034650808108263c947ec9172844724240008c430b9a088c6ce82e783d63dba112c001090a0ff46d88225006a08c48744225801a3284163890900d6208c6d684191eba1bb43db82e883bb24240068ca103ba367c129938f1b3a16f411191351b51088e0068ca1082600ec23092db00e236ac37184810f2636c47378ac883bb007c6da800d19420b040ba8077080a36a4239805c82eb0b04484800d194201ac06d84610b7a01746d48823090a11fc6d68db11b56106479e8dbb037e07140f48d991b4e36841a9936903c2367202ec4130e19007e484806b0596007c06e4057801a328412082471b3e4e3c6ce401f80d624240098dad001a32842418dab090e36a48f5879d0dda12246d884190b9a007c6cf806f001a32840008c43000600ec6ce81eb1ede0c9c807401f801a3b24650400d83ba16b4006801f044a368a00fc4d3001a07742d680571b52007c6da82eb1b662424030806b08ca102c02e82d501ba120c0ba8dab0f660ee4582400d85d636cc48480610002) (ReplayFast.packedGroup 6 0x4440c040a5809602920bac3c7080505c67188ba281a7082c069831482ab184c68b415182a240647ef82391b29054666c8d47048e3eaa090c149060a32da08cc645216103ce1b581a881a74f0c2cd40d1a0b2409c19f8f388187472422f40bf851e0cca05ec83906ad02ee298896c8173108c60440b19746186460740ad8396331203bc305023901c631184a480cb0194173406b85fe184c1068e3b04a21f1c0c7831280cf14c4093940f099501761e7803280af0d9433683c8804f1a3433288c4803f188c52440178cb20caa00ac44f1bb50036077823a80171a745f2400583920692001c0f705124db2000c00b0002367c7e7800501fe36b40008d9f002e00546cb800d1942000c05e80b901be0b0c8008db500da1b8c80191848003369400a8d97001a328400280df003e367401d8003057e369c15c8da1002e000403591d31b320d4c891401f80060afc6d382b31b460e9415c8f84802f000c0068ca1002e367c15982bf057208e46d18da71b4236746d283a51f05005e001800501820034650806b1eb2369c15a8fcd0452368a005cda300060ad46d382b3002d000e001800b1b5202ec00a8d97000a037c06480c701820034650801f1b3e009c23484631b6a36ac1e291490a9249ac6d94027802a365c002800d194236b407f8d9b1026368a00fc00b1b5202ec00a8d97000a037c0068ca1003e36740138dad01fe366c6d18243006a45a412c93590eca07cc02b8e0f1b69015e00280271b5a03fc6d18d9b001636a423a88db1b623e3c6d34027801636a423384691b6236d42e7927e803f0014063800b1b5207ac11a85cf0aea36d2005c0151b2e0034232847308e236b40058db48007007c00180179eb2367a001c003002a365c00280df001a32846cd81b52291000e00a8d97000a037c06480c7018200346508059047a152411c8da31b66367407f8dad1b3606d400b87e50dc6009c0018db8804f001406f80c9001a3284037840d1ba1007e00a8d971b4e070400280df018600346508001003e367c013807f010200246d08dab03e63a3c6ce805d1b5a03fc02b405d800201fc6d081f3010236ac00280c31d1e367400480151b2e070406f800d1942034c02bcda3006b457c8a38eb6804f00546cb81c1000a037c0068ca100b21f948ba87310e2a009c00a8d970382001406f800d19420164000806b1b5a03fc6cd8da322ae0e646c78d991efe3c12013c00d000a12340698100803f00546cb8da70382001406f80c9001a328402c94511a52090411e8d9d1b66368c07f8dad002e1f948ba8db90dc61d14001800f00de08ac20685ad00ed005e03f844d1b4100567b8801f002e36a4002800d004e00540804027803e368c159800d194208f400b8da913a6001406f8f230e19007e7ea8005002e36a44e980df001a32842f78d9f057e34a46ce801f0b5a16cc6d980238b4e17ea00fc00501be003465082bf1a5236746cd81b701fe36b42068059023236cc22682231b41005e4ed89d3000a037c064800d1942310c00b8dad01fe366c0b48da306420c7c18d8d9f1b4e325411e82b3036e16b42b940179b5e274c00280df019200346508c43082e007c6da80171b46366c0b48155063e0c6c6cf8da7192a0afc0db85ad0b8604646d9401f803e005c6d1401f801a32846d784170002001406f80c901860304621816906363e1c64a83c70dc6218c019803500dd005e006848d000a0b640804005804e36a40028017090a3e446d84017804e3742002c0271b520ef40138da921de009c6d4847f1b56020420185ad002e007c0118d9f05660034650823d1e9a0164002401780ae005c6d6405780ae36c400f80231b3e0acc7a6800d194208f44e980b11b4e009c6d4806708d2118c6da8dab0112437200bc0271b52005c6da846f085d005e02b8db1003e008c6cf82b31e9a0034650823d13a602c46d380271b52019c00b90dc80af007c0118d9f05663d340068ca1047a274c0588da7004e36a4033806b08ce11d42368dad1b6a36ac16b9164804f009c05d89d300ad009e0118d9f004e36b400a800d1942007c11e82b300ba3d3438684111b5e3d446cd405d8046367c0138dad002a007c159800d194208f47a68572802b16dc2d980151b69015e0138dad003e008c6cf82b3001a328411e8f4d1b2e015c2d680711b6a005402e84710017002c6d84071801a328400f80231b3e365c0138dad056608f47a6884308e61b4c20884e31b5e36c4031c56d21a5015e00f80231b3e0acc0068ca1047a3d3402c80571b6a16dc239891f000b00148ae4057804e36b400f80231b3e0acc0068ca1047a3d3400a85b3082643ec6d5873b1b423de46a9402787d2007c0118d9f05660034650823d1e9a01ac7a280f3081a11946da80271b42021c16880dd00c6365c038883700ad01c60e08da703860d2202bc059239d009e0118d9f03d20034650840d003e008c6cf82b3047a3d347be4023801a328401182cd1b420b4c6d3827b1b35008e032801f1e9a0034650805900d6310c0118dad22ca36ac04080571b52009c23583b90492090c6d980151b3a36946da9383063a0c8418c82b70b5a17046d38d970cba07048ba917107ee20bc2088db11b5e3e04340944480af008c6d6806500d611e406e802b121236cc2e392ae804f008c6d6806500d6009c6d8847b1cd603746d08909002a)) (q (ReplayFast.packedGroup 6 0x13b421387bf0f721ffc88e860717921452012c425004a2f241f349058c322de2481c5ff0b5523e64ba8b56834f1a345b540eb8706069a01ac0eb00691b8631e86470dc123d66858d690ab6359246dc68d050d231633688c18a6a48d245ac46507e922263108ee88fb306a443881a48ef71a346c1474d89ee0fe238cc36b01421b6631182ac8717148c1c546898372076a32fc2431a81179e6c292c28b970b3c38c4565a7221d4a2a3c547062219243278cba80a319b44dc84d100a10f9e47e83e70c0d011602290ce888b111432f44c7898e390a265c6052065131e6eb81910316371a23acc9108d311a4237c5e716f217b4505446997023b2c509431388d211d42379090849709bc6f6422187c60f7c30f942080c301247cb90ce808f011c86780c924be011c8678565018e4e0c2e2911900c2011c0f58eed219e030406393830aca172c868821b111216a410a868910ba07fc11080690db21f6495882fd060a092c5aa8a95024e1dec38c82a88497092c5aa84c7099612bc2978b4284971efc3e1874d0ee60c4c54b89c111a6092a3ecc6d900c2011c0f58eed219e030406393830aca172c07e821b11123ee42d482150d1221741e88aa500661f645979339023e22d40ae85df12e522d60b1850d196a436a36cc6d900c2011c0f58eed219e030406393830aca172c10d85c511123ee410a826d0d1221740ab831902ba3dbc32e92b1023e4ce42ef88b5127617b44d748b59e1e3e6c71792d51d5522261e98cac8db307ac42e8047219e03f406393830aca08542e28eed0182172c7dc86d9111209b47bb8ef325aa3852444c8891ef6102c7ba4889808e0854136885d1112102c77c92d51c31222677792d51c251b6602390cf018e4e0c2b285c50d1222d436c815911123a2a36cc047219e031c9c185650b8a1a2436c9072916b011c86780fd1d120564835488988163a1a36cc40b20bd1a26030804703d63bb486780c109da031c9c185650b9603f406485c51f72086c2d48215018a217434483c30cba1f6484e931b02c60ce444f842d0af91a262768319060a2a94184868902c60f4c36c851d113d159602390cf03d6031c9c193530ac9221e03d80811ba501de03b80bd224521ee16f8a7a90ef01fc03d80811c092186430855090eb03c47c948678d8235c2431c53901e5218636086b6909f1a7c35b48438a662e2241cc977130a25e436385c8906f13cc27e89f8906b26b430a89828acb07ac2b2821a906704545a8821a8f474a9406d87a290631b042bc45558d521a6c308838d1be2155435b482f809a086a414c52b1269208e58c897303ae2dca38fc5d70e3e1f1a0dec1bd037606d40e08f18837b208c0d981bd1d81208e7598eae902715b425040bd817a0d7a403c84f043e0caa402c7471306200e2968bac8feb020c15188868953021c41440d9818a036425447dd8cda4a423edc4ff09fa28ca3ecc061008a3b9a3e5c18703491f1e01c80e900d91ed617990348f4f01fc15891748f4703fc254479f989614b498b441d89e2441c3cf841c8f3b1a7c6b887590f2e03723cdc3931ae107860f085d88f33198c56047978132030e35586a901851e263308cc28f0f20143ee85628f070064761477d97be18545c4477b86d625ca3b3c61515451d8e588861515e51d860b78e3d231d1d5602a85a723e91d468828d348e97038493a47478a5614cc4d342b38cb20aca2b9c2ff041615ca3a2c74515f51d0e3a18ada8e8b25940938a7e8e87258c0938af8857f0afc15d8fe08e77308461a89ae80cf019c4b9472593522b545ec8d0318511c6632a865b1fb9174e32c865b270e312472b85d28e1f19c45b04137825e04dc01943ed828e0fb2240c1b309011c360d98e748e0f03c473847038a52357237dc52518451b9e03f8ed28daf038c75046d38b2a230204ec5950139065e29881968ca308f49bc463988d6510a318c0ff05d118be2a980b88c5b03fc94b45f3810647f22f7c0e11d51175e0c58e6687030cd41c044878a6e121a0f9c6c103e5173e03d8ea2830f071c0c345cd81f22f1a145c1ed051517263328b868b870c2c5df45bd8cca19422cdc68d0c71089e1b282268b330c24568457586ce33e22b9c6131ab515263338b4c8a8f199467a43ef8a620fba27ac1bd0e49134e29c8c00895714a455a44a78a623442243c6c90ef5120e87e83ff08bd014602891288903038c5f7447f84e23afa22ccbf1080d0e9e0e4935c87470e8c1d386ac889b0b4497b442f83ae1df21fec3fd03c510062848d7a87fb188c85e43f9895615aa1f8c3690f0907f611881fc8793222433b43c78a0e392a1e2c53724690ece6fb8305071a334a1d2c52702de164a1c5c4b1276a145c1bcc1231c390d363119308869319aca1a431f87261ada18dc09908590bae2bf90c702c10ba623e84a885cf023429990ad05050b5e331866516a50b4e2c8826a859b01fc3a842c180a62e62159c32d065e0b4c76242a787e24cbc74c42958a6a336a143c66123290a16105827b8cce204434b87ed0ee63c042cc425989ee15aa129c4ef1c6d08ee29e81af034a0d94613422b8cd619b41ee42298a562c7a112c1b503b5088e17f88068433148427a8f0683e7153431986b483cb022c1388be083c30f1c87741dd805a00c46038a6707c507562369360838b06ac02581a8831f2034322859682ef) (ReplayFast.packedGroup 6 0x2ea417c5910cae163c09b84d885530a9441782a89457074406e49dda75e122439f41738a4205ca4e0c33501d525de15a913885cf187417347618a4e1d823cec79d078925d62988ca692df0c2454f49698c6a18cc06e48d98d162c3242fc14901b91b36366896912d91f5e1b5875f814214fc0d545058a724b2c0d4885d030e05821d6c25107590fe69c3826886ff3344199435586fe0d849d7873f06aa4cea1d6c425096605bc670851a850b153c2bc419586ca1f5a0b9c4f707f100960ca851a800b0014282802480d70e0c39f833500260eb2012c285152a00144b98b79004a198c0d386970ee61d7c413877507060cd4692817315d20d9c51c806b16fd05ce19a8172804b0a141d783670049208e66e86b68fcf1f9c3fc8dc2804b0a1436180250c221f7446c4285800a0a14282c9730a4e2daa142c50512de217c2ed80250d7e208c0d38b79152a27944bb828492df2a545c08b7912ea17a44f24823804a08ec5c08505000a27044b9882316e62d8429684f712dd27060028025034e14d45748b79170225cc5b08b6b096625d433083a50a8220c2488c16f21511b3629385331689141658c802512222de44ee86bf12ee1414002866309da069c4e088230d9a2dca4bbc611075e25dc1b187dc93bb13b400280251382141c5c0882316c22dcc296896e92d314944b449c1800a25ca488c0250a1213b42348b7915d22e0433e88170ed62a54a0189e4920b3a9c2bd48d9920a25dc5a448cd8a7a06ba44bc20f17961ae2433c305071a0e447114005804a08ec00243e78cce42e2002c00506ca00941f381e30faf04d429e86c10a0e06bc55b857e87cf009409a800526722e040128b610ce20d941f38b7309ee2de40d38b4b12ee14ac4e043e7826a14f433686c1246a141c2bc857f1c8e1534038437182464ce2002c025000a08ee35f8400838b189c35b405d8726219a002c025000a242446c88cd183e225c1b58ee3110900162348005147600945bc805d041e2e0451d80250a7a04d425c837104760dac56481c507c10dc6012853d026a0f9c51d837087cf0ebc564897686e312e409a853d14620dac56481af01360f8202ec1351c9613b45c0805d075e4ce44bb405d8cfa205c3f4866d1222165c2c0865d060e0c241b883d700b90dc61b885e913c614ac4ee4371834e2a5c5478a8b0fad0016234800484f70dcc1b88467166d001651d80250a7a09ec5bc83e7026a392c0028ac9075e2b0411dc23b1dc6362c27b8a2e84772ccc5494005804a12e409a853d07c2013c0d7869f0d72001411d43e796f209ec51d80250a7a04d472584b907ce2b241d78a3115810f9e012813516f228ec29e897707c2013c0d7836b14562e0213dca3b004a14f40d384ed026a2de45688ac9075e28c454b8b7507ce2db4290827a9463069c33e8825102e2a449ff8a330a4228c2568c4ed170225dc0d3882516e614ac5a54a91952614845484a2b834e20945458ee3145614ac5194a8b952614ac5454ac986d64cda560caeb152e088c1f3c3e7152d14561b58514956b48a41524a3b804a1f6636082a689a7195c32d81e087cf083451d42a78a7a134c1e381350a0e15fc2bc804f08ae083c3ec4025854e00941f38aaf86763492552c671050d1b3674a8aaf1a0102a607b80a880a31b3402844a98d9a12a23cec6cd0f3904de366813687db1b341f643a78d9a0e9a0eec6cd03b90ea636683a894f31b347b740138d9a004a02ec6cd00b9299e3668b2e94b31b349864a498d9a393a51bc6cd1da127e63668d8c870f1b341c342278d9a089a4edc6cd15cd27563668a588eb31b343ac49d38d9a2a9228ec6cd0a390c36366830c926b1b3453348f98d9a4d723cfc6cd21b90b5e366928a84a71b3491140dd8d9a0372019c6cd006502ee366909c813b05ac3cf402596aa0b5c012809d126a2de44b98b73152a25d409381a7105a1f044398b60813b377c04e4025813a1afc33482a705ae069c01283fd16822de44bb825316950096153809d16f219a429c86bf069a2d2c5bf802516d5027604e851f017623e444f8b8116c22dcc411896f96d60fe62a183f891f32d8404e85370a3e02ec4b7897705ae069c25788f892df0b5c5bd8b5d16922d9c482896f0ef502ee04e853f0a7202ea04ecb61013a2de44ea897513a527562948b7293a7027444f8b810ce2069c4e0ccf1152902ee5bc889f12ee02ec5b049778c322d2a05dcb4112ed027604e80ba92eb184c5bf496f8ce213cc97640bb81762d845c08a95194e25ca47cc96f105a2a5c3e088f9099125be25784f312de25d204ec6cd16f21b04153836507ba0d34350865517da0e4449b8759138213b404e93e1014210b24e0c6c10afd0d361a686d292ef12bc4bac1a71a3d25be298852f12d124d6298852912dd094e5b9880d0f7a094c5b0491d8c4643ca488c1a710491efe68f864116611ee636681f31c9d0b3e1358e57059e1ada1d7c61b0c2628da05dc52301750a9e15383e707030e041b3833b075d0e061c783831c46035c06282f507010a9e5aa83e7194a0f9c1ee8ae9054e2dac2918b7914722a5430d820d034e09ea153cb6b0d7e19a47818a9512e6049c6ef833916e6208c8e38b6109da0a9a1f3cb5516d611a41f38b808a2b188c05082aa87cf2de429181a716fe184c143882508463352012c4250a4a12c401285db10be))) (q (q (ReplayFast.packedGroup 6 0x41bc2069062952f49fc9278de48fdb12445dd464b8cca20443f685970c96347a511cd19197234523adcbcd0a4e262a17dc2fb0eb5257e5c6852712f1225e25d88968f3b1e745cf85211751254e3a38695167a1aec54b85271735251e4a98533144525064a085330a4a251a4a0c9410a4e28fa4aec95d0a6614944af495d95de149c4ae4b5d8ce218bc293852512f124be4998523125d2c3609a8b0c96b719c46ff80b896af06dc1a0418f8cf2205c40c87e9031d2d26043808327492d1e42e82ac8993192c264483d895e20f25a1c08701060aaa57ac85d1a6d1a4e34a869295c72b8c27c8af49683244427c8b4a933714ac4cd4b3d967a140427c8b8e967b2d0c27b8b46966f2f1427c8b548c0b358c6b686051a95255e42e92c10559254e4a9852512ad0c2e2ff8c14826f04d41b18bed061604da597c42508850d76345866119d90c2e185825f06ba32ac0bb4b2b8d3e0d941534b0d8a720dac0d7809b26724f941e34acd922e4bc442d4ac98556337c156401f93b6007a54bc52d104928563458824936326c44df8207142910de30e852f086d25ee04a80dc901f12bc40746bb8d7625ea142c6c105091b7633386dc869b14fc1a647f5810e1fd223fc0e108fd046631e811883bb00a40ee493587a224d2549c6c91d49221e3608ac88b9701f4443434f869e172a13cc66704f120f6294883c874b1a3c1d24a6d8d164e4a0c7c663031d086634682189497016489b46838d8a1a0a51dc10d1a61170e01485c282ab1a2c0aa41198d2204620f2c2d903c9077600e81dc946b03bc7364a2d8d1e4ef23edc7db14d9288e2938a9c8fb728b43ed850114951b8601a88250dc2233a501cc9d1049134632e83c309a234f24fccf9b073242024f7c9870a4e2ef24d0c9ef134214944c049ef8a4e14cc5d0497d826a14f407945e38d361a7c15242fb8a462cba14bc29705f5174e2f185330ba5210e346868b14051b1ea18899689fb13f460e861517591a4e36388430d2520e6346868b13411aee290897c8d271a4c3638a9310710ec635d83b093d714cc4d449cd941213dc4ff499d89ee2afa4bfcbd909e62fe2496cacf09fa2ac2488cb37172d242685190f6839b073c0e686b891a737346e48d331e2920ce347868b139920a62588910902720a44f5852d12591efe1b58b3c8f3b14942958c048ecf0dac3108719055a026c2c543af875e28d430b8b768e8b1d144c1852513451d1629985271745103e2078d6e8bdb2b346b2841320b9178e4ce852512fd174e2938b9c8a3b19ac30f83c488df08144f2443786461efa1a4c427158d0c8e32384c2806b00d42378b0d0bc50aee347868b144506f61b58348836319c43378aba82cb4e444f7411b8cde2e4a023d431136900d62f1846f0cd600d402381b102ca0e4c1ca81f3037a046a10ac745062906f62ed86211212037433580d506460f0c95884370a6e1d6404c845e82cb178c23785db0b1219d402380350cd6242428680d5063a0c8c0b280648363015401a4047808e178a08dcaf72266085425e81ee820327e41b383b080ef046c19640678ece2b6a023c46f0b1200d433589090bb616a402a80d5046208cc0238fb9042a019c36081f3159201dc88292b1060a0c6428e8a3a80ef07cc3ce4067921200d402a85db08de035411885890cd63ee402385a90b5a19d484f850d00ce4c9495883df09420c142e98319077a41ac77a8d6720ae4094834905f03820aec36f4067921200d402a85db08de035411882150b1219ac1e88a6713a600cc419811f27e6019c29f80a12535019e84f88d3165617b45748067169100d62f1846f0bb6508430f866b006a0354191807700924ac206ac589280e0ef47054077863a0ca41918d7d02bd00d623785db2842187c603910511a61aa4353869b0b123b546b882651be22d0449382f3152e00d4564807710ba431c0d5857f09da05745958fad048a406a01ac8d3121211bc2ed94210d52162476a861f180e1a6c6b88265124e1ae46f88b41152e0bcc35b8633220a1a9c0d880dd00ee00d42bf83ff01f2501c0d5875101a900d62ed94210c3e1aa435385891daa19ac484925f1026501c080804f27b23ee498081bd1dc23eb480d8f29006a352a54bd09f152d06c633a81b10a9e073c0e5909f0a1a3b947968d4d1f5e408401ac10d00692d4e41186b705aa0cca5a6cc2b0c2a2ed20b0c3d302c12d264fb85ed16a92a5e5a48a9714ee2cc43208d1f0a9227dc1028a4e96931a2c68d81a6968b14e4364910e960b02ec5824b41968217b45bf8ae904a228e25a0d16b13752cde30a8bfe96671dec5e64b2f8a5e2e8a595c8d313ee2c7e666893a941f27dc27989fe93df08d416382a48bcb2cac4dd45e38bc627942f28b7c8bc717b42f18a0e906f20dc4f74b0d8b1224242ed83db07a638345454a97968217b454b89f682c316241ed8a8a81ab03540b04b05826e15da575c535091215ea573c149066105960a3832f008e26e40b24a6f83ae29ba568c3db14b116362c6813695930e542a786b89583158c5c2912491b31a3c46c4a9f96be2dc254bc5290a5e27aa549c52513112a4602781ae817f0c141be8bb12676334405f4a8f82de1672545c66d0176299a51dcd3502bd27ce90c832a93df27bc27b89f290bf217c1994a3387260372518c3bd1c1128be29d8a2f09b20f3c09b4a2f87ae) (ReplayFast.packedGroup 6 0x143451e8a028a9743d4254452b8cc22094578854b0a562b4c4f44829823614e436081bd0b1a046c29c86c1037a00d453b88870d8202f458382fb0d77108c143458d8d82065415344378cfa205c40c87bb086d10ee5f78164861704cc54842ef95e61494584411b8616046c26c82ef006a201421d44d98d1a1a2c6748baa88770a1c3388aba82370c2c3608887017a2c1c1778035087630041438671023510ee33083f90cf21904338866f0c5e264c57f8a8f17f50fe6330881917e21dec4b6430b861600d433e82ef0d762064330899b0ef6304a185c8870d820bbc01a80bd160e0fe205ec305071a1adc5a98823028e0b4405e42ef90060c2c5a68a77006a19f440e87a10c220bbc054866b0cea0f6c1e983b3087623944e9858d0d3e27f462484d9099a2d641c98fdc89b31a7448184d88b1b20843c7881f0fc620d45908ac1175910ee30a8911147e426c5bf43b3860a0e341b1837f154e0eca185c0350cfa20743d088170f9a0bbc33a8a770cd61844360853526122d3421d88e507a60f6c1858b0488771a5430a8911106a2dfc5888c13213612cc0b7843b0a351366335865d0b1a136235dcab30cc219f441286bb102d200e5a08615122213e45bf478599ce2a7a35dc8030d751b8657e850115c915961b1838d0aca37c2191c6610646205c33b863d16c50c8e3dd832285df00d433a82ef0d261df446786e089fb1a3c3458af885df1e1401a86750d2620a427e86750d2609ac177482986c60e346f8825d10461b0484f86750d2609ac41489790d1617224bccadb181626b2414ca15148113f627984fd0dc21a3c3458b0089fb13cc27e898712f21da43b9911d104219e4337862f17f6264c4148b9292f3265430a8a9b1a9e25e24cacadb1a9e265255dc66f17f92a8633e88170ed61eeca188abf1606353c4cb4a4195b6302c4ca498795da185458048d3895e1b72135c69504d51e1601a8a770cea1a4c6ab86e1850e19c43378abb132630145e042ef8dc22094346868b154232cc46742b38cae0aca176c6c3275e2774519855084d71df4033826b024e20d2054c9c113ba1cfc05486750f0a227c5208f5311a60bbc96f82ec91a727749d791e10aa11e161c186c311a60d9c3c248d381520e0c74988d3166d122e89a8ddb0915234e29a86c9015213b4577857e8153270405443ab83fa0582135c77d1636019a054ca41184602a417792df04d60bb631083670556021c2c4866b07b60f4c38089d30aea31249c384cf075509ae054862106ce290417792df05560bb4603910504d62ec419a8121030102a66118589148202fc5e781fd272a05845208c2301520e142c4867505ea03ec3358335157a060e4dc8d348153308c520838505ea037c44389dd272a3e3405f8183275e150439f8383015200d419a89270d5250842e28751066204f4263898717b5131e2638dcf1982341c4694c2394821b0c1c1873f05963372545cc0707be0f041de8cef14bf312472b85d88e03097c54543f98e8a20920fec30703f9099e14782670e020fe406d84d28b1717fc027858a94830e0c74947478e8e30021d5c3a307560caa51fce2d18391efe29e89d5006613543df452b948214ac2908a3e8693205c3dd83489483297c3bd8a4086930d2455843799a120de473d4c0b824e2c6e9d98b1b0ced30160938788943719d4349499b90321dec40b868b1436266c4004c0192be13e4366496d92da13e44c74bf19032205c330877b14362da427c8be890072acc4018800943b267450e4b89850e2cf659e861d17e12026404874a9667217496082a2942f1aac15644378cc210dc50b8b33171110de213843697e329ac2808a38886f2e8c21b8a6286470c8c4004befa72208b455a437f86fe4fca553d391154d2fb627f842697cb302c7e04bd197a2289243dc87b14252f6e33083c90bc22dde4c78995217625e21e4c67107912b2e5bb8a1082ab189c0aa40cd810e020c06080cd159528ce06b8395104528061ca8a328def15b43ac83930ded21ee43d8b3e8fcf1f9ca194297809a0a5a4f4c9e914012f4630e8af293132f4450543858d860e146b8498797b6261c259898897b712c4257898e82e7075c0b94bd18c3227b24f8c9bb0c3a27b24f4c5210a5627a2497c92f0a4e14c44f84bc98ac627625e3c0bb0aed240e32b8902977f1d6486d4bbd985e184c6144bb985b233da5dacde70c6d17b62f680049753198c9244ba7884a166a482c9050301087e380821f0d6d24160e5890497432f2c10786bc973f060c0e481cb0d712e7630e8bba9737306430c8bac90d30f0c4344b3799ae2cda5bec63f16f91d6e3ad85310a46268a5cccaf30a5e2bea54cca991c652636278898c971f148c298898e970f186c4a74b6f96de2f445ed49fd93fa0a925bec66319d5070e0e18f368997132c9eb45ed8bee17b25bdc47b09492db65b68cc096ef184c5054b75805e0f8a1d8ca09092227b21c3c38707612db6263823911a522ae4558d3691a314d487848c9919216c42d9906491933fc42d78ffc917f36445b6901491573fc42068ff48cbf197ca138d2d047a3eea32fcfe90cbe3e9a442c05307c5212e46888bf115622144258ddd11912dc62d38f108c0b3e7c6fa82731fc1132e265823d0c09132e80d84cb20752db611e905496cf50c452d4b5f807200dc0004aef81fe4ae22f6c5ed1ad6)) (q (ReplayFast.packedGroup 6 0x1e9e6b18d690a2633ea08cc03502311e2636487538cd61d4a3bec667107d0a8609a8b2b2595013602688711c6a0a8486540e581ca1e9a2f8c4130be10d461a8811c88e31c443c984e308e232f2268ca4f05be2c9a017c02f09a11d9e06d91f08037006c5ba4431879610c23a9c61f21551d1e16488548c6318c451b4725a4fe493c35a47019fe211c47fc46f78bea1a12166ca0b05be29c215cc25f0a1d07f612f81fc83d307a415c82cc8dc32ed46f246bb969e2a3442a4357a7222d3c1ab46b1982a00cc10989348d5f0f6c05d46478d82221c05e45df8cd616842ef46418cd2190203bc0770cb9190635f8f028c7f0f4c5824177a14605dc2bb463387aa0102317c6711571182629f92328bd30f441ec89d28bbf0f6c26685c187a6299a2d5c6650cce2ab22cbc9db08bd16461b18df68b170bcc23486011f7d14ae528812712a1141627784fb13c1081e103915b1375081e103820d139113f630d89ba89a7170471f4435879610d2268d26f07c10fe61fc8596899f0c141b18937071a208a1fcc64707f21fba263cc210fda2e02253cb2b272d122e0c591a6890f186c6f444378b2a26c214cc623053202e21fcc7c10e050fc644386f687932e94624832a875b006401583e287570e5457343a5871a1d4a1c3c04907c50a9e0ad933883870d3415341bf837e070c75841bf837606fc77b4361a7821b241b48def090e1ee424e838686ab00c46544323842e02fa04fc09f07c5099e6198c1d094e2f7a12dc20b127105ce0b985210a4e269a0b9cc090a5a268a098c75b100102e60208173176601040b980b90262269401a826704b502e60b9804113d60c8c01a8131154a02e2191c173008234fa05cc035026205cc020866117ee1a2c41382870ff218fc05c42678ce234fc143425b82e601045fc42318cea25fc392417384ce05cc12d85e9102608c212dc25b154505ce12d82671306096c05f804116422e6c0588173172d099e12d803500821b3c0c78b5d04ce149c6bf898085d71a343458be8852319c455f4267806a18bc6bf89a08173190433085530d8202e421287ad2175096e30c82670bd2096c29985251265099e4a3825b8c3208c601a818f8cc2063c31f863d275108a63c4863d0c9233f20fec59103f90716364857a8203030408040258a4e00920c2c355176102fe3618383006a0fc478480be827b3b8c4dd40bf827a010452180bf030a07147718941136a0aec55241c5827a06140208a430bd106160208a43128e04640e289c30ce206120e2c207143d06164a388db138905261b08926827b010456a80bf161e0bfc2e98a71184a2ecc4d48bf9075a303a098c0410d9d046608c8b7d050d046e40b87e9279502a62808228812b0adc36d40418152046c0a480cd0b1219ac09883db07a6274c0e2816114ce13440fe823104b6133c020836b111206bc04a813d0c661abc42f413d805a2e844be4041823616240a480a9019a04c40b081fd049a0f4c33583db14ce133401689d309a207145838035030a04f44a98267104a010441a82910bbd099e1188661100628743c2828710221a5c31f86710ffe1dfc30486e10c4e49cc6c984d306de121435e40418292188408d858912ae19ac09883db015203341e989d3038a2c1c01a813d12a60584016818514ce133411881fd09a2209441a85df0082197c742413d823616240a480a9019a04c40b0802d0cd60f6c1e981c5030a299c26684cf095a07f412d82310c42274c2688b07006a1984360888703e6230441880dd09a60a442a080df0d660bac4f9813d098e2ddc33883c90cf2200c2459192838b16241e983db0e020eaa098c11b0b1205240548621006a19ac33a8661038a0c8c355836b0d260fe4583813109da200c13388ef10620a1c2a086410ce20e945bb43f98cea227c098caa10efa04c2191cc071592013c54583df13fa0a941de809505f2484411985d884cf2b8c2798a44838b046c88283050b12065633588688293046c2c4866b064606540a4826703fa13b458380a914ee0bcc01a866102c2030406792bf094a071446e880d050e44543388a1d0dc21fd4569886e838b033c1e9866b0a6a16341b6884b21de48d42d2831682932fd41c68323023616241828a77006a19840b081fd0462093419981490f0a10dc0f184d917123344408863f1bee1ffc304869f038905261c6811b06462fd40b08231060a0ccc0a489f316a2133c335858909a212ec53b80350b1a1b040f9890527b20fe42e180df0d76131c41c41958646065458380350cfa205c3b5881914ee14ac412858d0e89065608d8323060a2d445fa838d006a29dc05482f302c2133411889f30cbe210c4128745032a27a2245c4ed07f204d4153869f0a0910de0f1874687f330045ae83f90cf10ec61d889e486472cdc01a843682f30d946f84131864613f4412411b9052046c0548675094216ac1b5858b183e0f6c1e989d3111214f41b586210bfe10ec76a8c1514b2275409881790a7a2d641c986b10d5e391c24580dc8b17046c2d588290cd619d4603889706d618842ff858b0ece337c155489786d60c141c68df107864ac47408d3d0136002c41145ab919e20a408d81e30cea17fc47284ed0a7a04d472586570b561a6c354889703512396414811b03c629dc01a867d102e20643b58b070a55233e4148a770cea00d42ff889f0cea) (q (ReplayFast.packedGroup 6 0x1ba437a80e900b201f421c80511f3e077436b80cb016e37d47f18ffd08ae4c9c17a8313055e486a0b3c03f022234d401f805323ea0ef41ef861f0a7e066c241403f89aa00fc022816689bb137493b8ff8808b014402243eb80a2105c0228d36807f13547fb803f1fea0fac20b814b1a6d0fae26a8ff7007e3fd41f58ff124f23fe42ab813521fa3fcc7fc8b6519a23a321f5c4d51fee00fc7fa83a18812069a16dc8831ff100fe01f84a08563433c69b403f807e1132097c275101100fe26a8ff707aa00fc0a58d370822001201fc4471fe611ac22b83eb1bea017c26a8ff708723b5c26f8f551dae06d40718051025e04d40b3916725823e7c7f1803f074209d437986ef0e821c5451a82b1269a3fbc16d8fe089af3bc42f7444d87fe3fc2225c5bf0805039602c807f01c90bc60db81b51fde0c9476b42e580b228d426b428b88c63fca0e9c4df02d3052c76b40f597863fca028c051034d03961588874812710f487e8ff280a301447fa80c901263fdc204925f1fe1024e7cb809281bf06448a7881a812701447fa80df11563fc407d80f500be11942058fe31bea3d547fd807b01ca1bc40498ffd056e1bf40da80ff82a63b5a072c04901fe10e421e8ff3077e03941ef84d51ce503fe42081591ce5024e02480f51bea3d5407d8fe301263fcc1df815902a639cc76b8e5f01cb21bc17885a71f3d024e0288ff508ca017c07a8df500a23fd421e807b1eaa03ec7f180df01263e7c1d086ef0df228d43db8fef0d663fe42ad90d88127169c30085090b3d014606f8c7901fe03e407e8fe31bea3d5469b807b006e01640288ffd0126032c037874b1f3e05a40f78651170603947f8889705161bc47f090c505623fcc23586fc81cb01447fe80ff1fc603f469b80f91bea024c3a580b70ca1024e0288ffd01fa34dc7aa80f91bea03fc7f180df0dc61b948c086f1034e05a40f78ff703a639cc17283ff1a6e016401b807b1fe21c0420984d500a628d40728ffb1fde3f840498f9f07421d2421c8189031a441416dd36f1e41024e16d85a70872112c136809285cb34dc0f78ff7006e15b493c8ff10826014c7fd84a108720e840498f9f04da09c42d381f188963f820f7c41b08223fec05b8ff083a71b94378819105e2239c23f8f9f04da11347f04169837206dc7fc86b31fdd03061a98fe080a303fc7f182b701fa34dc02c80f91bea00dc03d8f5501be31e41ff8ff108e621c47fb84111ee61b8c37286eb146a1f9437887651fde06cc0da8f211dae01447cf874904ea074c51482e480a303f40b4811701820c9453c83c303e207bc028891490e30ffc7f8847301fe3f8c15b80fd1a6e016407c8df5006e01ec7aa80df10e21bf437888891496225e02a80370ca2169c4378e9704da024c47384391ce6135416d488980f634dc01b8a29149521c67aa80c503723d3c7fc486f87c20b0421c88411ce5135e3d784d68287119407684950f6645c48c081428fe3317435646098cd21afc1fe4303a2662bdc25e428385be081434a881710421d5c3b5830305051306335860886971fc447e84c1069514a61b893c68757463c3b4877505fe0dac28a824d068e05ac3af43039c2e0c54181878f1196468c0db886d0a520d020a8c1510756275a433c4f12871218647c84a910c1217e6518ade8e334ce41b5875f02220214437933906d61d7c088808510ce4ce41b5875f0222021442f871907b20f44019825f233a448a437c51510cf0f443fc485f8a7e19ac48e472f83ae1e3c397839f177232fa427c69d1c8d151e332854689931f04264484b8c3a199c40648438a4211d641687d314311106333868b14da193472c443f81d2496216dc5a707b9093e300847484071bd421f844108da020407188e724360764101824f05b609fa0eac03701c2075454380908e1f11ec51545ab8cc616aa366c07f252514ae2958a2088df272c2378ad715862882237ca0d15ae29ca0d3c84f066e2e0454a86cd15d2069c0ff918d0ee620843878678834f1b345748337152a00140d3897317020104421846f06d60f5428e8b5516e60dc4274484380820bfc8c68cc90ee620841ea86790846427a237ca3908de2a52366c005034e25cc19b8b8111aa210c02083650a3a0e346f883d90d9a097c0f14843834e25cc1b280050cd637c4182884311be1b04310893725ed210e0d38973066e2e045b583651bee05ac5b98bd516c11b361e88226834f2a5442783371702062442180b903fe1b3433081a710961a5e34b8d45050d212e4218b4b0c2a2dfa421c3371702210c425484f866e00d45c0484390860f545bc484b806a0cdc5c08b550a622cdc60548438b2a001219bc33715290eae3b38f52866f0cdc5748aaf1632377c5b9833715d20c141c686bf08020ce45aa8867238e0cb44b9814f187d0cde54a86bf000a0ce437b91c709da2d8472d8b551bbe2dcc19e89e51ca6048c093897313820cdc569918d147207fc310836b08760eac4b78e2317960e4c4ab8a29244e069219bc5291a4e1dc2075c33701d520fe3dd876b107314c458a483583fe4eea414d33f04fd208e6f8838d109d1fd620687f4859b0b3459c481394c60b7c502480383e6221c02e80dc8ff3084c10880328feb2d7c03747ef81d201ca3f6c05f010211ac8ba4437886e26fc5428205144d1ee602a804f15911eb6041808908bd) (ReplayFast.packedGroup 6 0x138c07f8ff6807f014495f83bd0aa63fd40038e731a6e00e407690ef08c200fc7fd841912d500fe7fa83bd21fa3fcc01b90ef090a036c69b80ed000e39cc01c855300a21d5486c87b30f624604378806d1452011401f8df4808b001c73988411ea900fe1de804f07be14dc0e282f8806f10e421e83df009e37d2008c0071ce6073c0e58ed71eaa3c840c58224800f00447fa80071fe2012c7fb90c71a6e104402580111fea431c69b80370b9a37d40038ff100a63fdc2f786e30dd21c4439b87c9007e12fc09d810f02223b5c79084df269900fe0258ff7006e00fc2a98eb50a063b5c26d810f008900460038ff100963fdc01b805108ca102403987b30f5e46040268ff3012637d42f78d3702963b5c7aa84df036a0042049c44f014901ce0038ff100963fdc3838f54809b012c7fb8409006e00fc2a99171230239a426d81d31ff234dc2f78f55022637d2003c04b1fee0ef40038d3702963b5c26e83ff1fea0fac5b04007800e0ffc7fa4007800e37d406a809300963fdc20b85ef0dda1edc374873701c200dc01f8553092a119c022cff911160134790400780963fdc01b8051014602942e6844f08723fd47f98463008a34dc076841701ae1ecc3d891810f4a3b1c03780731f3e001c8bc828d085226dc05b84ca81ab0ef40258ff700a2040c08781111dae3c840dd80d51bea13740a0871b0f6e067406bc0370b9a3fd402880a500963fdc01f855301da105c0c640d5877a043c76b81111e4206ec081804b1fee00fc2a984dd02821c5439a804d89023d52025c03f009a012c02984d5077a47d469e85370c3e120a025c4d501aa00dc025804d077a34d489a80d70441035601f8051006e02940518623009a056469b8c7922f20a3414f81151fc63f842758ff91fea3d54072841909aa1d547fd404d80a200fc01b81591a6e154c7f8804d1fea22ac23280ed09aa043421c8143092a16b43d9918101aa17bc7638df51f3e028c22e85370b4e0a7c66d85fc822b15a42b79262821b03b401b803f0aa6014496f8d3d1bea0efc2f78ff30dda10f437f404d9fe200fc01b81590ada3d547fc84d5029e142c76b84e3022a1d4201bc0371bea3d540cd8f210366068c0258189007e04341ff804d0197431c69b404d9fe2154c63c80e903b61cd439b9181009a3e7c76380cb08223f8c7fb886b09d5013655b845718f23c5c146804d1fc63f8438086e6821b00dc6fa8f5503363c840d98189007e154c7fa80f103b61ce43db810d1fe211940b488ab093505a67fa810d1fe211947aa803f0aa6062407881591fee10240b4410d80a204340ced2bf1a6d043601b8df51eaa066c79081b3007e154c0c48ff501e2076c39c87b70e6a46040d1853900a201a408687ef1d8e3e7c8ee8cdb031a0a5c95189b6831b10e4227828b0929043603483bd006e37d47aa819b1e4206cc01f855303123fd407881db0e6e068c0258083031a106420b8ffb1fee13542b78d3d0eaa035c3af8313006500de01f85390312154c04580451a6e3d5401b8ff501ea063445584170d360ef47fb84d5090634f207ac0e10bde03d43748ff90e6e1a2201bc0371e4206747aa80451a6e038401f81890aa6014463c810d1fee13542b684eb1ff211540dc83ff07ba076c7f885950b4a16a439a84a51ff600d465787f708fa23242f8410d810a03840c4855300a20ffc7f884110bde1b9437486f10e6e076c73281b71ff23fbc23d83a705ae3f8423f8fe2806f3d540228d37006e0384045803f0a7206242a9805102d612040d587350e661a7c8c087150de217bc0488439031a04345bd8578821b00fc26a856d1a7a3fe40a783bd1dae3fc4086841e831b4f8493c88aa82d305a40da822509be004439841678bde038494f412d855e0372008c7930e220fd40088140822703c402880830146029421c844f1fe6020423184950f661ec48c087a51ee63b1c0038f9f085245e414693d71fc61e7c1728fee81eb03c401b85ef0dca1bc40489363087203d2006c051001a0ad47fe879f1fdd03567fd83e91a6e45c48c085ef00de01cc6fa8007136e32bc40588c90596465a01fc0d5007e3fdc8e3889e81ab03547f8812d02ce111c7f983b908ae37d422a8453087200fc0a78ed702b234dc286811300a631e40c68ff909c62d842098ffb0cfe1ab409d8189033a0754790418d82ce01448694167807e056406a88ab066e1432096c159007e143406a84a111560cda08acd3708ae37d42238ff309ae104c7fd846b0772045493083fa822b34dc07080370872014c3ca86f1012206240c68c3d1e41044e01f801b021e3b5c06a8ff100a631e40898ff70a1a056469b89b90b423fec20983368227014426f8b6108220ac206ac053007e31e48fa80d51a6a44d42c489b881af045408983bd18f2112a06ac03f00a60ef41ef91f50a7e3764096803f00a647d41de83df02ce3c84028803314b203548678719037e077405b8ffd1fee077c2ca84591f3e3fdc02882f501ae036c16282c90b8610147f08fef1c4a0cfc3ed88a115ba08144e844599a6e3e7c21c8fe31452032c2b886ed1bea1edc22b91cb1fe906fe7fb83bd00a21d547fd92bf1a6e106c0df89b713be14144f141bf85ea036c165845881ab00fc02991f5077a0f7c38c818902ce3c8493c8159029e3fe40df8d371dae3d540748a3b06261d5406a91348627))))) (q (q (q (ReplayFast.packedGroup 6 0x37423e8ffd056e0b0c15e8fe31fde3f841a9936f00061f2a021c413089900f669b80e9000e39cc02c800f002a3fcc006846d03720204289871f0bae1c5c38e921b0e620abc0ec839700430b749528fe28023003c0088ff7007a3c840428043038e00840a98d36804300547f9800d08da06e40038e7300a2016401c80e900de1b8c37487930f22008439b82af03b6037423e84791ffa3fc41dc8e691d5a150c315842a808700340038e731dae010c69b803901d201bc37184710899010e01e80151fe6024c6fa8457014a2d8201ec0111fee003400a8ff3000e39cc08385130e1a175c69b87210e2a054c76b841f08990046007800d0372001c7398559019600e47b991831231003e00380731ce5003600a8ff31ff20034235806c801b00347fc800f002202447fa4011807a3ff40068ff7001e07bc065400f807a3ff40078fef036e00347fb8ff9002a3fcc04080071ce601440218d37007203a47b980710dca1ba415a82bf0de21cdc7f184a9009a00446fa855f05122adc7fa4043807a3ff40078fef001a3fe4003805100b6023c02182bf00a612a2047cff900be01b202dcff9001a001c07880e301de3fd46fa8fe30106004c029c1cf02c5010e01e8ffd001e3fbc0db80151fe6020402886fd0fca1bc4398804d1bea010c867404d836e001c7398191007e239c02681d904da3f8c1cb862c807b003c7f781b7002a3fcc04080071ce60b0c0298df5007a038c01f805b019601c602c808e80b700347fb8ff900b634dc208806c80b7014c6fa803f000e39cc071800f1fde0b0c0db8ff9002a3fcc04092791fe2017c37e86f1246e016c4734053801a3fe40288c7900a60244038408f8e463dca029c00f1fde0b0c0068ff71ff2014463c92791fe2017c02980719fea11ec55b85cd08ae0dac03890cb0945014e0db80151fe6020402880f10abe398492c87b70312063496f400f80a6032c029800d1fee003c208844c801f03a40038e7300723fe40e8805100a611ec47c8fe11ee61b94378800f1bea0644047847f04da3f8c16492b6801f1b9438486e30e9e460407480071ce600e402c81d100a211ec47c8fe106de00547f98083156e17343cf870f05ae09b40c48ffd27ae0abc7f182550d9a095c9a5800f036607da029c00d1fee001c7398ff50abe014c69b80391a5d014e01f805281233fdc204806da4f23fc2006cff924f20034036803f00a622aa036cff900a2018a029c85d1be900367fc80071ce601440488d37007203a403786e50de2003423d856d094610e422b8052801b001c73980911a6e00e4074806f0dc61c4406f8ff9007e37d402780831fea2d8493c8ff1002a3fcc23583b9000e39cc0488d37007203a403786e30f260fdc33986ed0f6e460402f84ed0102014463c8c7718f6073c00681b305e206dc7908fef022e1e7c7fe83c30b6a00cc0ef86cb0212042c92284b6801b020c00a8ff308d6017c04080510fca0abc00680dd1fc612247fe86cd1fc201b424b403f800e39cc0c8803e80db10e49b84015800e39cc00a8df500da00fc0c88f54815b001c739803908ee11e47f98ff10822136c778806e81470f7476d8bc680b709b47cf82751fc6022c30282c500a20bd201fc0ad00aa02dc69b805b1fc600fc4db829d04da035a01fc05b1fc602dc69b80ad00aa001c739803f020e3c840828ed70b4e028c415826d04e207c2051cd3700aa02147fa8c791156105c1de87551fee100c26683ec80b702dc02d826d014622ac1de91f721dd028e05b8d37000e39cc7fa803d02ce10e421e8ff3077e220c7fc80a31ea902de0289167015b024406a80b700b734dc0038e73007e041476b81071e42022c41588ab077a43bc3b38d850f96179a01fcff5000e39cc01e803f1fee016c1df80ad012234dc0b385ef105610e43728709025612fc05b805507bd035e13891b31fc102de136808b00a203549b68604815b102487e8ff080b700fc0038e73007a3fd47fb8ff3087a016c69b809180a24afa02dc41702cd00fe7fa80e7000e39cc01e805b1a6e02447f9843d26c6059c37988ab08321c2c93c8ffb025602dc25f803f1bca1432048c05b1a6e3fd407380071ce600f404590fd1fe222ac3fa81670dda1edc21c83bf01ae0b6a02dc4ed1fea039c0038e7318f601247aa81531dae03847f8805b1fe60efc04881b5007a0d0471c84390a8902467fa80e70aa6156c7fc80ad1e420244072c491034d02460038e73007a4904048405b88ca06d402d80e7007a01ec21e83b9012221b41a086f30dde157438587150da21e44094881b060210a427084e50b0e16f2070cf5502a63b5c0da8ff5000e39cc93c8ff921fa156c7f9843d0681037e09f8ed681af23847aa40d59a6e3e7c7f18a29118501b6223806c8147001c73981910ab603d2049c0071ce6064401e848d1dae04140da809301461c2c09580d5087221041a086ef0aa613bc3c88b1d0c7243247f840d59dae024c052ced7000e0ffc0b18ff11cba3902051c093000e39cc0c880e300a21bcc39a8841044a10e42a9926710ca3922049c1b5000e39cc082805b0322038c01e808100a231dc63d881b01be1c4c38a90eb0aa61bc43848735108204ac0948439097e01241ef8865076e3fe410186d480e706240c885cd1be901b623b80510949014e4208df4809b03bc905404b9dae041420f404589b6) (ReplayFast.packedGroup 6 0x29e06a80c1142600d4010893b1412281406581a70cfa27fc40f8bd50a861f8c6f180a681ab01c406a823b1425035606a89cf019600844f489c9006a1a3c412867d1312205c41a804081ab273c038866d139214ec0608a13006a032c33e88170ed603548c683d51416247410340d580e2030450980cb006a276406a83d500210356010867d10421e3c40f87e3139e2724504887d10f209b4294893b0a5a075c2b19125073e09ec2b340cb80422732060c23b00e301c4509802113ee20dc01a867d102e1eec2138a0480e327dc4e48021141227fc03889d9018224ec09388730f861dcc5578d4f139d030603880eb13b101c650289c9004228244ff89f7034e13ec43e88790a8603043b8878d019624ec0eb812707de1e1c1cf839d062a124c247816d00e225da065c02114122a644e486670d1a069c4ff80c1105a27dc2a184ab13da4ce42f240c1804228244fb84fb1532349a05bc66d11a101ae364806a815f148c95440ad806e2b7a054c1c906a1029e2808bc8814b194c159409586322a9a049c05516e101ae062810080af11f45754021940a008449d806b139e05bc02b89f713fe12cc29a85271bbe141c5098831084600d42a08d5080d7015c4fb8887004224ec50285270d1a377c0bb8a1300d602462118035050d01ae3608cf30a9a0e344438d810b222184752849f13e1015e4e48021127627fc4ba809280a7049c258816f0ec22e141a14021940a069c0108a130846014c4fb852309fe19ec40b8e2713fd014e03580211426108c33081a7140a1b044ff84f90cf6205c40c876b00a618443bd89ed0c46187c00840539426272402b8ee9139e01b400840219a860254048805313ee28146ab89ff0bca008204ac3391425024629c836b012219ac310923481230ce4509803500a627245058a1313ee28441a5879880a70ce42c6887f14262c3438c804100a60f1a035c9c9012227dc54985070a6a21fc142806a81230244049cddf1425024625f8a0f163e12fc5078423006a19dc40b87bb0f9a284429c8369140a0e2c1bc854106c227b2047caaf142501ce39787c280e314b413a82771bd501be330869680db46340ff863280b71afc267405987a21ac2029c2110d5d0146182837e809b14cc30e880c8097012c20d841120f1012e2078d76808b09841c4404383ce11140eb8436807b14c46054039806a19e201bcabf006e2ac427983490ad500de0d38ac700722b3c01b8aa3006a140433e881f0fc600f4054403f806a35fa01cc959158e00dc55185250d1a108c0338b30806f2b1c1ea8adb006a1a2c4958037159e26742908824806f0f5456a8037007219b40e1403987aa2b5429d866d006a2b6c01c8a89123a061439f8a1f14fe189c12882070fcd00e601b88a70a7600e45678abf0a0e3a9414283cf0af228bc24f90c30eb22a544ac8ac70a8212cc27383f315b225a4417822f0bb100e64ad852d03ae2afc01b82590e9a20842a0878f073a0dbc35c40378d821b0c5678a89133a00d433e881f0fc600dc4ad8563157e150c56340378d822b3c01b8038807b150c55f40398d8224b45588acf006a19f441e8abe806f2afc34f869d026a06a40b58bd5158d008629185c8802b00d45524011802a004410b82f300420b345388b3914162b541028c6d14e237845fc8c0f0ce219e414385250505008600a8011040e008450f8037138e205a01bc6790ce2296a010c011002a008401b811b052219e201bc011002a3b8a010c13d1391005601a801190f6085c237858a801f404484c85b7210d003680985b32111000e0018f54800f0d4c5d24003800e39cc028800d0372000c7fa803f01e2156c6fa801108724b7c0c481db0e6a1c5400a8ff1001e012a00ac00d00063fd42ad80f1007e37d4028801108724b7c0c4804f014e020c00a8ff3000e39cc1de803707c212fc29e80f300423b5c71c803915e900860c38117061a1efc3fc82b88023000c01f8df50022016457a4011801a000c7fa855b01e200547f9846d0372020436d80211dae00f40078a311ffa0adc0218fe2801f000c7fa8ff1002222ac204800e802300547f983b9230245c40018ff501e2001c73988b500222c9469b403d800600347fa855b01e200547f987b321b100861578003001a3fd42ad80f10372014401e8fe300863ff401087150e6a3d9a010c0071ce60414010800c80870abc001803f1bea013c0288c7905860af47f78fe126e20a2422e845b07460bda01ec0071ce6041400680031fea156c07880151fe611b40dc8081012a3ff424c87b30e2a008620f8a311fe10046022800c801f054c7fb4003801a06e40038e73001e000c76b801110361c5487587350dd200f415780af03b20e5c8638d3700421f1a01ec00d00063b5c00880071ce6041400a8ff308da06e404081450a2203a47f192c11a6d0046271844c8007004400780151fe6003423681b9010231e48638d3700b203a401e8f21010a071c0218ffb009a3fdc1ff80031fe20ee4668818700a610fc3f685530a8645c41fd85ad0bfe19fc1fe84a080a7021402882af01ba11f47fe82c3057a03047f7404d81d2016400a8ff3001a11b40dc808100a21564056812d087d000e1ff8ff1218e00f47908003002a3fcc8638d3701d20164007800d08da06e4040843f0dfa154c3d2863908721282001c117038e02140038051055e)) (q (ReplayFast.packedGroup 6 0x20497881d70e4e1cb488e878d15561462012c07d010201ec44e8891159e226c0eb84b30049041e6ef8924820b001c42d40a98d8a245a003c9251bbe001c0f180a9000e01f403f810506723ca2082c6bf043d02a635f8007043e02a40848ac50d7e19a40cf81a10d5a114421940a98d7e001c33480a9020a041c0cf81a103921ab43ef8a99184e37ea083c0070d7e01f4040807f020d041600386bf00fa020403f8105020f087c795410599ca001c05486bf0cd2067c0d0820f0d5a1f7c6fd8a9881531afc040807b00fe087c7024007810201ec03f8105000e041c0548e050b9633946f3900d179502a65628107020a19a408585cf0c82339405484308217041c00391e91bc9041e003810500fa01ec03f8107039607442e58dcb23d22152083c007020a331433485cb22460474107802d0cba154403d808100fe381406d8489090a0b4c083891e800f1824082807b0102376c03f8e0504be172c003817b1c45042603d807f0672380a083ce21046a37e2082c9170142238c426807d010201fc490890d0c2a166a081c103071e2492081c917124a1a1c19d85090206227447b88c711d612bc69288af10761de43de870282071a1c284810706761a1c28481030faa1dfc41d8d250209041e08187cf0f7a226c44a889909661c0a082c1030f9e1ef44568d731151040e03e808125d22c5c47441018b8a2a3207fd1b9055900ce019830d1db903d6353821b1685037e06f8ace81e72ef468287191c5103c68d783b48147031c8de4065840a082c538404b87ba0f8c02786d8807f11542504015807e240401f801505d6221c3608b370a6a154c2768675106215340328611034e24444628439079e28bc0518b2b24ee0c1c40180dd07aa0e4c05f822d0bee1adc19589f300960c5c165814d159617344918a6116ae331a032c0650029028e24f8ea4807f13e40d34015a13e0054091803f006a1e1450e82290c2603cc31981ff062a1dcc41086790ce22d842808bf2802b00fc01a80ff014603fc567801509b200fc01a863301ea07fc078806f14d235d410881610765005600a80ff8a0213dc5b04015802a136401f8035159e2c2c07880b903fe01bc8c68773104219e4338891081e300fc01a83d501471e143cc81fa802b136401f803501ea03fc00a8785075e1e640784015806a00540c780a3157227ec1028a5681ff03d426c803f006a198499c836b119a022c07f8811002a063c3d58bf717ce2cbc5c840ff807e00d407f84f7173503fe07f8bf70c322e5207fc7991b1103d62768e4b0a7a136401f80350c660f540ff8a1d00de2cf41b581ad097612e43fc863281e7069c078c50103f5028e037862f050d02461b18df7071a37c467981cb0a961ada032c091007f019401f851f166e03c42ca80f31656129c09a830b014503ce0788b3709da019401f851f0b2a0a8459583c7026a2c3422b81a90da6083c2be40f1966e03c41ea81a709f22fe2078cb37007e019428f8b2b094e04d418580a30c6616a446240eb8aaa237a01fc0eb01e219c427c80f3007e25c2079c4f90a4e2da4338803e81e303c42938bea81e303ac4aa8a07126103ae07580f101e6263c4c8852507aa257a079c0f10a66149c5c683d517cd03c65c789ee81d713cc0758527179a149c3a280ed87aa303a075c98b0e8a0f544d4406582e62a64076866d09da00d43c28e4b095a195c32d84b909762b3c07588dd16b600fc0fd86330ff2169c03281e31c162c2c532879c81d72a6409a80ed159e00d41ea80eb000a3b8c27c933914a903b6290893c81d70f540fd40e785961d1a071d19d002503867288d6481bf4634585402fa14600bc0c040d789163a62069c12704160c5406984c90ee10356105802081971fa41058998818328a401040bf87262d4a022c5390379008604780a7155e273c0228123139200845048881017d029e05389bb139201c449d8021141214b40228123142613a44fb803504523b8c06089f0814f3c24047c07113b2023c49d80450246008450480cb189605ac05385910bc9032e053808f0bca0d8c5088e831596184403889c913b20084504893b03ae0114091872b0e5a44543c68315073e0e740ff82d906de0f5415693f5022237ca053c071139227640108a091276075c0228123139e34ac502408f804228244e48071127614b40228123011e18ec4e7408f93b2008450480711276011409189c90a5a3714625816b03ae06643338a110d16340413c836f27ea26ea038c071014e273c010808f13d2011409189c9071a05e442a8e85049a189c2208a1080e301c450940a78042023c4f480450246272434782ff1d0a3962047c021141227240228123011e04d44fb80a7139d02fe4fb80a79ca627fa047c02100e218245094071939201140918021141213a409a89f6808b21fc03880d5014e035c06f804500aa086c0f68178808b032c06a8045017e023a022c0cb10fe01c406a80a701ae037c4c48a0b13fe00844f48a09008a284434587990fa2176c5548a12808b0c141b2866d109e0114005804f07861efa022c25f008a0be42f140df86ca14f40de83d307b61efc12f8211008a178c99d884f05f1035e4ff80211412035405380cb13e227a41b280711392199c502853d0d1a11d2065c0d5014e0d94038853d1392199c0108a09140a1a344ff8843267213f4060c3d51415) (q (ReplayFast.packedGroup 6 0x4ebc01a8eb9000a00a400c80830112087405c90db272a12342b6842120aa3c4c010406b81a207cc1c283670706221c03580dd0052006407a93c505324eb2068c3830e7e046c0688eeb18c503463618eb902922e7c002811b0152207c3f193af0a820e0c01a85d518920cd4831802501a235ac5858961081a10442b0411ba75e27743c0411583e60e1424f87590a9e292203cc07912c6185c49f407985fe01e470b8617127101e600a8079128a250c407894a822719cc469400d801a16c42d7900482230f4c3df410d806a01ba085c68d253101ee321830f036101e64a6803d149900e60868039021609b43358589060a19741c6807900f60b84132410d87aa00e431981ff021609b401b8035021e04343a2806e821b09b453b410b807219ac2c483050cba042c0868d7502130424357410d821618cc0ff8037006a0444086858d14ee2504037410d822200e401b810b0c6607fc01a810d03c62012088c3d50215043e2c681e28217042c0878537007219ac2c483050cba04441b290a50329044601b805d002a00d4088805d149d044601e894e821f017401c866b0b120c1432e83030081043653b806e821700e402e8015060a02a440b866b0b1219742568a990f76130c527405d8b12017401c4109842207f202ec3630cd60c1432e8df7023e21a201cc015006e02a440b876b0cea00e48c6810d00ba042c084810f0e3204442918a4e82230174085871914c5043e08580370152205c3b58039231a017438c81090f76043c5b38a4e808f011c4d940398216017438c8a25007200dc087c675021900e601b805d021604240878afb0152205c3b58a9900720da43c4410f82122bec05488170ed600dc3dd830f0c9e130a085c0370152205c3b5810b008207fc8c68af2821700dc05488170ed601040ff918d02121eec57d8b031a92069a02ec109006e02a440b876b00ba01040ff810a80bb042459b80370212043c08888f3022a27dc1028a4f03e61474443805d0226200a08ac10902222bec088810917a6045401b80a9102e1dac40f87e30f9a463c5e280d71799045608481111315044e3ac8796822300d401b803d0152205c3dd84271345043e08480370152205c3b5810ba31a0852084c1090c66084401b80a9102e1dac0ff918d11720582084c3d5002a00dc05488170ed618cc0ff918d17a20bbc2a4410784260f640204039a31a0c54091852f00724ce45cc4039a31a273c187864300724634570918d05062892037c06f0c7a19248be41058cd6060a003c00722a5040e003870481f71bdc34d8e9e81b707240e58ce481a7004c51b40b181a602c46078ac70d7e069c2008ddf06722aa45e68c0917d61bdc2ed8c11152e0fcc1c080db00b62c24729812713461c640b8841c81b72cd417988132061034e35f80db097e377c54c40b18d7e19a411d8ac701621a5417d875b153219041a68a631612083411185db0d0502c60588ddf181102c60d380b10bd60082058cac704762f340d384fb0b2a03ec243864b14c602c432089a301a6008207dc6450d220fe206dc401179902ce01a8081958e298c7718c0e80ff0ccc0a681ae80fb1b04443838d060a164435b8051214612d4323407597c207941398fb2804b4afc064925f20c64afc07e906f004a0e848394025a57e01d47bd80fb10ba38640a981591df23a2c96a90391c3209b413a93d323663f1a004ce4d0629001e0048007006a248498f87fd10320092004c07d00fe040c40b877700120dbc1c68345116d002648d8009123e040c40b87fb0eee1ca4088808100fe02cc082858501b6183431386170c2a1adc44688e30d82041a059c91b0012247c08188170ff61f343ab87290222020403f8921114a043c0598585111a18342aa83630c2a231447181078e322b3206dc08100fe042a05ac25f0d5d01ee1828df102f20d7c34f88590d7101e62c4866b01b618d411981e08013040c40b87770eae001c03c8009071a042408280b516a2041c31984bb09721fe403d4107871a041a05ac103102e00241c68113020d002608188170012044c05a40098206205c00480b58f9a02ce03e808111e24ba44864009800e040c40b875700f200240a3891b16a218cc25c87f9124201ee452810f1119002619982330cda00241e58cb521c21af2004c111072e020403f800910ee40a49138f650732407a004c009016602d4040807b18920a3c19e8363022a386c6de837b22a2457a08ac00700fa0a4c8da88c50c66244c4858bd511f5044e00380150206205c3bb803500fa01fc17e8305021218cc0ff8cc9068e223a088c1130222001c211803882272434003807d122e2f5447f4111822222f2084c8a3107622c2083c7cd0eee01f40408107022620ec08441138f9a1ddc456883b020d044640b8757114a24840878f091119043e003867500f601fc30b8281021b0814053410b8b0a183a084d2e9115d041e03e808111324ba444e410595b620ec4594103800e02a601a8025802a19f2003c103117a0094003888c804b00944528091840a0082012c8a5004a0b7c0104025820a249403e807b00fe09f43ae872d25e2065c054840111e1001e492800701021afc083802510a6215c4238851162e1f543bf883b01222122012c925020e1afc08180250212241c45d92f10e4e1dd441d8091115d042608188bd020e249448b852700fa) (ReplayFast.packedGroup 6 0x279a02ec08f00ce171c620802104860174639408f80ce16b402a8051191a322c61d85c70b8a321c6478095189a320c18e8321190a317c16181c10dbe023a04ac05100ba19ac35286990cd21a8404582ad01e20042033c05d00a2019c61d866918d6091c053408f98363222033c0670042091402e8c3680cf09240334055811e01543358669012a18046398051191a090c335866d07ba115c21c812f18a50256335866900ff1804620407984860082034c051048208fc61d40618552085a02ac05500a219ac352866d0d42085c1aa92cd07ca115c07f4051811e19ac334860100c201a403c8c4121a2217402880e300fd0186034866b0cd201842fe85dd25823102030cefd00d219ac3348d3b00c211a4620406980d21a8c350822b1a42120a034c1a70cd619a40348095192610643008c96812b01a40d3866b0cd210342098601193101a603481a70d4619ac35286990cd219b43508efd07ba115c21c8095011e325c6488411193614342b6855302b6327c6348c610fe102566298c51082630c2047c66b0cd211a203fc6a30cd619b43508c4107ba006c0ee80490b2d01e600c80870052020c494939480cf19a4053405d80aa3bb2028c335192100f60ac885d0bc100962fa9118800f041c33580050c66084405d85c0800b02a440b876b0f76001c01e800510722b6a002c025000a02a440b8a9906b900f6012803d000a2a64028868b00fe096c56d4051804a00f400285950152019c40b4007804a00f400285950152205c54c80670d1601fc4fa8ada800b00d405f805d000a03bc01b40058cea02b405488210f1e0094035803d164e01745e981d7073a0e7c15a836f103a1fcc40b876b102a00d4002812517be023c5ee88ed0b0a0b8c268866f00a22bec8c6820906e61b7410082370b7216ec31483bb000d017601e80371316009401e80a9102e1dac01a80051532198404a80bd00ba01e440040bd804a00141c680bd146633cc068c0d10aa102f65fa8305071a19ac34f8df71be20a3c4f98b590666045c05e81ed14f102f603582f3002a197c0104095807a02a440a8817000a0ecc05e405186c6159404a8050817b1dac05e81ff022a16044b289ab0226265a05ed18d12c9001601c800480ff1a44345810d15b5019e54c86750cc2200430982670159017634786490d1625243a18310807b001401e8719008207fc05488170ed600d40128a9900ce0e34002803d0e320104108836b004a05e4182839100ba1594740828d017a08d434e807e800b009405488170f762a643308005017e355c07480f519da2f7a07ac7bb0fd235cc53e8c1281d32f4c5f68c08817f00940548817153219d43308d3f16de02fc4008b2906ea303a05fcbd706ea3032044c8d9100100f60128a9903c600f2037cad30041019e02c8066804b00940378015006a14e436081bd0cea022430080bf0a721b040de8c9b054e0f72044c5390d8206f40448c91017f3c0c1ee40898a721b040de860080df009436080a9102e1f340378cf306ca37dc2a0816b011202fc28b8ed909622f1205fc06f004a1b0405488170f7600d40d38081179a2fac6a48dfd1745022601b802500de0d9401a86c105f6022426080b31dc6148c5ec406f815201ac01e803700de10e404480e9017e2cd2074c0a90a462c9c05fc28300410226527852314c501be17d803d960e02a440b8661166e200440b87bb01e9009605488170cc203a4012898b01122f32012c0e9017e1b04035802500de1d4c1b68cf30a8200e405488150f8a205c01a866119ae00dc01e81030d1a338a081c1a7131e219c4cf40e98d8201ac012806f017e1d4c1b68cf30a8200e405488150f8a00dc074861702062f345ee8bc50966069c59b912a820726b401b803501df005401e40e9949e296c4ba894e817f02a440b8025017e1a5401b8231170e186c41f8a4e817f009405488170cc21d6c400868d016501be01b8025017207fc50d8a770219019e330880100de2522012c01500490166033918d0ec5009608e86c1173e2c1c0548819102e221c01a826d0cea1984012805d01de17fc60a805902621b0416786750bfe1c9421c849d218e472405f8f4f1f3642347a0902f1b22425402f81b301d2180c1dc846b03d210a480a87a9046a0abc08140bf8d6a35e431b40598a6e188444386c10f5a01641848147017e04a2077c6750cc21a4c135880c804b047458380a9102e19d433080250d9e1a4c400402581de0eb408f8537110e1b040128129825215342bd41298c461b0431b80dd06361ad2012c623075a047c33a85f70d821c94077853700d6047458380a9102e00d43308d79063e0e4c216862705aa15fc5ac865524c604a401285ec825305740a88acb125e2002077c3ad023e14dc08e86c1173e221c01a826d0cea0fc424e849f0eb220c42fb831f0726218454190811ea63e6c0db905501de27e41bb411f83e61b043cd8623110e200c04c91c9177d0476443807d0b2219ac00d81808237169c06040758d1a164a007cbe100ea092c703400d985a131c25085ff001a003a08ac6750bfe3b5207ace2b084e235a044c68d1d2101ae03589dd07061cfc01c808881a31ae424486b680d7270403540899ea63a4a025cd59009501ae61180d100d60e0c9d789270d5202244018323022a10b407b8e928113249c35480a9103a1e84068801500d6)))) (q (q (ReplayFast.packedGroup 6 0x2c5c0664119822a41ba04cc5210a4a026208bc40b034d045620681a68227104c0d34111882e069a087c3f3034d007600e87b8821b377c304410b8d1a210a03bc30900ed02de2928ba6813b02dc04c8089013a1642084c0070a4e01ea083c6ab08b6167c15541039eea1a047c54057959e2c2c2228a2c80ab01541288056800b001461440ff800a36fa07ec00510bd03d60028a8081e7001439e40f1800a328a077c005173903b6002887a81d3001439d40df800a38a206ec00521bd03360028c028197001459f40c3800a2e2a05bc005164502a60028bba813300145d74089800a261203dc005135d01ae0028c2e80c700146104059800a2c4a02bc00513a1015600289bc808300146824039800a1b4c6fe8c28806f00140794035800a29ea00aca7505be2cea006c6c7131500160028015006e0034035867500222c340658c18802b00dc00680cb1832001401b867500d6004400a80cd0152205c01a80210d82000401c86230fba180402080570a9a1ad2020c041023e221c36080dd063e0b2c16a862705a2015415180c322ce0fc445f4055853e21740a840418192026424f80c28073032c33086cf0ba6022201bc0050082018c0ff80ed007200dc00280550082018c0ff800d0152205c3b580b701bd00de003868d0152205c3b586610c8e016401b918d12ba200202ac0ed000a010403181ff0cea005405680390152205c3b5807b0e8a001c3468a7719e10106006800500aa01043194055860a0e345fa835902fa2b4402a810e808307fc00280a9102e1dac3ec80de801b0014077800d07aa01040ff80b70152205c3b5805910321984074400d81de03c407a8005002a02a440b84bf006a032c3308ad5001a2c3c04485290d9d03d6290800681e3032c4d480cb002a02a440f87e301e2158c5fc8543000d03c603580cb167103be0358675002202a440c866101da29dc07440ed87aa0012012c51504be009204fc623013e117a00fc133003d03ae0b280028197032c01b40cda7420332074c10b000d035e2918006805f28b40ff802e817f189405d40bd82d609342cd40b59aea0096182806707ae1efa006c0bd001a2f641b180b50c461f7401286bf18322fe4614800717aa05ac2c840b597f2069c0128ad50d9e2ecc60c84910cce0864003405b86c6016a012c363004a016e31180b4804b001c5d98305084a02fc6ef8507185200d400a86012129003600680d5004a016a06ac00517c5003600680b79aea168c02a400d801a035431080b705d900363108d7501aa035c3578363060a00841ab800d055a03a442e85ff13ad03a66c3885d0b42275a006c0d500b60f4c06a8767080e3d4c18280d706c60d5c1ea86210082231400640e386c60e2455a40d78c420d8c18280d6817b0d8c1828c2517be188406a80bd01af084412f850f267610ea05ec3d501aa18841b180d7052a30ac5ff81a707e60c1405e8bb7094228fc19c905c81af2ffc6ba8c2f015a0104054801503fe084c40b881f0f9a1f8c0718111135a18fc60e80d7000d038e20a80a881ab35d4182810916a101ce0ff8072819702a440b80350196008203ec6a7142d0006000807c80ef000403b40bf800210d205ec00102e902ee00088de817300045a240b580020f12059c001123902c60008a78814f000476f409580023c0a047c00125090206000859880ff00044dc4071800233ba036c001261101a600081f480cf00041e1406180021ab2026c0010cb900ce83182411ac1001e05880068053081416f866710524302003c04d182e00a401987190082019c1b586211692168c003404d982e02a440b87e9006a304c47e8c0e80672b1c6ab8c170cc238ac054881710021dac01a8029010200cc0f18a9900da2c22019ca63005200cc10280708067000460b8c130152205c3fd876b00520c3c8c6864d16120d94075402f86e20eaa014c029182e377c0304029958e02a401489a300d2205a014c033015200d440b8029017207fc4e38947153a186408c402980c200a4283890f145d00a60268033060e00a42ca80610a0e00bc059404d961200cc0548817158e1dac06a918c80672b1c4d18c0f07aa00cc03080b904260844487863e80670f5405c81ff0152205c40c876b061e19243308a63009a2e8a017ca2f005a00741e7813704be00cc655802e80d320fc5e6406180c202c460b40618cc202a440b881f0fc600140d3801500c22cd460481731346355c6098a6f1002184c0768ba280c30184033c06b182d018e1ea80b880c32b1c5578ddf181201845f58b091ca6049c4d1406191022f3202ac00106c60c146f880b50cb9014607e80628003015402886a50d4201845a3800080c33bec02a400180aa217402a806102ae05740d380670d461a94334866d035e01a4000807f18ca311c6388191131a0f3203fc0670cd619a4237400180a2315462b8275000101a60d386690cda29442958c5b09e22972033c66d0009019607e82e880c319ac334824e80ab19a405380550cd619a40308065187201a403f40658cd619a4124823d0c0231fa030c0510cd601543348c7500d21804646405580a219ac35286690d4201542fc85dd27223104646806500c231cc152824313750186028866b0d4a1a840f5806080cb19ac136821700a23234639826f19010176056806500410156033805d034e015433586690c02) (ReplayFast.packedGroup 6 0xdac38c905d0b6e301c0754037804200bc7e280370082359412187b48083000401780350a1614240ac885d1eee010c1ee82630092006c78686a913b64f2201bcfc5006a09b402290350096385402080371ac9010612180408097217403c8d64808b00bc0228e1510ba03dc01080e12332000a022c00104da3f1401a850900723594020824701c241bc001867f0bf617141ee804b0c4601b40064041800200d428483dd0872202201cc035006f054c0ac8ef31d124b547bb4035a38e0002019c509000100be1c080008053003c4a740258b42041200fc85d14a5007666581151d0d00460728a6a801718c40004009800600cc4db87a3011900166ef80018002002c066801d002201ac00080950d820dac00f80090a7600143318613000e018c290810b0246047a00fc025003b0424002806b08d21e62008c0110012000429d80b300d6037c34583d5000a0074369810901e500763618001001214ec059821f00d6085c02e84690c023ec402a806b0002002429d80b300ba001423486c3043e085c3008fb101ea15cc02c4017821e4172005c3d5001302b400580f101aa042400485468017002406a800101ae02b40128059005e02b406a80d7001228b4056809100690026020801700d6185c34a861101aa033401a803700c601ec005805901ba007406580ad01fa21cc0398008803b01ac30b808b0069002e01b801700c6033406a800b0159005e0358617006a00dc03d805b00b2001c06a86c100a602b2005c0f11ca50006003800b0aa602b400080ff00821a3c3338827223a02a408e842500d5002e06680a9000e1494056866700021a3c020876d001600d4056806f0001002e03180070d82000405680a9001601140358005084a005c8c7876f0ed21ffc88e86070fd61bea00bc063001600e4054400b80c6001c25980a90a4a00040568667008201ec0b7863b01fa141c29a88310a8201d2000c00100b202a40a4800b0082005c00f836500d6001c01080ad0a4a1a2c333884b040a20b488a830f04fe1f4c32782fd1aa9005e00582f3006a02b4010807b0cce08141738029015631b2005c14901d9000602c808b001604240568041002e00042c8816b1b8a01ec0748192802f005c035800b015a0424333868b008220b43e980a9003a001c212811c803b048c005810906c6001c46284250c42001462c824d0a6a141c2bb82850cb6242200bc007015a199c005806b0d16010400b801d084a022404e401d8016010408483630b2202f46f8401780160002009ca231a260e84687400d80ae0f7431183ad1e1a006c038807d21aa13b400e836b06ce167c69a8013009e377c54c80610bb2196471f801707924b0c1b782a30bc20b644b3839b0f161eec006401d87ba188c00e407d80360f7431180710d3e007600e801280e31a142e8869f003a0ea2030c01b18920f742cf85151a6a2ccc0af832910a9015e1ee90fd07fe0ef404f401387c60f041ee86231e1a163c0388a5f020e006c2cf85151a6a2ccc02b85c50672471c33f806100260a6c06040578782029c42a404b87ba188c19c8ddf0b3e006c355853f08b601f44ab8d35009646743b3855102be33946798325003a023a025c3dd0c462abc2ba801d1e15011e09287a7022a4184799851320b500fe6ef803f07ba114c449845701b212342d58a990672471c0699109218e024c6f084ed00ae28a41d28833009620b400787c1008d015e8e384ed221216ac54c85c5051e3794007882300ae150415d916c8027377c1df845f01b2019c1de858f00560ce40af83270bb2004c060408d811a044c08b8d64811b04646b5408b86fa2ec41368aaf003e0c1419a8121199e0cb2044c0c3024e0222025c80703f209a201cc0070872048c29c852500d600dc01c842516560a841e381a9011612b40b5844325f6146a01cc0a900d600dc06a81230a5e19946ab88270152109429c911d015e34242a0816b10c606940d4869f156e4f82014c08d05e603b462782e6804b002c26280cb004a035400f80290159009605680250122007a012c01f007200940774039800e009401c8525015100961ea8024807300e433380ac8073001c346803902461df40564039800e14f41b281a902d601ac054812d0b390096012800b03c500960058365004a00e405f40258172009201cc69b001600e2014c30506ca001c291868d006e00a401040258016004200fc03500170d94094800500d637dc0bc816b000e093400f800b0d3a14f467985410049002e1b2830502f2097c6e0838d0016026c033822680170c1402580670015012e00f83651bee001c0b5838d0252001403585830d3604ac679400b86ca37041c6817904be089c1b28df7003e05e412680610132189c633800702520014035816b0a82009409c800a804b184c012401f82f2097c12e824d06ca37dc0be83051b820e340948623014202d403380b1003e012a013c08312f5009601380b70185007e1b280bb06b604a4002806b004a2a6400f81550d79007e04a87d7001605f4129801e81331b04094800500d6184c2c18663000e0264536412b8d6e1504313812a825b12cc066412b8c1602a2092c12520cd04a6003806b02561c641b2862101760264056803706ca02ec094412b8e3202a2094c4250d160f9c08e40f38b0603cc5d44125a0da144c79a411f80b218ec056411d80c6)) (q (ReplayFast.packedGroup 5 0x7e0128f0d0002006c00b80070181006e02181010652010200bc03b00020734012801b1e1a006400280b1064a0344022400780ca00060128f0d00860004020810106610006017801914020e3401d80750f3600942cf802b00363c34021803524be00cc0248e57020201c40008b332582007c01e8028800301d4012804b077e167c0158019000a001c000800b002d012e012803505820e1c0af4033805e00141ca8550805f009400d804b005e49e424480750066015c03780a68067009406492bf00be167c02e804a805f010c70f8048805700941ee801b00da448c0318180803300d400c802b005e00cc1f1402f80a6020c0438085008600146ec83d50b4e01ac29f8ecf005e003c2f0884480a7033c0158019007600d43c183df00aa014c02d4071806a00cc002885d01f20184514801502be0ec404b8df280bb0ca406040178086134c00284a1006a00cc02e804702be005c15140578086134c052402d805a02045a78076800700d40198003047201e402b8015022a497c01a80330b3e3f0a02bc05700e101e602f80718b3e28a2023cc49065e0d3c198403f87a217a401f401380e200540098047022a35a447a8c611961011e8308e130ab63182003c047000d01960a9803480a301440328048804b00cc01a4009a1ae100c012800880eb17ec021406f878212f2008c011148d00e6037803880e7269c07289828027176c0098111022a01ca013c0c9018a031c01392aa809b28a41d8403f897a0132017d0d7004a2212004c02f0011000601f800080e7040c000401380260002038d11900010036006800080df039c000406d81b60002035c02f2745018e086800080c300bc913405f805e1d9a02ec6410001016e370800080b31aec0004057805e1e8a02ac6f70001014e77f8000809f00bc73f404b9a1a0002024cde500010116672800080874424000404190aa000201dc6bf000100e601782f8806f00bc17940238672000200bc07f1be500560008015006a142400b8001223217d42cf40178002008c88c40158042005481a803701c2005c0014037805e0bcc136885d0072385200bc001005e00d401b80fb002a40d43b3840520ba017c7a9907108e60bcc310919d1f8a142474e82c7272217cc6b28ab5046a408c0718e1500763ddc1b5802d180e0af40bf84390fc23cd200ac001005e0104010803701f63f1412282370486010c83780031aca00542248016808300847e28abf040a296c02080438002008401b80fb1f8a0b6411b8243000635949c88d5e808300bc0008037006a3f140108abf040a296c310850b17e603ec5fe8b2d0a1213b481a842f0ece3d4c4cb840520e2) (q (ReplayFast.packedGroup 3 0x301c1d882cf004e01cc0bf800916d9001e1d280430002169c00c8005006a001c028815310ba00541978047001e17a45998010800f010c08d80008007010c00085a700760154001800701924afc06040078076000402a80430006169c00c800500b618dc35980c701460cac95f80150bd20132001c05f1ea5000600c8005007600d40128f0d005600040a78007002e01d43cd801b074a007c00580610bc20054006804524f20074167802100062f9467d84f51a95003600c8005003e002c00a802507ba013c01d80750f36018401b802f1e1a000400d83a5000e00d40a78439064a019c877801d059e041c00686b30025) (ReplayFast.packedGroup 2 0x46010c000803b006a00642ef80550006016403480310b4200b425e40038076000402a80430b4200b401a80190bbe00fc00c8005000e002c00a8043000200ec001831f00c200dc960803900aa28cc1d285a1005a00d42ef85a50b4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33223 : (runProg 6 (evenMask 217) (s33223,get4 s33223 0) p33223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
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
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h76 h80 h84 h90 h91 h98 h100 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33223 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3818,Z7601,(R u1 Z4 1)⟩,⟨Z866,(R (R Z5165 u84 84) u109 109),Z866,Z866⟩,⟨(R Z1814 u100 100),(R (R Z5812 u107 107) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6969,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4182 u84 84),Z7792,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5338 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2018 71),Z6486,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3117,Z7122,Z3117,Z3117⟩⟩,⟨⟨(R Z386 u80 80),(R (R (R Z4612 u56 56) u107 107) u120 120),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u57 Z1244 57),(R (R Z5555 u107 107) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2259,Z6775,Z2259,Z2259⟩,⟨Z3386,Z7274,Z3386,Z3386⟩⟩,⟨⟨(R Z647 u109 109),(R Z5008 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u91 Z1585 91),(R (R (R Z5705 u56 56) u100 100) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2507,Z6868,Z2507,Z2507⟩,⟨Z3606,(R Z7456 u80 80),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3864,Z7639,(R u65 Z25 65)⟩,⟨Z917,(R Z5206 u90 90),Z917,Z917⟩,⟨(R Z1844 u34 34),(R (R Z5850 u56 56) u120 120),(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u126 Z2816 126),Z7016,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z293,(R Z4288 u90 90),Z293,Z293⟩,⟨Z1121,(R (R Z5369 u90 90) u117 117),Z1121,Z1121⟩,⟨(R (R Z2077 u100 100) u120 120),Z6713,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3204 126),Z7161,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R (R (R Z4711 u56 56) u117 117) u120 120),Z436,Z436⟩,⟨(R u91 Z1375 91),(R (R Z5605 u56 56) u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2351 62),Z6795,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3445,(R Z7322 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z687,(R (R Z5032 u109 109) u117 117),Z687,Z687⟩,⟨Z1633,(R (R Z5728 u109 109) u117 117),Z1633,Z1633⟩,⟨(R u98 Z2589 98),Z6889,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3656,Z7492,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3963 u56 56) u120 120),Z7713,(R u1 Z43 1)⟩,⟨Z980,Z5261,Z980,Z980⟩,⟨Z1934,Z6022,Z1934,Z1934⟩,⟨(R u57 Z2940 57),Z7051,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4474 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2149,Z6732,Z2149,Z2149⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7193 u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4926,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1469 u30 30),(R Z5653 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2401,Z6814,Z2401,Z2401⟩,⟨Z3498,Z7393,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5756 u107 107),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2643,Z6913,Z2643,Z2643⟩,⟨Z3713,(R Z7522 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4136 u84 84),(R Z7751 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1060,(R (R Z5288 u109 109) u117 117),Z1060,Z1060⟩,⟨Z1977,Z6206,Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7078 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4542 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,(R (R Z5518 u56 56) u120 120),Z1196,Z1196⟩,⟨Z2204,Z6751,Z2204,Z2204⟩,⟨Z3337,(R Z7228 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4972,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2475 u64 64),(R Z6841 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3545,(R Z7421 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u98 Z1761 98) u100 100),(R Z5784 u117 117),(R (R u98 Z1761 98) u100 100),(R (R u98 Z1761 98) u100 100)⟩,⟨Z2670,(R Z6939 u80 80),Z2670,Z2670⟩,⟨Z3760,(R Z7568 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3825,Z7615,(R u1 Z12 1)⟩,⟨Z878,(R (R (R Z5175 u56 56) u84 84) u120 120),Z878,Z878⟩,⟨Z1823,(R (R (R Z5820 u56 56) u109 109) u120 120),Z1823,Z1823⟩,⟨Z2741,Z6985,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4226,Z7826,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6510,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3121 u123 123),(R Z7132 u28 28),(R Z3121 u123 123),(R Z3121 u123 123)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4624 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5563 u56 56) u109 109) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u76 Z2284 76),(R Z6782 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3413,Z7283,Z3413,Z3413⟩⟩,⟨⟨Z652,(R Z5013 u109 109),Z652,Z652⟩,⟨(R u91 Z1590 91),(R (R Z5714 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2535 121),Z6874,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z7469 u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3874,Z7654,(R u65 Z29 65)⟩,⟨(R Z942 u27 27),(R Z5243 u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1894,(R (R Z5860 u56 56) u120 120),Z1894,Z1894⟩,⟨Z2837,Z7028,Z2837,Z2837⟩⟩,⟨⟨Z297,(R Z4375 u100 100),Z297,Z297⟩,⟨Z1126,(R (R Z5374 u90 90) u109 109),Z1126,Z1126⟩,⟨(R (R Z2081 u100 100) u120 120),Z6717,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u126 Z3208 126),Z7167,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4904 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u91 Z1384 91),Z5615,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2360 62),Z6800,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3452,(R Z7333 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5044 u56 56) u120 120),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1643,Z5733,Z1643,Z1643⟩,⟨(R u98 Z2605 98),Z6894,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3670,Z7499,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4067,Z7718,(R u98 (R u65 Z65 65) 98)⟩,⟨Z989,Z5266,Z989,Z989⟩,⟨Z1952,Z6049,Z1952,Z1952⟩,⟨(R u57 Z2944 57),Z7059,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4484 u100 100) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1163 71),(R (R Z5395 u90 90) u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2161 u34 34),Z6737,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨(R u126 Z3306 126),(R Z7199 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4931,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1475,(R Z5657 u100 100),Z1475,Z1475⟩,⟨(R Z2425 u63 63),Z6818,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3505,(R Z7402 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1701 65),(R Z5761 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z6919,Z2651,Z2651⟩,⟨Z3729,Z7532,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z141,(R Z4146 u84 84),(R Z7755 u28 28),Z141⟩,⟨(R Z1074 u117 117),(R Z5294 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1987 7),(R Z6342 u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7084,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4555 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5529 u56 56) u100 100) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2212,Z6757,Z2212,Z2212⟩,⟨Z3355,Z7243,Z3355,Z3355⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4991 u100 100),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u126 Z1542 126),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2481,(R Z6845 u28 28),Z2481,Z2481⟩,⟨Z3563,(R Z7435 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5140 u84 84) u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1765,Z1765⟩,⟨Z2681,Z6946,Z2681,Z2681⟩,⟨Z3776,Z7584,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,Z7625,(R u1 Z16 1)⟩,⟨Z897,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z897,Z897⟩,⟨Z1827,(R (R (R Z5829 u56 56) u109 109) u120 120),Z1827,Z1827⟩,⟨Z2772,Z6990,Z2772,Z2772⟩⟩,⟨⟨Z269,(R Z4263 u90 90),Z7834,Z269⟩,⟨Z1110,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1110,Z1110⟩,⟨Z2041,(R Z6562 u28 28),Z2041,Z2041⟩,⟨(R u62 Z3181 62),Z7142,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4650,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5581 u56 56) u117 117) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2306,(R Z6787 u80 80),Z2306,Z2306⟩,⟨Z3422,Z7290,Z3422,Z3422⟩⟩,⟨⟨Z663,(R Z5023 u107 107),Z663,Z663⟩,⟨(R u127 Z1595 127),(R Z5719 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2548 121),Z6879,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3620,(R Z7474 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R Z7690 u28 28),(R u65 Z33 65)⟩,⟨(R u91 Z958 91),(R (R Z5250 u100 100) u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1920 u117 117),Z5954,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2851 u63 63),(R Z7038 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4399,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6721 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3247 127),(R Z7178 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z473,(R (R Z4912 u84 84) u107 107),Z473,Z473⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5625 u109 109),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u62 Z2367 62),Z6805,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3469,Z7349,Z3469,Z3469⟩⟩,⟨⟨Z705,(R Z5060 u84 84),Z705,Z705⟩,⟨(R Z1656 u80 80),(R Z5739 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2620,Z6898,Z2620,Z2620⟩,⟨Z3690,Z7510,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4087 u107 107),Z7725,(R u65 Z69 65)⟩,⟨Z1032,Z5275,Z1032,Z1032⟩,⟨Z1960,Z6074,Z1960,Z1960⟩,⟨(R u57 Z2948 57),Z7065,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4500 u100 100) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1171 71),(R Z5401 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2171 98),Z6742,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3321,Z7210,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z580 76),Z4935,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1485,(R Z5665 u100 100),Z1485,Z1485⟩,⟨(R (R Z2449 u107 107) u109 109),Z6830,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3519,(R Z7408 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z751 71),(R Z5113 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1744 98),Z5768,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2660 u123 123),Z6925,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3738,Z7547,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4158 u84 84) u109 109),(R Z7762 u28 28),Z164⟩,⟨Z1079,(R (R Z5300 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z6386,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),Z7096,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4579 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),Z5535,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2244,Z6761,Z2244,Z2244⟩,⟨Z3373,(R Z7251 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z615,(R (R Z4998 u100 100) u117 117),Z615,Z615⟩,⟨Z1555,(R (R Z5689 u100 100) u117 117),Z1555,Z1555⟩,⟨Z2488,Z6850,Z2488,Z2488⟩,⟨Z3569,(R Z7441 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5149 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,(R (R Z5798 u107 107) u117 117),Z1771,Z1771⟩,⟨Z2690,Z6959,Z2690,Z2690⟩,⟨Z3783,(R Z7590 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,Z7632,(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R (R Z5199 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,(R (R Z5840 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u62 Z2789 62),(R Z6999 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z289,(R Z4275 u90 90),Z7848,Z289⟩,⟨Z1115,(R Z5363 u90 90),Z1115,Z1115⟩,⟨(R Z2054 u56 56),Z6682,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 Z3200 126),Z7154,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1369 91),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2319,(R Z6791 u80 80),Z2319,Z2319⟩,⟨Z3428,(R Z7298 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z678 u30 30),(R Z5027 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1614,(R Z5723 u107 107),Z1614,Z1614⟩,⟨Z2582,Z6885,Z2582,Z2582⟩,⟨Z3647,(R Z7483 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3907,(R Z7695 u28 28),(R u1 Z37 1)⟩,⟨Z973,(R (R (R Z5255 u56 56) u100 100) u120 120),Z973,Z973⟩,⟨Z1924,Z5978,Z1924,Z1924⟩,⟨(R u57 Z2935 57),Z7046,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4412 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6727,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7184,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z484,(R (R Z4917 u84 84) u117 117),Z484,Z484⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5640 u56 56) u120 120),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R u126 Z2390 126),Z6809,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,(R Z7360 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z714 7),(R Z5066 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5748 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,Z6904,Z2635,Z2635⟩,⟨Z3707,Z7517,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4110 u56 56) u120 120),(R Z7739 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z5281 u107 107) u117 117),Z1049,Z1049⟩,⟨Z1966,Z6142,Z1966,Z1966⟩,⟨(R u121 Z2962 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4508 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1182,Z1182⟩,⟨Z2185,Z6746,Z2185,Z2185⟩,⟨Z3325,Z7220,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z587 76),(R Z4946 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1496 u125 125),(R (R (R Z5672 u100 100) u107 107) u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2461,Z6835,Z2461,Z2461⟩,⟨Z3530,(R Z7416 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 Z1757 98),(R (R Z5776 u56 56) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2665 u123 123),(R Z6933 u80 80),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3754,Z7559,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4177 u56 56) u84 84) u120 120),Z7780,Z194⟩,⟨Z1092,(R Z5308 u117 117),Z1092,Z1092⟩,⟨(R u71 Z2010 71),(R Z6410 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7105,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4594 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5547 u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2250,Z6768,Z2250,Z2250⟩,⟨Z3380,(R Z7255 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z626,(R Z5003 u107 107),Z626,Z626⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R (R Z5695 u56 56) u100 100) u120 120),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R Z2503 u80 80),Z6864,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3593,(R (R Z7450 u28 28) u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5158 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1790,Z1790⟩,⟨(R (R Z2714 u84 84) u120 120),Z6965,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3801,(R Z7594 u28 28),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,Z7602,(R u1 Z5 1)⟩,⟨Z869,(R (R (R Z5168 u84 84) u109 109) u117 117),Z869,Z869⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2729,(R Z6972 u28 28),Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4206 u100 100),Z7823,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),(R (R Z5343 u90 90) u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2019 71),(R Z6494 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3118 u123 123),Z7123,(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨Z387,(R Z4614 u107 107),Z387,Z387⟩,⟨(R u57 Z1245 57),(R (R (R Z5556 u56 56) u107 107) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2264 u12 12),Z6777,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3388,Z7275,Z3388,Z3388⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5009 u56 56) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z5709 u109 109),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u57 Z2512 57),Z6869,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,(R Z7457 u80 80),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7647 u28 28),(R u65 Z26 65)⟩,⟨(R Z938 u27 27),(R Z5231 u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1871,(R (R Z5854 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u126 Z2818 126),Z7017,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z294,(R Z4291 u90 90),Z294,Z294⟩,⟨Z1123,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1123,Z1123⟩,⟨(R Z2078 u100 100),Z6714,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3205 126),Z7163,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z440,(R (R Z4722 u56 56) u120 120),Z440,Z440⟩,⟨(R u91 Z1378 91),Z5606,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2354 62),(R Z6796 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3446,Z7325,Z3446,Z3446⟩⟩,⟨⟨Z695,(R (R (R Z5033 u56 56) u109 109) u120 120),Z695,Z695⟩,⟨Z1634,(R (R (R Z5729 u56 56) u109 109) u120 120),Z1634,Z1634⟩,⟨(R u98 Z2596 98),Z6890,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3661,Z7494,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4050 u84 84),Z7714,(R u65 Z62 65)⟩,⟨Z982,Z5262,Z982,Z982⟩,⟨(R Z1949 u34 34),Z6030,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u57 Z2941 57),Z7054,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4478 u100 100) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),(R (R Z5390 u90 90) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2157 u34 34),(R Z6733 u80 80),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7195 u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4927,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R Z1470 u30 30),(R (R Z5654 u100 100) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2402,Z6815,Z2402,Z2402⟩,⟨Z3500,(R Z7398 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5757 u107 107) u117 117),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2645,Z6914,Z2645,Z2645⟩,⟨Z3715,(R Z7524 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4138 u84 84),(R Z7752 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1070,(R (R (R Z5289 u56 56) u109 109) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z6266,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7079 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4543 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1199,(R Z5522 u100 100),Z1199,Z1199⟩,⟨Z2207,Z6752,Z2207,Z2207⟩,⟨Z3351,Z7233,Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z4975 u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u126 Z1535 126),(R (R Z5678 u100 100) u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2477 u64 64),(R Z6842 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3547,(R Z7427 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5131 u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u98 Z1762 98) u100 100),(R (R Z5786 u56 56) u120 120),(R (R u98 Z1762 98) u100 100),(R (R u98 Z1762 98) u100 100)⟩,⟨Z2674,(R Z6941 u80 80),Z2674,Z2674⟩,⟨Z3762,(R Z7578 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3830,Z7616,(R u1 Z13 1)⟩,⟨Z879,(R (R (R Z5180 u56 56) u84 84) u120 120),Z879,Z879⟩,⟨Z1824,(R Z5821 u109 109),Z1824,Z1824⟩,⟨Z2743,Z6987,Z2743,Z2743⟩⟩,⟨⟨Z247,(R (R Z4242 u56 56) u120 120),Z7827,Z247⟩,⟨Z1107,(R (R Z5352 u90 90) u100 100),Z1107,Z1107⟩,⟨Z2024,Z6514,Z2024,Z2024⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4627 u109 109),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1279 121),(R (R Z5569 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2287 76),(R (R Z6783 u28 28) u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3415,Z7284,Z3415,Z3415⟩⟩,⟨⟨Z653,(R (R Z5018 u56 56) u120 120),Z653,Z653⟩,⟨(R u91 Z1591 91),Z5715,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2541 121),Z6875,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,(R Z7470 u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7668,(R u65 Z30 65)⟩,⟨(R Z943 u27 27),(R Z5247 u100 100),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1897,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1897,Z1897⟩,⟨Z2838,Z7029,Z2838,Z2838⟩⟩,⟨⟨Z298,(R Z4376 u100 100),Z298,Z298⟩,⟨Z1127,(R Z5375 u90 90),Z1127,Z1127⟩,⟨(R (R Z2082 u100 100) u120 120),Z6718,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u126 Z3209 126),Z7168,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4905 u84 84) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z5618 u107 107),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u62 Z2362 62),Z6801,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3454,Z7337,Z3454,Z3454⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5048 u56 56) u120 120),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1650,(R Z5734 u117 117),Z1650,Z1650⟩,⟨Z2608,Z6895,Z2608,Z2608⟩,⟨Z3675,Z7500,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4076 u100 100),Z7719,(R u65 Z66 65)⟩,⟨(R Z994 u28 28),Z5270,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1954,Z6051,Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z7061,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4486 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1165 71),(R Z5397 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2162 u34 34),(R Z6738 u28 28),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3317,(R Z7200 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z574 76),Z4932,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1476,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1476,Z1476⟩,⟨(R Z2426 u63 63),(R Z6819 u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3506,(R Z7404 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5086 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),(R (R Z5764 u109 109) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,Z6920,Z2652,Z2652⟩,⟨Z3733,Z7534,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z160,(R Z4150 u84 84),(R Z7759 u28 28),Z160⟩,⟨(R Z1075 u117 117),(R (R Z5295 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1990 7),Z6358,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7088,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4559 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1207 u56 56),(R Z5530 u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2213,Z6758,Z2213,Z2213⟩,⟨Z3357,Z7244,Z3357,Z3357⟩⟩,⟨⟨Z599,(R (R Z4993 u100 100) u107 107),Z599,Z599⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2482,(R Z6846 u28 28),Z2482,Z2482⟩,⟨Z3564,(R Z7437 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),(R Z5141 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),Z1767,Z1767⟩,⟨Z2682,Z6948,Z2682,Z2682⟩,⟨Z3778,Z7585,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7626,(R u1 Z17 1)⟩,⟨Z909,(R (R (R Z5190 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨Z1828,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1828,Z1828⟩,⟨(R u62 Z2777 62),(R Z6994 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z270,(R (R Z4266 u90 90) u100 100),Z7835,Z270⟩,⟨Z1112,(R (R Z5356 u90 90) u100 100),Z1112,Z1112⟩,⟨Z2048,Z6634,Z2048,Z2048⟩,⟨(R u62 Z3182 62),Z7143,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4651,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),(R (R Z5584 u56 56) u120 120),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,(R Z6788 u80 80),Z2310,Z2310⟩,⟨Z3424,(R Z7293 u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z675 u30 30),(R Z5024 u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z5720 u107 107),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2556 u117 117),Z6881,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3642,(R Z7475 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R Z7691 u28 28),(R u65 Z34 65)⟩,⟨(R u91 Z961 91),(R Z5251 u100 100),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5958,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u127 Z2868 127),Z7039,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4407 u117 117),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),(R Z5380 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6724,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3257 127),Z7179,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4913 u84 84) u109 109),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5628 u109 109) u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u62 Z2368 62),Z6806,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3470,(R Z7355 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z707 7),(R Z5063 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u80 80),(R (R Z5740 u56 56) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2623,Z6899,Z2623,Z2623⟩,⟨Z3691,(R Z7512 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4091 u109 109),Z7727,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1044,(R (R Z5277 u107 107) u109 109),Z1044,Z1044⟩,⟨(R u98 Z1961 98),Z6094,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u121 Z2951 121),Z7066,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1172 71),(R (R Z5404 u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 Z2173 98),Z6743,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z3322,Z7211,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z581 76),(R Z4941 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1487,(R Z5666 u100 100),Z1487,Z1487⟩,⟨Z2454,Z6832,Z2454,Z2454⟩,⟨Z3521,(R Z7412 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z761,(R (R Z5115 u84 84) u100 100),Z761,Z761⟩,⟨(R u98 Z1746 98),(R (R Z5771 u56 56) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R Z2661 u123 123),Z6926,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3739,Z7548,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4162 u84 84),(R Z7764 u28 28),(R Z166 u12 12)⟩,⟨Z1082,Z5301,Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6394,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R Z7097 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4580 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5539 u56 56) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2245,Z6762,Z2245,Z2245⟩,⟨Z3375,(R Z7252 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z620,(R (R (R Z4999 u56 56) u100 100) u120 120),Z620,Z620⟩,⟨Z1556,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1556,Z1556⟩,⟨Z2491,Z6852,Z2491,Z2491⟩,⟨Z3570,(R Z7442 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),(R Z5150 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1773,Z1773⟩,⟨(R Z2691 u56 56),Z6960,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3789,(R Z7591 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R Z7633 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5201 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1838,Z5841,Z1838,Z1838⟩,⟨(R u62 Z2790 62),Z7003,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z290,(R (R Z4279 u90 90) u107 107),Z290,Z290⟩,⟨Z1116,(R (R Z5364 u90 90) u107 107),Z1116,Z1116⟩,⟨(R Z2055 u56 56),Z6694,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 Z3201 126),Z7155,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4683 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1370 91),(R Z5596 u100 100),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2320,(R Z6792 u80 80),Z2320,Z2320⟩,⟨Z3430,(R Z7300 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z683,(R Z5029 u109 109),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5725 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u34 34),(R Z6886 u80 80),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3649,(R Z7484 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3931,(R Z7696 u28 28),(R u1 Z38 1)⟩,⟨Z974,(R Z5256 u100 100),Z974,Z974⟩,⟨Z1927,Z5986,Z1927,Z1927⟩,⟨(R u57 Z2936 57),Z7048,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4439 u109 109),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6728,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7188 u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1439 76),(R (R Z5644 u56 56) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2391 126),Z6811,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,Z7377,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),(R (R Z5750 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2637,Z6906,Z2637,Z2637⟩,⟨Z3708,Z7518,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4111 u56 56) u120 120),(R Z7748 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1050,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1050,Z1050⟩,⟨(R u98 Z1968 98),Z6154,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2963 121),(R Z7073 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4523 u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1184,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1184,Z1184⟩,⟨Z2194,Z6748,Z2194,Z2194⟩,⟨Z3326,Z7222,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1497 u125 125),(R (R Z5673 u100 100) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2463,Z6836,Z2463,Z2463⟩,⟨Z3531,(R Z7418 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z780 u12 12),(R Z5125 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1758 98),Z5777,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2666,(R Z6935 u80 80),Z2666,Z2666⟩,⟨Z3756,Z7561,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4178 u56 56) u84 84) u120 120),Z7787,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1095,(R (R Z5310 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u71 Z2012 71),(R Z6411 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7111,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4599 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5548 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2253,(R Z6769 u28 28),Z2253,Z2253⟩,⟨Z3382,Z7260,Z3382,Z3382⟩⟩,⟨⟨Z628,(R Z5004 u109 109),Z628,Z628⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5696 u100 100),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2504 u80 80),Z6865,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3594,(R (R Z7451 u28 28) u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5159 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R (R Z5807 u107 107) u117 117),Z1791,Z1791⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6966,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3803,(R Z7595 u28 28),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,Z7613,(R u1 Z6 1)⟩,⟨Z875,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z875,Z875⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5818 u109 109),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2735,Z6976,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4208 u100 100),Z7824,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R Z5346 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2021 71),Z6498,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3119 u123 123),Z7126,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4622 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5559 u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2280,(R Z6779 u80 80),Z2280,Z2280⟩,⟨Z3390,Z7276,Z3390,Z3390⟩⟩,⟨⟨(R Z650 u109 109),Z5010,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u127 Z1588 127),Z5710,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2518 57),Z6870,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R Z7458 u80 80),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3868,(R Z7648 u28 28),(R u65 Z27 65)⟩,⟨Z940,(R (R Z5232 u56 56) u120 120),Z940,Z940⟩,⟨Z1879,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1879,Z1879⟩,⟨(R (R Z2821 u117 117) u120 120),Z7019,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z295,(R (R (R Z4303 u56 56) u90 90) u120 120),Z295,Z295⟩,⟨Z1124,(R Z5371 u90 90),Z1124,Z1124⟩,⟨(R (R Z2079 u100 100) u120 120),Z6715,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3206 126),Z7164,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z446,(R (R Z4723 u56 56) u120 120),Z446,Z446⟩,⟨(R u91 Z1379 91),Z5610,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 Z2356 62),Z6797,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3447,Z7327,Z3447,Z3447⟩⟩,⟨⟨(R Z699 u80 80),Z5036,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1637,(R Z5730 u109 109),Z1637,Z1637⟩,⟨(R u98 Z2598 98),(R Z6891 u28 28),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3663,Z7496,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4056,Z7715,(R u65 Z63 65)⟩,⟨Z983,(R Z5264 u117 117),Z983,Z983⟩,⟨(R Z1950 u34 34),Z6031,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u57 Z2942 57),Z7055,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4482 u100 100) u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,Z6734,Z2159,Z2159⟩,⟨(R u126 Z3302 126),(R Z7197 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4928 u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1471 u30 30),(R (R Z5655 u100 100) u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2406,Z6816,Z2406,Z2406⟩,⟨Z3501,(R Z7399 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6915,Z2646,Z2646⟩,⟨Z3716,(R Z7526 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4142 u84 84) u100 100),(R Z7753 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5290 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1984 7),(R Z6294 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7080 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4544 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R (R Z5523 u100 100) u107 107),Z1203,Z1203⟩,⟨Z2209,Z6753,Z2209,Z2209⟩,⟨Z3352,Z7234,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4976 u56 56) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1536 126),(R (R Z5680 u100 100) u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2479 u64 64),(R Z6843 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3550,(R Z7428 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u98 Z1763 98),(R (R Z5789 u107 107) u109 109),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2675,(R Z6942 u80 80),Z2675,Z2675⟩,⟨Z3763,Z7581,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,Z7623,(R u1 Z14 1)⟩,⟨Z882,(R Z5181 u84 84),Z882,Z882⟩,⟨Z1825,(R (R Z5824 u109 109) u117 117),Z1825,Z1825⟩,⟨Z2744,Z6988,Z2744,Z2744⟩⟩,⟨⟨Z267,(R (R Z4243 u56 56) u120 120),Z7828,Z267⟩,⟨Z1108,(R (R Z5353 u90 90) u100 100),Z1108,Z1108⟩,⟨Z2030,Z6526,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7138,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1280 121),(R Z5573 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6784 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3417,Z7285,Z3417,Z3417⟩⟩,⟨⟨Z654,Z5019,Z654,Z654⟩,⟨(R u127 (R u91 Z1592 91) 127),(R (R Z5717 u107 107) u109 109),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u121 Z2542 121),Z6876,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3618,(R Z7471 u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3876,Z7669,(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R Z5248 u100 100),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1898,(R (R Z5866 u56 56) u120 120),Z1898,Z1898⟩,⟨(R Z2848 u56 56),Z7030,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),Z4383,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1128,(R Z5376 u90 90),Z1128,Z1128⟩,⟨Z2083,Z6719,Z2083,Z2083⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7170,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4910 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R Z5622 u56 56) u107 107) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u62 Z2364 62),Z6802,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,Z7339,Z3456,Z3456⟩⟩,⟨⟨Z703,(R (R (R Z5051 u56 56) u117 117) u120 120),Z703,Z703⟩,⟨(R Z1653 u80 80),(R (R Z5735 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2613,Z6896,Z2613,Z2613⟩,⟨Z3677,(R Z7502 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4082,Z7723,(R u65 Z67 65)⟩,⟨Z1023,(R Z5273 u117 117),Z1023,Z1023⟩,⟨(R u98 Z1955 98),Z6058,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u57 Z2946 57),Z7063,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4492 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u98 Z2164 98),Z6739,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3318,(R Z7205 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z575 76),(R Z4933 u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1481,(R (R Z5663 u100 100) u107 107),Z1481,Z1481⟩,⟨(R u127 Z2435 127),Z6825,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3512,(R Z7406 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5111 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,(R Z6922 u28 28),Z2655,Z2655⟩,⟨Z3735,Z7535,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4154 u84 84) u107 107),(R Z7760 u28 28),(R Z162 u12 12)⟩,⟨Z1076,Z5296,Z1076,Z1076⟩,⟨(R u7 Z1992 7),Z6359,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7090,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4577 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,(R Z5533 u107 107),Z1210,Z1210⟩,⟨Z2242,Z6759,Z2242,Z2242⟩,⟨Z3359,Z7245,Z3359,Z3359⟩⟩,⟨⟨Z603,(R (R Z4994 u100 100) u109 109),Z603,Z603⟩,⟨(R Z1547 u90 90),(R (R Z5685 u100 100) u109 109),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2485,(R Z6847 u28 28),Z2485,Z2485⟩,⟨Z3566,(R Z7439 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,(R (R Z5794 u107 107) u109 109),Z1768,Z1768⟩,⟨Z2686,(R Z6949 u28 28),Z2686,Z2686⟩,⟨Z3780,Z7586,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z7628,(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5195 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1835,(R (R Z5833 u109 109) u117 117),Z1835,Z1835⟩,⟨(R u62 Z2780 62),(R Z6996 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z287,(R (R Z4267 u90 90) u100 100),Z7838,Z287⟩,⟨Z1113,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),Z1113,Z1113⟩,⟨Z2052,Z6638,Z2052,Z2052⟩,⟨(R u62 Z3191 62),Z7152,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4662 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5589 u100 100) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2316,(R Z6789 u80 80),Z2316,Z2316⟩,⟨Z3425,(R Z7294 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5025 u107 107) u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u127 (R u91 Z1598 91) 127),(R (R Z5721 u107 107) u117 117),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2560,Z6883,Z2560,Z2560⟩,⟨Z3644,(R Z7479 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z7692 u28 28),Z35⟩,⟨(R Z966 u84 84),(R Z5252 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5962,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u127 Z2869 127),Z7040,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4408 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),Z6725,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7181,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4914 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨(R u126 Z2386 126),Z6807,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R Z7357 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5064 u84 84) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u80 80),(R (R Z5744 u56 56) u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2625,Z6900,Z2625,Z2625⟩,⟨Z3694,Z7513,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4094,Z7728,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1046,(R Z5278 u107 107),Z1046,Z1046⟩,⟨(R u98 Z1962 98),Z6114,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u121 Z2953 121),(R Z7068 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 Z2177 98),Z6744,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3323,Z7212,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4943 u90 90) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1490,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1490,Z1490⟩,⟨Z2455,Z6833,Z2455,Z2455⟩,⟨Z3524,(R (R Z7413 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z773,(R (R Z5118 u84 84) u107 107),Z773,Z773⟩,⟨(R u98 Z1755 98),Z5772,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R Z2663 u123 123),Z6928,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3741,Z7549,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4172 u84 84),Z7777,(R u76 Z178 76)⟩,⟨Z1088,(R (R Z5304 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6406,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z7100,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4590 u107 107) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5542 u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2247,(R Z6764 u80 80),Z2247,Z2247⟩,⟨Z3376,(R Z7253 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z621,(R Z5000 u100 100),Z621,Z621⟩,⟨(R Z1574 u27 27),(R Z5691 u100 100),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2497,Z6853,Z2497,Z2497⟩,⟨Z3589,(R (R Z7446 u28 28) u80 80),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5153 u84 84) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5800 u107 107),Z1787,Z1787⟩,⟨Z2694,(R Z6961 u28 28),Z2694,Z2694⟩,⟨Z3793,(R Z7592 u28 28),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,Z7636,(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R (R Z5204 u90 90) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1839 u34 34),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u62 Z2792 62),Z7004,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z291,(R (R Z4283 u90 90) u109 109),Z291,Z291⟩,⟨Z1118,(R (R Z5365 u90 90) u109 109),Z1118,Z1118⟩,⟨Z2058,Z6695,Z2058,Z2058⟩,⟨(R u126 Z3202 126),Z7156,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4698 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1372 91),(R Z5600 u109 109),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2321,Z6793,Z2321,Z2321⟩,⟨Z3441,(R Z7303 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z684,(R Z5030 u109 109),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5726 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u34 34),Z6887,(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3651,Z7490,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3939 u107 107),Z7698,(R u1 Z40 1)⟩,⟨Z976,Z5258,Z976,Z976⟩,⟨Z1928,(R Z5990 u28 28),Z1928,Z1928⟩,⟨(R u57 Z2938 57),Z7049,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4459 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6729,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7189 u80 80),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z493,(R Z4921 u90 90),Z493,Z493⟩,⟨Z1447,(R Z5648 u117 117),Z1447,Z1447⟩,⟨(R u126 Z2393 126),Z6812,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3491,Z7378,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z719 7),(R Z5071 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5753 u107 107) u109 109),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2640,Z6911,Z2640,Z2640⟩,⟨Z3710,Z7519,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R Z7749 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z5283 u107 107),Z1051,Z1051⟩,⟨(R u98 Z1969 98),Z6162,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7075 u80 80),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4524 u109 109),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1187,(R (R Z5413 u90 90) u117 117),Z1187,Z1187⟩,⟨Z2196,(R Z6749 u80 80),Z2196,Z2196⟩,⟨Z3327,Z7223,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z592 76),Z4968,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1498 u125 125),(R (R Z5674 u100 100) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2469,Z6837,Z2469,Z2469⟩,⟨Z3533,(R Z7419 u80 80),Z3533,Z3533⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5127 u84 84) u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R u98 Z1759 98) u100 100),(R (R Z5780 u56 56) u120 120),(R (R u98 Z1759 98) u100 100),(R (R u98 Z1759 98) u100 100)⟩,⟨Z2668,(R (R Z6936 u28 28) u80 80),Z2668,Z2668⟩,⟨Z3758,Z7562,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7788,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5336 u90 90) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2013 71),Z6422,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7113,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,(R Z5552 u107 107),Z1235,Z1235⟩,⟨Z2254,Z6772,Z2254,Z2254⟩,⟨Z3384,Z7272,Z3384,Z3384⟩⟩,⟨⟨Z631,Z5005,Z631,Z631⟩,⟨(R u91 Z1580 91),(R (R (R Z5699 u56 56) u100 100) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2505 u80 80),Z6866,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3595,(R Z7454 u80 80),Z3595,Z3595⟩⟩,⟨⟨Z859,(R (R (R Z5161 u84 84) u107 107) u117 117),Z859,Z859⟩,⟨Z1803,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1803,Z1803⟩,⟨(R (R Z2716 u84 84) u100 100),Z6967,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3805,(R Z7596 u28 28),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3824,Z7614,(R u1 Z7 1)⟩,⟨Z877,(R Z5172 u84 84),Z877,Z877⟩,⟨(R Z1817 u107 107),(R (R Z5819 u109 109) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2740,(R Z6982 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4220 u107 107),Z7825,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R (R Z5348 u90 90) u117 117),Z1104,Z1104⟩,⟨(R u71 Z2022 71),Z6506,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u123 123),(R Z7130 u28 28),(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4623 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5562 u109 109) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u76 Z2281 76),(R Z6780 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3412,Z7278,Z3412,Z3412⟩⟩,⟨⟨(R Z651 u109 109),(R Z5012 u107 107),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u127 Z1589 127),(R Z5713 u117 117),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2525 57),Z6872,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3611,(R Z7459 u80 80),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7650 u28 28),(R u65 Z28 65)⟩,⟨(R Z941 u27 27),Z5241,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1893,(R Z5858 u117 117),Z1893,Z1893⟩,⟨Z2825,Z7026,Z2825,Z2825⟩⟩,⟨⟨Z296,(R (R (R Z4304 u56 56) u90 90) u120 120),Z296,Z296⟩,⟨Z1125,(R (R Z5373 u90 90) u107 107),Z1125,Z1125⟩,⟨(R Z2080 u120 120),(R Z6716 u80 80),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3207 126),Z7165,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z459,(R (R Z4724 u56 56) u120 120),Z459,Z459⟩,⟨(R u91 Z1381 91),(R (R Z5614 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 Z2358 62),Z6799,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3451,Z7328,Z3451,Z3451⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5039 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1641,Z5732,Z1641,Z1641⟩,⟨(R u98 Z2602 98),Z6892,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3666,Z7497,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4059 u90 90),Z7716,(R u65 Z64 65)⟩,⟨Z986,(R (R Z5265 u56 56) u120 120),Z986,Z986⟩,⟨(R u98 Z1951 98),Z6046,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z2943 57),(R Z7058 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4483 u100 100) u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1161 71),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2160 u34 34),Z6735,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u126 Z3303 126),(R Z7198 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z4929 u109 109),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R Z1472 u30 30),(R Z5656 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2408,Z6817,Z2408,Z2408⟩,⟨Z3503,(R Z7400 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5081 u84 84) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1700 65),(R Z5759 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z6918,Z2649,Z2649⟩,⟨Z3722,(R Z7529 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4144 u84 84) u100 100),(R Z7754 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1073 u117 117),Z5292,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1986 7),(R Z6322 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7082,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4554 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1205 u56 56),(R Z5525 u100 100),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2210,(R Z6754 u28 28),Z2210,Z2210⟩,⟨Z3353,Z7241,Z3353,Z3353⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4988 u56 56) u120 120),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u126 Z1541 126),(R (R Z5681 u100 100) u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2480 u64 64),(R Z6844 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3551,(R Z7432 u80 80),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5139 u84 84) u107 107),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R u98 Z1764 98) u100 100),(R (R Z5790 u107 107) u109 109),(R (R u98 Z1764 98) u100 100),(R (R u98 Z1764 98) u100 100)⟩,⟨Z2680,(R Z6943 u80 80),Z2680,Z2680⟩,⟨Z3775,Z7583,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,Z7624,(R u1 Z15 1)⟩,⟨Z887,(R (R (R Z5184 u56 56) u84 84) u120 120),Z887,Z887⟩,⟨Z1826,(R (R (R Z5825 u56 56) u109 109) u120 120),Z1826,Z1826⟩,⟨Z2745,Z6989,Z2745,Z2745⟩⟩,⟨⟨Z268,(R Z4259 u90 90),Z7830,Z268⟩,⟨Z1109,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1109,Z1109⟩,⟨Z2035,Z6530,Z2035,Z2035⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7139,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5574 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2297,(R Z6786 u80 80),Z2297,Z2297⟩,⟨Z3418,Z7288,Z3418,Z3418⟩⟩,⟨⟨Z657,(R (R Z5021 u107 107) u109 109),Z657,Z657⟩,⟨(R u127 Z1594 127),(R Z5718 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2547 121),Z6878,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3619,(R Z7472 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3877,Z7683,(R u65 Z32 65)⟩,⟨Z956,(R (R Z5249 u100 100) u107 107),Z956,Z956⟩,⟨(R Z1919 u109 109),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7032,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4391 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5378 u90 90) u117 117),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6720,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3246 127),(R Z7173 u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4911 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5623 u107 107),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u62 Z2365 62),Z6804,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3458,Z7346,Z3458,Z3458⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5054 u56 56) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1655 u80 80),Z5736,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2619,Z6897,Z2619,Z2619⟩,⟨Z3689,Z7508,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4086 u107 107),Z7724,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1024,(R (R Z5274 u56 56) u120 120),Z1024,Z1024⟩,⟨(R u98 Z1957 98),Z6059,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z2947 57),Z7064,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4498 u100 100) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u98 Z2167 98),Z6741,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3319,Z7208,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4934 u56 56) u120 120),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1484,(R (R Z5664 u100 100) u109 109),Z1484,Z1484⟩,⟨(R u127 Z2437 127),(R Z6829 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3517,(R Z7407 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1743 98),(R Z5766 u109 109),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2658,Z6923,Z2658,Z2658⟩,⟨Z3737,Z7536,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4156 u84 84) u107 107),(R Z7761 u28 28),(R Z163 u12 12)⟩,⟨Z1077,(R Z5299 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1993 7),Z6374,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7091,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4578 u56 56) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1222,(R Z5534 u109 109),Z1222,Z1222⟩,⟨Z2243,Z6760,Z2243,Z2243⟩,⟨Z3372,(R Z7250 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z609,(R Z4995 u100 100),Z609,Z609⟩,⟨Z1553,(R Z5687 u100 100),Z1553,Z1553⟩,⟨Z2486,Z6849,Z2486,Z2486⟩,⟨Z3568,(R Z7440 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5148 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R Z5796 u107 107),Z1770,Z1770⟩,⟨(R Z2689 u56 56),Z6954,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3782,(R Z7588 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7630,(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5197 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1836,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1836,Z1836⟩,⟨(R u62 Z2781 62),(R Z6998 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z288,(R (R Z4268 u90 90) u100 100),Z7844,Z288⟩,⟨Z1114,(R (R Z5361 u90 90) u100 100),Z1114,Z1114⟩,⟨(R Z2053 u56 56),Z6646,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7153,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4663 u56 56) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1368 91),(R Z5591 u100 100),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2318,(R Z6790 u80 80),Z2318,Z2318⟩,⟨Z3427,(R (R Z7297 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5026 u56 56) u107 107) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1606,(R (R (R Z5722 u56 56) u107 107) u120 120),Z1606,Z1606⟩,⟨(R Z2581 u34 34),Z6884,(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3645,(R Z7481 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3903 u84 84),(R Z7693 u28 28),(R u1 Z36 1)⟩,⟨Z971,(R (R Z5254 u100 100) u117 117),Z971,Z971⟩,⟨(R (R Z1923 u109 109) u117 117),Z5974,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7042,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4411 u56 56) u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1139 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),Z6726,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7183,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4915 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1427 91),Z5636,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 Z2388 126),(R Z6808 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R Z7359 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5065 u84 84) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1659,Z1659⟩,⟨Z2632,(R Z6902 u80 80),Z2632,Z2632⟩,⟨Z3696,Z7515,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,Z4095,(R Z7737 u28 28),Z88⟩,⟨Z1047,(R Z5279 u107 107),Z1047,Z1047⟩,⟨(R u98 Z1963 98),Z6126,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2961 121),(R Z7069 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4506 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1175 71),(R Z5406 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u98 Z2180 98),Z6745,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3324,(R Z7217 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4944 u90 90) u109 109),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1495 u125 125),(R Z5670 u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2459,Z6834,Z2459,Z2459⟩,⟨Z3528,(R Z7414 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z774,(R Z5121 u84 84),Z774,Z774⟩,⟨(R u98 Z1756 98),(R Z5775 u117 117),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2664 u123 123),(R Z6932 u80 80),(R Z2664 u123 123),(R Z2664 u123 123)⟩,⟨Z3750,Z7557,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4176 u84 84) u117 117),Z7779,(R (R Z190 u84 84) u100 100)⟩,⟨Z1089,(R (R (R Z5307 u56 56) u117 117) u120 120),Z1089,Z1089⟩,⟨(R u71 Z2007 71),(R Z6409 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3092 u64 64),Z7102,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4591 u107 107) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1232 u120 120),Z5544,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2248,Z6766,Z2248,Z2248⟩,⟨Z3378,(R Z7254 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z625,Z5002,Z625,Z625⟩,⟨(R Z1577 u63 63),(R (R Z5694 u100 100) u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2502 u80 80),Z6854,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3591,(R (R Z7448 u28 28) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R (R Z5803 u107 107) u117 117),Z1788,Z1788⟩,⟨(R (R Z2713 u100 100) u120 120),Z6964,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3795,(R Z7593 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,Z7637,(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5205 u56 56) u90 90) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1843,(R Z5848 u117 117),Z1843,Z1843⟩,⟨(R u126 Z2815 126),Z7006,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z292,(R Z4286 u90 90),Z292,Z292⟩,⟨Z1119,(R Z5366 u90 90),Z1119,Z1119⟩,⟨Z2071,Z6702,Z2071,Z2071⟩,⟨(R u126 Z3203 126),Z7158,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4699 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),Z5601,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2348,Z6794,Z2348,Z2348⟩,⟨Z3443,(R Z7305 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z686,(R Z5031 u109 109),Z686,Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5727 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2586 u34 34),Z6888,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3653,(R Z7491 u28 28),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3947,Z7702,(R u1 Z41 1)⟩,⟨Z977,(R Z5260 u109 109),Z977,Z977⟩,⟨Z1933,Z6002,Z1933,Z1933⟩,⟨(R u57 Z2939 57),Z7050,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4472 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7191 u80 80),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4923,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1461,(R (R Z5650 u56 56) u120 120),Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6813,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3495,Z7380,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5075 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5754 u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2642,Z6912,Z2642,Z2642⟩,⟨Z3712,Z7520,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4122 u84 84),(R Z7750 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,(R Z5285 u109 109),Z1054,Z1054⟩,⟨Z1974,Z6190,Z1974,Z1974⟩,⟨Z2965,(R Z7077 u80 80),Z2965,Z2965⟩⟩,⟨⟨Z334,Z4528,Z334,Z334⟩,⟨Z1193,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1193,Z1193⟩,⟨Z2198,Z6750,Z2198,Z2198⟩,⟨Z3328,Z7224,Z3328,Z3328⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z4971 u109 109),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1499 u125 125),(R (R (R Z5676 u100 100) u107 107) u117 117),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2472,(R Z6839 u28 28),Z2472,Z2472⟩,⟨Z3534,(R Z7420 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z811,(R (R Z5128 u84 84) u100 100),Z811,Z811⟩,⟨(R (R u98 Z1760 98) u100 100),(R (R (R Z5783 u56 56) u117 117) u120 120),(R (R u98 Z1760 98) u100 100),(R (R u98 Z1760 98) u100 100)⟩,⟨Z2669,(R Z6937 u80 80),Z2669,Z2669⟩,⟨Z3759,Z7566,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7791,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),Z6442,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3114,Z7121,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1242 57),(R Z5554 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6773,Z2256,Z2256⟩,⟨Z3385,Z7273,Z3385,Z3385⟩⟩,⟨⟨Z646,Z5006,Z646,Z646⟩,⟨(R u127 Z1583 127),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2506 u80 80),Z6867,(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3596,(R Z7455 u80 80),Z3596,Z3596⟩⟩,⟨⟨Z864,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z864,Z864⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6968,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3806,Z7599,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33223 ok33223)
