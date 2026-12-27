import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 6051252713483388846100) (lf 57349)) (node (lf 1008911880453079184) (lf 981901276328181844) (lf 8191237178713918963774) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 8265123228703135580212) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 1080992560946430038) (lf 15504007363) (lf 15504007363))) (node (node (lf 221195) (lf 3482023) (lf 909828289865531414) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1144039659006836836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 136353669906516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 129207784521898) (lf 999887086058979360) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14026940553) (lf 1035922481624170540) (lf 909828290536620064) (lf 14026940553)) (node (lf 11879702701) (lf 8633995046589074866204) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 9150566950839874437184) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 7305676339897124077576) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 102260353220619) (lf 855775195645329446) (lf 120409073868947)) (node (lf 106115691405487) (lf 9150539918246993887276) (lf 106115691405487) (lf 106115691405487)) (node (lf 12765570287405265141786) (lf 9371954907919625748556) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 6051252709085342334988) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138823) (lf 3178833) (lf 7453250299084138692628) (lf 1138823)) (node (lf 55528894275619) (lf 1144030862645379156) (lf 999906876395864132) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 8634112153373526245428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369535652) (lf 9371981937213971415130) (lf 15369535652) (lf 15369535652))) (node (node (lf 112711552868493) (lf 3441021) (lf 1071939182069088278) (lf 112711552868493)) (node (lf 26941055131685) (lf 1144050653854679160) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 125359358771296) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090831) (lf 7305541231908302716936) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161240211) (lf 1008905281637974068) (lf 909815092638990368) (lf 14161240211)) (node (lf 3959857203) (lf 9150566931048665137180) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 8412670170690432434248) (lf 5839167571) (lf 5839167571)) (node (lf 17114800375) (lf 8191237149027105013768) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805813403) (lf 954868679756480523) (lf 7453277332776530870314) (lf 10805813403)) (node (lf 175926223028256) (lf 9371999926323713490988) (lf 175926223028256) (lf 175926223028256)) (node (lf 1745101) (lf 1117009263874195540) (lf 1745101) (lf 1745101)) (node (lf 3490077) (lf 7453232280287582666764) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3244383) (lf 7453376399873705295892) (lf 1409392645)) (node (lf 99517413499013) (lf 1008926169741606923) (lf 1071978764487688286) (lf 99517413499013)) (node (lf 7047028807) (lf 116561118134336) (lf 7047028807) (lf 7047028807)) (node (lf 1071983720075411622) (lf 9150639026026098540640) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187979) (lf 837755301926486044) (lf 7453250302382673575962) (lf 1187979)) (node (lf 96768634421388) (lf 9150395794262824747036) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449731147) (lf 139653681234026) (lf 7449731147) (lf 7449731147)) (node (lf 8855513644349823500462) (lf 828744803935240200) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848892909928580) (lf 13422362635) (lf 7453277329477995986980) (lf 954848892909928580)) (node (lf 99517816152213) (lf 9150638988642703196188) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112082825364) (lf 8412724213885960978504) (lf 117112082825364) (lf 117112082825364)) (node (lf 1720444884563640382) (lf 6051198665889813790732) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112407) (lf 954873081494143048) (lf 1071950177185366058) (lf 4228112407)) (node (lf 13624713411) (lf 9150449850652492824628) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424395685918) (lf 9371972926716181774420) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309867) (lf 7453340366678639755276) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3228009) (lf 7453205264187376533526) (lf 73735)) (node (lf 11879637129) (lf 1035951068926492768) (lf 11879637129) (lf 11879637129)) (node (lf 114912455598217) (lf 136352864600136) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757368004680) (lf 9372026979807314968678) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1140957193) (lf 1080949681804935196) (lf 6272640670563140157472) (lf 1140957193)) (node (lf 11745452199) (lf 8633913981795782049820) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434569) (lf 9150611983537613340730) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124760752) (lf 7231844327605877866504) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 2214764553) (lf 15301959780) (lf 7305676356389798494246) (lf 2214764553)) (node (lf 1414162721943142426) (lf 125355869110316) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120967253) (lf 9372026963314640552008) (lf 8120967253) (lf 8120967253)) (node (lf 3449251) (lf 6493929530858903093260) (lf 3449251) (lf 3449251))) (node (node (lf 4362346525) (lf 981896878281670732) (lf 104465953521726) (lf 4362346525)) (node (lf 55531042086981) (lf 954862082821095476) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457250336) (lf 1117012562409111638) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522869) (lf 5903633724897170210836) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 828750302298767380) (lf 548869)) (node (lf 2885984291) (lf 1026937272601968724) (lf 8781541996272953114686) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 9371927873127721943092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8634112179769926238370) (lf 1144046255204073558) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1269899) (lf 3252619) (lf 7453340372176197894166) (lf 1269899)) (node (lf 129204227498147) (lf 1080990363735162982) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 15301640278) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574827) (lf 909818392046288934) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7674638256168252833928) (lf 1116987274916986924) (lf 7674701306558673305632) (lf 7674638256168252833928)) (node (lf 132504104607919) (lf 8412670146501176623132) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579089) (lf 9371954901322555981888) (lf 132505178579089) (lf 132505178579089)) (node (lf 135255098540210) (lf 7453277314084833198088) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 8043618172539877081226) (lf 1026922976333217803) (lf 7674737338654227218470) (lf 8043618172539877081226)) (node (lf 140200686117023) (lf 1053936877918928940) (lf 140200686117023) (lf 140200686117023)) (node (lf 122610245066955) (lf 9371972922318135263308) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 828750301761896460) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204363) (lf 3342673) (lf 855785094202769428) (lf 1204363)) (node (lf 10773348927598900822020) (lf 123151745466379) (lf 8781560015069509140550) (lf 10773348927598900822020)) (node (lf 927851487757353094) (lf 9371999930721760002100) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273252903) (lf 9150666044325327929434) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7526974222789667537028) (lf 3359103) (lf 6493974574551758274586) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 7527046286976412385308) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027432133) (lf 136354475212896) (lf 14027432133) (lf 14027432133)) (node (lf 132507192058031) (lf 5682263782215928414216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801122323) (lf 1035926877187244043) (lf 8781587015776552484896) (lf 46732801122323)) (node (lf 12148170915) (lf 8855446047466539712540) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 9150539933640156676168) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 8191246156226359771144) (lf 2039929) (lf 2039929))) (node (node (lf 88521223348365) (lf 981890281211904064) (lf 999900283755282474) (lf 88521223348365)) (node (lf 106115691389089) (lf 116560312827956) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826911) (lf 8634058127770183745620) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7305676342096147333132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 8781559987581718446100) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 1035947767908483083) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 131954281152576) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243941) (lf 9372063005305799114848) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695889) (lf 918820095219302428) (lf 7453277323980437848090) (lf 1695889)) (node (lf 4228259887) (lf 109961632350236) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 7379562422871689527354) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 675614717875765256) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519248516) (lf 14227767307) (lf 7453340379872779288612) (lf 954862087519248516)) (node (lf 99517749035156) (lf 9372062967922403770396) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232641372183) (lf 8486529204579442917448) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310257855) (lf 828743704692031500) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805829783) (lf 1008916277022687304) (lf 855780693203468336) (lf 10805829783)) (node (lf 14161600707) (lf 8633977045384704884788) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612319) (lf 9371981933915436531796) (lf 140202699612319) (lf 140202699612319)) (node (lf 3506477) (lf 7453367388276404027404) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122439) (lf 3391851) (lf 828753600967917590) (lf 1122439)) (node (lf 12416491657) (lf 1080987065200279648) (lf 12416491657) (lf 12416491657)) (node (lf 114362699792520) (lf 123158993305676) (lf 114362699792520) (lf 114362699792520)) (node (lf 61030076604459) (lf 9372063010803357253738) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 810742500255236140) (lf 7010528447911373914144) (lf 2214731785)) (node (lf 16040452263) (lf 8412580074508629049372) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192777) (lf 9372062984415078187066) (lf 62128917192777) (lf 62128917192777)) (node (lf 958563) (lf 720650714149552136) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 16107044871) (lf 7453277330577507614758) (lf 1269787)) (node (lf 102816351084699) (lf 9150422824656682041388) (lf 102816351084699) (lf 102816351084699)) (node (lf 991317) (lf 8486457149184428113996) (lf 991317) (lf 991317)) (node (lf 3211529) (lf 8781325796003048243212) (lf 3211529) (lf 3211529))) (node (node (lf 6510092321) (lf 1035940071326973963) (lf 936857586492899398) (lf 6510092321)) (node (lf 97926681115941660810297348) (lf 8486457135990288580660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101206689) (lf 1080987063388209238) (lf 15101206689) (lf 15101206689)) (node (lf 3211583) (lf 675621314945531924) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286739) (lf 3342663) (lf 7674566191972782178324) (lf 286739)) (node (lf 11476967587) (lf 1053958868151468043) (lf 8191291221909447508030) (lf 11476967587)) (node (lf 56629748359235) (lf 8855446060660679245876) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604255219359170596) (lf 8634085152666482901082) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 42333143932933) (lf 3449251) (lf 8191246163922941165590) (lf 42333143932933)) (node (lf 129205167055019) (lf 1144040757645852683) (lf 129205167055019) (lf 129205167055019)) (node (lf 42336231399437) (lf 16643981398) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 936859781019861066) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 864790088797028363) (lf 7453367399271520305184) (lf 1812127763)) (node (lf 132504104607917) (lf 1008892084881113116) (lf 132504104607917) (lf 132504104607917)) (node (lf 132506252353681) (lf 9371999937318829768768) (lf 132506252353681) (lf 132506252353681)) (node (lf 958517) (lf 936849886690279432) (lf 958517) (lf 958517))) (node (node (lf 15944730714125) (lf 1053944576715079738) (lf 909818391173873702) (lf 15944730714125)) (node (lf 1144019871287689390) (lf 9371927868729675431980) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 999919527894007962) (lf 9150666036628746534988) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195163) (lf 7453205258689818394636) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597587) (lf 3539285) (lf 999900282278887444) (lf 1597587)) (node (lf 125905692565667) (lf 126450683002891) (lf 8781650087062056714310) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 116560715481146) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 8634103170363527299168) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 139275) (lf 3473791) (lf 7453205266386399789082) (lf 139275)) (node (lf 97318390292645) (lf 8633850931400998748188) (lf 97318390292645) (lf 97318390292645)) (node (lf 936861435992506508) (lf 131956697071716) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 131407411994831) (lf 7231790284410349322248) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801187861) (lf 1116991671687872523) (lf 828753601907441700) (lf 46732801187861)) (node (lf 1482805) (lf 8634103132980131954716) (lf 1482805) (lf 1482805)) (node (lf 981901281160872082) (lf 1053952271081717832) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 16712122552) (lf 8191264170624869285896) (lf 16712122552) (lf 16712122552))) (node (node (lf 720662262378037388) (lf 1035933474257109003) (lf 8781505956480817807402) (lf 720662262378037388)) (node (lf 106115624272032) (lf 125356405981236) (lf 106115624272032) (lf 106115624272032)) (node (lf 69825498701911) (lf 8634085149367948017748) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 8781415867995595816972) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 8781650059574266019860) (lf 11074084997)) (node (lf 1324114368627269638) (lf 1080983766665396314) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 57729259970569) (lf 116561655005256) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129454243913) (lf 8855491123045232099428) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1302663) (lf 85771235803164) (lf 7453340374375221149722) (lf 1302663)) (node (lf 7449468971) (lf 119857237147676) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 8634031091878768312378) (lf 13893198023) (lf 13893198023)) (node (lf 62129454063665) (lf 7305604282303086018568) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134634630) (lf 1138774) (lf 7453376408669798318116) (lf 10134634630)) (node (lf 16711622837) (lf 102266124582956) (lf 16711622837) (lf 16711622837)) (node (lf 712789) (lf 9371972920119112007752) (lf 712789) (lf 712789)) (node (lf 140204243140798) (lf 7453151215494289850380) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12819095707) (lf 1035937874786959432) (lf 8781541988576371720240) (lf 12819095707)) (node (lf 8338874188302428700867) (lf 7822338320538517733428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161129118) (lf 9150666041026793046100) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244337) (lf 8781541968785162420236) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3539307) (lf 747680008495218710) (lf 1122313)) (node (lf 101166211170440) (lf 1144037459110920203) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829040083011) (lf 136353133035596) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630361895557480490) (lf 666609718516678668) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5436088337) (lf 864785695783780396) (lf 765699904562872352) (lf 5436088337)) (node (lf 35737416605713) (lf 9371810766343270563868) (lf 35737416605713) (lf 35737416605713)) (node (lf 101553901283135817486237712) (lf 8265042170506912530496) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 6272640657369000624136) (lf 974931) (lf 974931))) (node (node (lf 85232590957989897477251082) (lf 16644104312) (lf 909828290939273254) (lf 85232590957989897477251082)) (node (lf 102816283967642) (lf 9150485875051465343020) (lf 102816283967642) (lf 102816283967642)) (node (lf 991305) (lf 1008918473160179788) (lf 991305) (lf 991305)) (node (lf 3178765) (lf 6272586616372495335436) (lf 3178765) (lf 3178765))) (node (node (lf 123708011454623) (lf 1080976070084001868) (lf 999910180299456586) (lf 123708011454623)) (node (lf 125908377182403) (lf 9371900851529957670964) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1053967664244621398) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 6272586620770541846548) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 7453223277486374420500) (lf 1138821)) (node (lf 12013887651) (lf 1080980468130512980) (lf 7674737355146901635140) (lf 12013887651)) (node (lf 56630151012419) (lf 8634103146174271488052) (lf 56630151012419) (lf 56630151012419)) (node (lf 15369781444) (lf 8486529214475047567450) (lf 15369781444) (lf 15369781444))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 8191264178321450680342) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 1117024658043895920) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1495237412451287052) (lf 126458467762266) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332299202606) (lf 5682227753418909384712) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161191059) (lf 954862082686615563) (lf 8191246169420499304480) (lf 14161191059)) (node (lf 16174686353) (lf 8412697168098940895260) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966672) (lf 9150503904843137646664) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147479) (lf 7453340364479616499720) (lf 8121147479) (lf 8121147479))) (node (node (lf 1279039888305635340) (lf 1144016569262653498) (lf 999890383721447462) (lf 1279039888305635340)) (node (lf 1144019321196232862) (lf 8634103141776224976940) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1794205) (lf 1026937269984608340) (lf 1794205) (lf 1794205)) (node (lf 3326235) (lf 7305649320498383061004) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3473755) (lf 7453367392674450538516) (lf 872488965)) (node (lf 15369347237) (lf 136348502523990) (lf 1071967769371410506) (lf 15369347237)) (node (lf 40136939708425) (lf 126456320278586) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143297191) (lf 8634112177562782056544) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253963) (lf 810733698323546123) (lf 7453223280784909303834) (lf 253963)) (node (lf 96768634470564) (lf 8412526031313100505116) (lf 96768634470564) (lf 96768634470564)) (node (lf 6376005711) (lf 131956831289446) (lf 6376005711) (lf 6376005711)) (node (lf 140203773452495) (lf 5682272789415183171592) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 99516339626117) (lf 12885426187) (lf 7305676355290286866468) (lf 99516339626117)) (node (lf 11363716796102272647188) (lf 8634112140179386712092) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308434414017740820) (lf 8265123239698251857992) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089087) (lf 999873891047030792) (lf 2089087) (lf 2089087))) (node (node (lf 6375612447) (lf 1116998268757737483) (lf 7674755355251759988778) (lf 6375612447)) (node (lf 4765294659) (lf 139650057355316) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451415) (lf 8486529211176512684116) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 909828289194442764) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 6272613643467817746454) (lf 13221601413)) (node (lf 11879637157) (lf 1144034160575987723) (lf 11879637157) (lf 11879637157)) (node (lf 7047028745) (lf 125357748158536) (lf 7047028745) (lf 7047028745)) (node (lf 66527500738633) (lf 9372026978707803340900) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1695903) (lf 1026906486276390940) (lf 7674755346455666966554) (lf 1695903)) (node (lf 11879702699) (lf 128653330300956) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 8634058113476532584506) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792259289136) (lf 6272613635771236352008) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 188437) (lf 15033171979) (lf 909817291662245924) (lf 188437)) (node (lf 34638576050203) (lf 116559775957036) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885321) (lf 8855491107652069310536) (lf 8120885321) (lf 8120885321)) (node (lf 3227907) (lf 8781316788803793485836) (lf 3227907) (lf 3227907))) (node (node (lf 14966841503) (lf 1117002668079775816) (lf 8781560002974881234992) (lf 14966841503)) (node (lf 55530505150531) (lf 8633995059783214399540) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510338129) (lf 1026940568519524438) (lf 6510338129) (lf 6510338129)) (node (lf 3391797) (lf 8781559983183671934988) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13490069641) (lf 3309935) (lf 8191147084731138834454) (lf 13490069641)) (node (lf 58827831877675) (lf 1053967666459263076) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 125358553464916) (lf 129206375243971) (lf 129206375243971)) (node (lf 129207851638955) (lf 909811794976522266) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879456909) (lf 954857688331354156) (lf 8191147090228696973344) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 9371846795140289593372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178595533) (lf 8412670166292385923136) (lf 132505178595533) (lf 132505178595533)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 918836583665713163) (lf 1071957877524906022) (lf 120409073885339)) (node (lf 69823350956063) (lf 8265096202707324796972) (lf 69823350956063) (lf 69823350956063)) (node (lf 1558297154224275530) (lf 8265123241897275113548) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453))) (node (node (lf 864779649745649808) (lf 116557292945492) (lf 122058139566174) (lf 864779649745649808)) (node (lf 117111478853765) (lf 1053941275965440052) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772459235) (lf 1053968763756265558) (lf 15772459235) (lf 15772459235)) (node (lf 3473729) (lf 7305604288900155785236) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 6125039689778361270292) (lf 90117)) (node (lf 1008911880453062800) (lf 1008922873824018516) (lf 7453376422963449479230) (lf 1008911880453062800)) (node (lf 8412670172896167502018) (lf 8412697181293080428596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15504007331) (lf 1117021358502264918) (lf 15504007331) (lf 15504007331))) (node (node (lf 352267) (lf 3359091) (lf 999900282413105174) (lf 352267)) (node (lf 102816082665643) (lf 1053968763756265483) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 139652204838996) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1071985919098699946) (lf 87968782811168) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879587985) (lf 1053936880133685292) (lf 999900283084193824) (lf 11879587985)) (node (lf 132503030849709) (lf 9150503880653881835548) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178579145) (lf 8412724209487914467392) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859795) (lf 7453250292487068925960) (lf 1859795) (lf 1859795))) (node (node (lf 8043492070650799079562) (lf 981886979388424203) (lf 8781505954281794551846) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 9371900847131911159852) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070923) (lf 8486529206778466173004) (lf 14967070923) (lf 14967070923)) (node (lf 3260687) (lf 6125039685380314759180) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3211601) (lf 828759098391920660) (lf 1204359)) (node (lf 55528894341157) (lf 1144030862041055243) (lf 1071964470836527172) (lf 55528894341157)) (node (lf 113812943986883) (lf 9150620987438333214772) (lf 113812943986883) (lf 113812943986883)) (node (lf 1892455) (lf 8855491117547673960538) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 3473789) (lf 6051252716781923729434) (lf 95118293049477)) (node (lf 26941055131661) (lf 1144050654123114616) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980293) (lf 126458870415456) (lf 13758980293) (lf 13758980293)) (node (lf 132507192090799) (lf 7453115184498247565320) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7748434236364146507923) (lf 1008905281906409524) (lf 8781559994178788212768) (lf 7748434236364146507923)) (node (lf 3557187619) (lf 8412724189696705167388) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 8486457146985404858440) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 882780300735184904) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 954868683447631936) (lf 792726999885283370) (lf 86322065875085)) (node (lf 1441187619047604256) (lf 9150666019036560490540) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1745053) (lf 1144030862041071700) (lf 1745053) (lf 1745053)) (node (lf 3522845) (lf 8191102043237306908684) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3277151) (lf 7674755343157132083220) (lf 2483134469)) (node (lf 125906229502117) (lf 1008926172627337306) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528713) (lf 12885606464) (lf 4899528713) (lf 4899528713)) (node (lf 1108012517094375590) (lf 9371999954911015813216) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187975) (lf 864776894657298443) (lf 7674611231267590848538) (lf 1187975)) (node (lf 1433647) (lf 9371756723147742019612) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 136355548954736) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762365821102) (lf 7010438362724686807048) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087519248530) (lf 13422911560) (lf 792723701350400036) (lf 954862087519248530)) (node (lf 101716973625493) (lf 9371999917527620468764) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376054855) (lf 8634085142770878251080) (lf 6376054855) (lf 6376054855)) (node (lf 1720444884563509310) (lf 6124985642184786214924) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596055) (lf 109960223178824) (lf 909828291610361904) (lf 6375596055)) (node (lf 14161584323) (lf 7527172400960118521908) (lf 14161584323) (lf 14161584323)) (node (lf 105785658223678075989245982) (lf 8634112170965712289876) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391789) (lf 8191210129628363997196) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3309929) (lf 8191075027137100775446) (lf 188423)) (node (lf 12416508041) (lf 1053965467167572064) (lf 12416508041) (lf 12416508041)) (node (lf 114362699792580) (lf 139651399532616) (lf 114362699792580) (lf 114362699792580)) (node (lf 13282196226605860044872) (lf 9372063008604333998182) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 2214731789) (lf 1116978477548142603) (lf 828753601639006240) (lf 2214731789)) (node (lf 12819226795) (lf 9150422815860589019164) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395977) (lf 9371972912422530613306) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124760752) (lf 7305631303900850290696) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 270357) (lf 15436144742) (lf 7453250308979743342630) (lf 270357)) (node (lf 105015911276715) (lf 126455380754476) (lf 105015911276715) (lf 105015911276715)) (node (lf 794709) (lf 8043735291414593568844) (lf 794709) (lf 794709)) (node (lf 3482023) (lf 7010438364923710062604) (lf 3482023) (lf 3482023))) (node (node (lf 6509830173) (lf 1008918473160097803) (lf 909834889216999492) (lf 6509830173)) (node (lf 46734412128261) (lf 8043735278220454035508) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101321425) (lf 1026943867054456918) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 828744804740546580) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 7010483405318030360596) (lf 548871)) (node (lf 2886000675) (lf 1035944469373550603) (lf 7674755366246876266558) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 8412724202890844700724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1144050653250650198) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3375481) (lf 8191210135125922136086) (lf 1400971)) (node (lf 129205167038635) (lf 1117019160485757030) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 15435874390) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 111063023394890) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 12080021515) (lf 8191210140623480274976) (lf 1204243)) (node (lf 12953460909) (lf 8634031075386093895708) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353737) (lf 9150611986836148224064) (lf 132506252353737) (lf 132506252353737)) (node (lf 991349) (lf 855785093397463048) (lf 991349) (lf 991349))) (node (node (lf 1286173) (lf 1026922978950807610) (lf 8191246172719034187814) (lf 1286173)) (node (lf 140200551866543) (lf 1116987273641639980) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245066907) (lf 8855473095452583051340) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 7010483400919983849484) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335435) (lf 3424597) (lf 891813891221798932) (lf 1335435)) (node (lf 11611185315) (lf 125353386082390) (lf 936857581124190278) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 9150666023434607001652) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 9372026973210245202010) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7527046280383705464964) (lf 3383707) (lf 828750302701420570) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 7822194192156302082076) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 139653010145376) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735759) (lf 5903624711100845686792) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3557007381) (lf 1035926879670681652) (lf 999887085186564128) (lf 3557007381)) (node (lf 12148170899) (lf 9150593952646429409308) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 9371900862525073948744) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583272) (lf 891787499989942280) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10805813397) (lf 1008911876090232843) (lf 101166479114282) (lf 10805813397)) (node (lf 106115691323553) (lf 12080300084) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690034775) (lf 9150566961834990714964) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227941) (lf 7453250294686092181516) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 936830093333495828) (lf 4630814725)) (node (lf 1324083581831888902) (lf 1035947770391609434) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 44535120437257) (lf 136352327729216) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500755045) (lf 8855473108646722584676) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 954848888546885643) (lf 909828290133966874) (lf 1302667)) (node (lf 7449485359) (lf 112160655638556) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 9150449853951027707962) (lf 14027448519) (lf 14027448519)) (node (lf 62129856913489) (lf 5903651732698609958920) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10256777031044682629126) (lf 14228217940) (lf 8191210142822503530532) (lf 10256777031044682629126)) (node (lf 101167217803412) (lf 7822230229749414133804) (lf 101167217803412) (lf 101167217803412)) (node (lf 6510272597) (lf 8634103157169387765832) (lf 6510272597) (lf 6510272597)) (node (lf 140203773386943) (lf 7010429357724455305228) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819112095) (lf 1026930675263766600) (lf 7453367408067613327408) (lf 12819112095)) (node (lf 15235342531) (lf 8855337974269622157364) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621479630) (lf 8855491114249139077204) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522861) (lf 7453376395475658784780) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3441003) (lf 7305658333195195957270) (lf 1237127)) (node (lf 12416589961) (lf 1117015860944044039) (lf 12416589961) (lf 12416589961)) (node (lf 114362699776136) (lf 125358016593996) (lf 114362699776136) (lf 114362699776136)) (node (lf 1630363545429098570) (lf 9372063014101892137072) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473609) (lf 11543085067) (lf 7305676353091263610912) (lf 3288473609)) (node (lf 16040583343) (lf 8486367050803601473564) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192721) (lf 7822320312737077985344) (lf 62128917192721) (lf 62128917192721)) (node (lf 958547) (lf 6125057697579801018376) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 16107233392) (lf 855785095410728998) (lf 50031738724379)) (node (lf 104466155454634) (lf 8265006130714777223212) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120967241) (lf 8634031101774372962380) (lf 8120967241) (lf 8120967241)) (node (lf 3227913) (lf 5903651734897633214476) (lf 3227913) (lf 3227913))) (node (node (lf 87046201075363972919820304) (lf 1035940073810214988) (lf 108864000032838) (lf 87046201075363972919820304)) (node (lf 97926681115943860034904068) (lf 8634031088580233429044) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 123709957996704) (lf 1117015860944044118) (lf 123709957996704) (lf 123709957996704)) (node (lf 3244351) (lf 5903651739295679725588) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3162443) (lf 720657311219318804) (lf 548899)) (node (lf 11476983971) (lf 1053958870366240852) (lf 936853183077679166) (lf 11476983971)) (node (lf 47834058006599) (lf 9150593965840568942644) (lf 47834058006599) (lf 47834058006599)) (node (lf 13134604253569890156580) (lf 8855446081551400173658) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 42334217805837) (lf 3473785) (lf 891795196571336726) (lf 42334217805837)) (node (lf 129205167022243) (lf 1144040758518464614) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388872717) (lf 17046683734) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 999910175803162698) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10134659219) (lf 864790093830291508) (lf 8191237162221244547104) (lf 10134659219)) (node (lf 132503030833297) (lf 1026906483659030556) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906966728) (lf 9150666030031676768320) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023543) (lf 999900281473581064) (lf 2023543) (lf 2023543))) (node (node (lf 18143888187405) (lf 1080966174479351866) (lf 8781559997477323096102) (lf 18143888187405)) (node (lf 1144019871287689374) (lf 8486511174787770613804) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843419) (lf 9372062994310682837068) (lf 1843419) (lf 1843419)) (node (lf 3244315) (lf 8191075021639542636556) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597603) (lf 3359067) (lf 101165002719252) (lf 1597603)) (node (lf 125906229436579) (lf 128651921014870) (lf 936859780147445834) (lf 125906229436579)) (node (lf 1646665) (lf 12482953274) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 8855464099248444571744) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253969) (lf 3506559) (lf 8191075029336124031002) (lf 253969)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695823) (lf 136354743648356) (lf 1695823) (lf 1695823)) (node (lf 131407411994799) (lf 7305577260705321746440) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 99516339626131) (lf 1116991672963498036) (lf 7305658340891777351716) (lf 99516339626131)) (node (lf 29140480991253) (lf 8855464061865049227292) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1080973869248593992) (lf 1744981) (lf 1744981)) (node (lf 16712122552) (lf 909801898499457032) (lf 16712122552) (lf 16712122552))) (node (node (lf 1302559) (lf 1035933476740448320) (lf 7453367404769078444074) (lf 1302559)) (node (lf 106115624206496) (lf 128654940913716) (lf 106115624206496) (lf 106115624206496)) (node (lf 53332690001951) (lf 8855446078252865290324) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 7453277316283856453644) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 1071938082557460500) (lf 13221568645)) (node (lf 15503515811) (lf 1117012563415990362) (lf 15503515811) (lf 15503515811)) (node (lf 7047094345) (lf 13422477384) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755017) (lf 9150639028225121796196) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433735) (lf 981870486713761803) (lf 7453367395972985421850) (lf 1433735)) (node (lf 4228243495) (lf 123155772080156) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 9150539925943575281722) (lf 14966972619) (lf 14966972619)) (node (lf 1657386792662138960) (lf 7453178234893030866952) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10604437638) (lf 14630469643) (lf 8191246171619522560036) (lf 10604437638)) (node (lf 16711688377) (lf 105564659515436) (lf 16711688377) (lf 16711688377)) (node (lf 6510272585) (lf 8634112164368642523208) (lf 6510272585) (lf 6510272585)) (node (lf 140203706269886) (lf 7674512144379207122956) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966579355) (lf 1053952273028038728) (lf 7674755358550294872112) (lf 14966579355)) (node (lf 1613893) (lf 8265060178308352278580) (lf 1613893) (lf 1613893)) (node (lf 1144037465621381278) (lf 9372026969911710318676) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309873) (lf 7674755338759085572108) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1140924421) (lf 3162479) (lf 7453250300183650320406) (lf 1140924421)) (node (lf 101166882275464) (lf 1035953265466703883) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979623499) (lf 14227783764) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164155175485482) (lf 720652914045222924) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5436219409) (lf 900814492534374444) (lf 7305703374689027883040) (lf 5436219409)) (node (lf 62126769446957) (lf 8265042150715703230492) (lf 62126769446957) (lf 62126769446957)) (node (lf 101553901350691461298454544) (lf 9371846814931498893376) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 16644137080) (lf 936849888703545382) (lf 85232590957989897410068490)) (node (lf 855786745484361882) (lf 8633995055385167888428) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1794139) (lf 1053954470104973388) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 828747003226963980) (lf 3195149) (lf 3195149))) (node (node (lf 106113677893777) (lf 1117004866834595916) (lf 111063023288394) (lf 106113677893777)) (node (lf 117111747322053) (lf 981883680853770292) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778806339) (lf 1080989262411497558) (lf 6778806339) (lf 6778806339)) (node (lf 3375425) (lf 6493947549655459119124) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 828753600833699860) (lf 1204357)) (node (lf 15235113123) (lf 1117009264881107028) (lf 891820485338775620) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 8855464075059188760628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15369781412) (lf 8855464095949909688410) (lf 15369781412) (lf 15369781412))) (node (node (lf 81000834017453136398098442) (lf 3375485) (lf 909809595080851478) (lf 81000834017453136398098442)) (node (lf 8633913990596238000266) (lf 1117024658312331376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1495239061920055308) (lf 128657491050586) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 110621361574202983892762670) (lf 5903588682303826657288) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10403111059) (lf 954862086377865268) (lf 891800694129475616) (lf 10403111059)) (node (lf 132504104607889) (lf 8486484144393913319452) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906933904) (lf 954873077937373256) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523800679) (lf 7305793433487435923464) (lf 8523800679) (lf 8523800679))) (node (node (lf 1279038238836817932) (lf 918839882200645643) (lf 8781650069469870669862) (lf 1279038238836817932)) (node (lf 1581121) (lf 9150611975841031946284) (lf 1581121) (lf 1581121)) (node (lf 1843413) (lf 1035944469373567060) (lf 1843413) (lf 1843413)) (node (lf 3375389) (lf 7453223273088327909388) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 7674728321559367811092) (lf 1409359877)) (node (lf 12148056197) (lf 136347495612427) (lf 999913473465630800) (lf 12148056197)) (node (lf 5436416071) (lf 131953878499386) (lf 5436416071) (lf 5436416071)) (node (lf 135805189808295) (lf 9150621011627589025888) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385035) (lf 810733704162213916) (lf 828753601236353050) (lf 385035)) (node (lf 792728653582860428) (lf 8486313007608072929308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449747535) (lf 136354877866086) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452463) (lf 5903633718300100444168) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 12886040640) (lf 7453250307880231714852) (lf 117110136348821)) (node (lf 1387172460461588500) (lf 9150620974244193681436) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14295916693) (lf 8634058121173113978952) (lf 14295916693) (lf 14295916693)) (node (lf 69826975227999) (lf 5534689831825006821388) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 2080595991) (lf 1116998270033264704) (lf 8191264189316566958122) (lf 2080595991)) (node (lf 5033730115) (lf 8412553066105004310580) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451407) (lf 8634103163766457532500) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 936849886958714892) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3359079) (lf 6493974572352735019030) (lf 11074183301)) (node (lf 12416508069) (lf 1026943867054456843) (lf 12416508069) (lf 12416508069)) (node (lf 114912455614661) (lf 126457259802696) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 9372063007504822370404) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695919) (lf 1035913683047514123) (lf 909811794104107034) (lf 1695919)) (node (lf 11879702695) (lf 131951865233436) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 9150566947541339553850) (lf 16040845519) (lf 16040845519)) (node (lf 132507191877809) (lf 6493974564656153624584) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214780937) (lf 15033524320) (lf 8781559996377811468324) (lf 2214780937)) (node (lf 1414164371814629418) (lf 11543429164) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 712777) (lf 9150639012831959007304) (lf 712777) (lf 712777)) (node (lf 3293443) (lf 5682272791614206427148) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627843104918) (lf 954875276826345483) (lf 8191291214212866113584) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 8855355988668131672116) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338081) (lf 1035947767908483158) (lf 6510338081) (lf 6510338081)) (node (lf 3424565) (lf 8781650055176219508748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 900799099506311300) (lf 3408241) (lf 792716004769005590) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 1080989263955099748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206509461699) (lf 126458065109076) (lf 129206509461699) (lf 129206509461699)) (node (lf 130857656139978) (lf 999883787524096026) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 14026940557) (lf 981879286095626284) (lf 8781442900588476366880) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 8043699236229295472668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573321) (lf 8634031095177303195712) (lf 123709085573321) (lf 123709085573321)) (node (lf 13651122103079349665842) (lf 7453232278088559411208) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 102815008776339) (lf 918836587893719098) (lf 7305766428382346068006) (lf 102815008776339)) (node (lf 11732417495893935505438) (lf 8412670155297269645356) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1558297154224275482) (lf 9150566957436944203852) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326221) (lf 7453178237092054122508) (lf 3326221) (lf 3326221))) (node (node (lf 1008894837821505680) (lf 116554004594699) (lf 1071978769453793374) (lf 1008894837821505680)) (node (lf 125907571875973) (lf 1080962874132316212) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789635) (lf 1080990361923141718) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 7453178241490100633620) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 6272613642368306118676) (lf 155653)) (node (lf 1335331) (lf 1008922874092453972) (lf 8191246185913173721150) (lf 1335331)) (node (lf 7822338331541218279556) (lf 8634058110177997701172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772442819) (lf 1144042956669141078) (lf 15772442819) (lf 15772442819))) (node (node (lf 614411) (lf 3424627) (lf 101165136936982) (lf 614411)) (node (lf 129204361732267) (lf 1053968765970890854) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058124478226456714) (lf 14630469718) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1957999) (lf 909817292534661156) (lf 1957999) (lf 1957999))) (node (node (lf 14027071633) (lf 1080958477897957420) (lf 101165808025632) (lf 14027071633)) (node (lf 12953460911) (lf 9371864809538799108124) (lf 12953460911) (lf 12953460911)) (node (lf 114912724066449) (lf 8855446067257749012544) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 7010555456314998652936) (lf 1859763) (lf 1859763))) (node (node (lf 8043618172539944263818) (lf 981886982677020730) (lf 7453367402570055188518) (lf 8043618172539944263818)) (node (lf 140200686117051) (lf 1008900880974135340) (lf 140200686117051) (lf 140200686117051)) (node (lf 14967070875) (lf 8855464088253328293964) (lf 14967070875) (lf 14967070875)) (node (lf 3293455) (lf 6272613637970259607564) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3244369) (lf 7010555462912068419604) (lf 1335431)) (node (lf 10773132750418740527108) (lf 119852807929867) (lf 7674755370644922777670) (lf 10773132750418740527108)) (node (lf 127007083520195) (lf 8855491096656953032756) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616135) (lf 9150639022727563657306) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552966797) (lf 3506557) (lf 6125039693076896153626) (lf 112711552966797)) (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 128657893703776) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735783) (lf 630578721601978376) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 1026919677798285323) (lf 8191291205416773091360) (lf 1220629)) (node (lf 3557187603) (lf 8486511165991677591580) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 8634031099575349706824) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 7453376393276635529224) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537361557) (lf 105558888153099) (lf 855785095679164458) (lf 10537361557)) (node (lf 175926222913568) (lf 9372062976718496792620) (lf 175926222913568) (lf 175926222913568)) (node (lf 1679517) (lf 8265123246295321624660) (lf 1679517) (lf 1679517)) (node (lf 3178785) (lf 7010528436916257636364) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 8191264177221939052564) (lf 4630618117)) (node (lf 125905692565637) (lf 1026940568519524363) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259986953) (lf 123158187999296) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720617126) (lf 9150666047623862812768) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302673) (lf 864776899690758172) (lf 8191120065332397817882) (lf 1302673)) (node (lf 3288719403) (lf 102265050841116) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 139654083887216) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762097385646) (lf 7305586267904576503816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954862087049461892) (lf 13690830859) (lf 909828290805055524) (lf 954862087049461892)) (node (lf 101167217918116) (lf 9150666010240467468316) (lf 101167217918116) (lf 101167217918116)) (node (lf 6376054807) (lf 9150593976835685220424) (lf 6376054807) (lf 6376054807)) (node (lf 140204310388959) (lf 6272559594774731063308) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375858207) (lf 109960491614280) (lf 101166881767472) (lf 6375858207)) (node (lf 15235326147) (lf 7822320306140008218676) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862863) (lf 8855473099850629562452) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440941) (lf 855760901994168332) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3342697) (lf 720658410730946582) (lf 319495)) (node (lf 12416589989) (lf 1053965465221333003) (lf 12416589989) (lf 12416589989)) (node (lf 936859236700815496) (lf 116561923440716) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196226605860028488) (lf 9150666053121420951658) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3288473613) (lf 1116978478823964700) (lf 7453232291282698944544) (lf 3288473613)) (node (lf 16040452267) (lf 7379562406379015110684) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418185) (lf 9150639005135377612858) (lf 62127843418185) (lf 62127843418185)) (node (lf 16174940336) (lf 7453205256490795139080) (lf 16174940336) (lf 16174940336))) (node (node (lf 172041) (lf 15436177510) (lf 8781415882289246978086) (lf 172041)) (node (lf 105015911276699) (lf 136350985551916) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120868937) (lf 8265096220299510841420) (lf 8120868937) (lf 8120868937)) (node (lf 3383707) (lf 7453160222693544607756) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293661) (lf 1008918476045942860) (lf 936856486981271620) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 8265096207105371308084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321377) (lf 1035951066443415638) (lf 15101321377) (lf 15101321377)) (node (lf 3506491) (lf 7010438369321756573716) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286731) (lf 3260743) (lf 7305631310497920057364) (lf 286731)) (node (lf 3422904355) (lf 1035944471856726100) (lf 8191264200311683235902) (lf 3422904355)) (node (lf 8412670172896167501956) (lf 8486511179185817124916) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731139018789) (lf 8412724223781565628506) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 3408249) (lf 7453367393773962166294) (lf 1663115)) (node (lf 102816082649251) (lf 1117019159478976523) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 15704342614) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856897103) (lf 114361558278224) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1543675923) (lf 12080734260) (lf 855771897110446112) (lf 1543675923)) (node (lf 11879686289) (lf 8855392004271011168284) (lf 11879686289) (lf 11879686289)) (node (lf 123709085524113) (lf 9150620994035402981440) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 891813890416492552) (lf 958565) (lf 958565))) (node (node (lf 18143888236565) (lf 1035930175722176523) (lf 7674755353052736733222) (lf 18143888236565)) (node (lf 140200551866527) (lf 1144008871808516140) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245001371) (lf 9150621000632472748108) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 7231844329804901122060) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597579) (lf 3473749) (lf 909828289731313684) (lf 1597579)) (node (lf 12148056227) (lf 125351037157387) (lf 8781587036667273412678) (lf 12148056227)) (node (lf 1035937878814244998) (lf 9372062981116543303732) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798886) (lf 9372063002007264231514) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7527046286980976582794) (lf 3408255) (lf 7010483408616565243930) (lf 7527046286980976582794)) (node (lf 1351104630041640972) (lf 8264916049926136627228) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14027432077) (lf 126459138850916) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735727) (lf 828743704423596040) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5704491029) (lf 1053941278180196404) (lf 8781650066171335786528) (lf 5704491029)) (node (lf 12550824099) (lf 9371954881531346681884) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 981894675970048072) (lf 14698569923) (lf 14698569923)) (node (lf 2040054) (lf 8781541966586139164680) (lf 2040054) (lf 2040054))) (node (node (lf 10805813389) (lf 1026926274868150283) (lf 7453340383171314171946) (lf 10805813389)) (node (lf 106115288670369) (lf 119858847760436) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690034767) (lf 8412724220483030745172) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 8191120057635816423436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 8781587009179482718228) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1053962166686400523) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047028805) (lf 139650862661696) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498697) (lf 9150621013826612281444) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 954848892238331932) (lf 101165405372442) (lf 1433739)) (node (lf 3154468903) (lf 116558702215196) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 9150485882748046737466) (lf 14966989007) (lf 14966989007)) (node (lf 62129856913457) (lf 6125012661583527231496) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 86871553228934) (lf 1106006) (lf 855774096133701668) (lf 86871553228934)) (node (lf 12953526453) (lf 8633886968994110799916) (lf 12953526453) (lf 12953526453)) (node (lf 5839167561) (lf 8855464086054305038408) (lf 5839167561) (lf 5839167561)) (node (lf 140204243271902) (lf 7231790286609372577804) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966595743) (lf 1026930672914726923) (lf 7453376415266868084784) (lf 14966595743)) (node (lf 14161633475) (lf 9150485879449511854132) (lf 14161633475) (lf 14161633475)) (node (lf 1008928926708908190) (lf 9150639019429028773972) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 8191246158425383026700) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3457387) (lf 7453232285785140805654) (lf 1368199)) (node (lf 101166882275492) (lf 1117015861950873696) (lf 101166882275492) (lf 101166882275492)) (node (lf 1663051) (lf 126457528238156) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098538) (lf 747672312786239496) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5435957257) (lf 11543863340) (lf 7453250305681208459296) (lf 5435957257)) (node (lf 1450033) (lf 8855301932278463594524) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487368) (lf 900825484362317888) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 958515) (lf 7305649318299359805448) (lf 958515) (lf 958515))) (node (node (lf 85231410240267290920763402) (lf 16107044875) (lf 882806693175001126) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 9150449846254446313516) (lf 104466155454618) (lf 104466155454618)) (node (lf 794697) (lf 9150539935839179931724) (lf 794697) (lf 794697)) (node (lf 3293449) (lf 6051225687487578062860) (lf 3293449) (lf 3293449))) (node (node (lf 106113677910173) (lf 1053954470104891403) (lf 1071965575314260038) (lf 106113677910173)) (node (lf 117111478853827) (lf 8855392017465150701620) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859683) (lf 1144037459110920278) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 6051225691885624573972) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 8781370836397368541204) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1080980467862077524) (lf 8781650082664010203198) (lf 12013854883)) (node (lf 56630687899719) (lf 9371954894725486215220) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604255219358924836) (lf 9150593986731289870426) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 80999653353768227677749252) (lf 3539321) (lf 8781541974282720559126) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 1080992562758418538) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104516) (lf 123159932829786) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826438291503) (lf 1071971068376105040) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403094675) (lf 900818890849321012) (lf 882793494874718240) (lf 10403094675)) (node (lf 12953460881) (lf 1053928081825906716) (lf 12953460881) (lf 12953460881)) (node (lf 8265082710607389065360) (lf 9372062987713613070400) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523817079) (lf 101164197412872) (lf 8523817079) (lf 8523817079))) (node (node (lf 10477894764999764770828) (lf 1116994971498381370) (lf 936839988938145830) (lf 10477894764999764770828)) (node (lf 9371810785588751483038) (lf 9150593961442522431532) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1794261) (lf 981901273039814740) (lf 1794261) (lf 1794261)) (node (lf 3277083) (lf 720652913172807692) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7453340371076686266388) (lf 7158066364012550996100)) (node (lf 12148121765) (lf 128649974693899) (lf 8781587038866296668234) (lf 12148121765)) (node (lf 4899528773) (lf 119859250413626) (lf 4899528773) (lf 4899528773)) (node (lf 135805726941383) (lf 9150612004428334268512) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647185) (lf 3539327) (lf 720660609754202138) (lf 647185)) (node (lf 95119232770189) (lf 98966515908636) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465227) (lf 139653278580836) (lf 5436465227) (lf 5436465227)) (node (lf 140203773485263) (lf 7453151213295266594824) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117108525670547) (lf 12483387450) (lf 7453232293481722200100) (lf 117108525670547)) (node (lf 1387172460461703204) (lf 9150611967044938924060) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5704933397) (lf 1117002666804428872) (lf 5704933397) (lf 5704933397)) (node (lf 2039992) (lf 8781559980984648679432) (lf 2039992) (lf 2039992))) (node (node (lf 2214846491) (lf 1053947875249963072) (lf 7453376411968333201450) (lf 2214846491)) (node (lf 106115221553312) (lf 131953475846196) (lf 106115221553312) (lf 106115221553312)) (node (lf 69825498701855) (lf 9150593983432754987092) (lf 69825498701855) (lf 69825498701855)) (node (lf 3309863) (lf 792710507210866700) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3457381) (lf 5903651740395191353366) (lf 10000375941)) (node (lf 15503581351) (lf 1117012562409111563) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 119860189937736) (lf 5436416009) (lf 5436416009)) (node (lf 66528037642341) (lf 9371999957110039068772) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695879) (lf 981870490002604060) (lf 882790196339834906) (lf 1695879)) (node (lf 7449468967) (lf 125354795368476) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 1053944574500323386) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138928) (lf 693629116385280008) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214780949) (lf 14630871130) (lf 7674755351953225105444) (lf 2214780949)) (node (lf 136352328261812) (lf 109962706092076) (lf 136352328261812) (lf 136352328261812)) (node (lf 8120967255) (lf 8855473093253559795784) (lf 8120967255) (lf 8120967255)) (node (lf 3187075) (lf 8191020978444014092300) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 1080973870792310856) (lf 8191264192615101841456) (lf 12819095703)) (node (lf 42336097181763) (lf 8412634130898297126964) (lf 42336097181763) (lf 42336097181763)) (node (lf 1144036915530023070) (lf 9372062998708729348180) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326257) (lf 8191264172823892541452) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 7305703369191469744150) (lf 9740205138888510980100)) (node (lf 101166882259080) (lf 1035953267949748324) (lf 101166882259080) (lf 101166882259080)) (node (lf 99739700883462732043010058) (lf 119860995244116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 891789699885613068) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 9731940489) (lf 954857688062918700) (lf 7453277327278972731424) (lf 9731940489)) (node (lf 62125695672337) (lf 8412616103305648078876) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553901350691461164236816) (lf 9150503900445091135552) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 811091) (lf 7010510420318724866056) (lf 811091) (lf 811091))) (node (node (lf 102815008792731) (lf 17046790270) (lf 999900283486847014) (lf 102815008792731)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1117004865827684428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 7010456379322219577356) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454621) (lf 1117004867103031372) (lf 1071967774337515594) (lf 123708011454621)) (node (lf 125907840344261) (lf 1008905279020646452) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181492323) (lf 1117018059967332438) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 828747003763834900) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 7453232284685629177876) (lf 1335429)) (node (lf 8338730055520019054755) (lf 1117009263874179083) (lf 909834883848290372) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 9150611980239078457396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909249589412) (lf 9150612001129799385178) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 95117487743109) (lf 3391869) (lf 8781559988681230073878) (lf 95117487743109)) (node (lf 8633913991695749628042) (lf 1144046255204073483) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082885) (lf 136354072559706) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192090855) (lf 6124949611188743929864) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12013723795) (lf 981883680853491723) (lf 7674755349754201849888) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 8634058096983858167836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8855446076609772716176) (lf 8043735289215570313288) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523800663) (lf 7453367386077380771848) (lf 8523800663) (lf 8523800663))) (node (node (lf 1279039888305586188) (lf 918839886428602432) (lf 1071947978162110502) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 9150620983040286703660) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843405) (lf 1053958868151484500) (lf 1843405) (lf 1843405)) (node (lf 3440925) (lf 738667311682322444) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 8191237155624174780436) (lf 2483101701)) (node (lf 15369412773) (lf 136348770959446) (lf 8781650092559614853200) (lf 15369412773)) (node (lf 57729796874311) (lf 136351925076026) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846534) (lf 9371981940512506298464) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 10469212171) (lf 7010510430214329516058) (lf 647215)) (node (lf 96768634470540) (lf 8633886960198017777692) (lf 96768634470540) (lf 96768634470540)) (node (lf 5302214727) (lf 139653412798566) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762366017742) (lf 6124994647185017716744) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136283269) (lf 13422362631) (lf 765702103586127908) (lf 117110136283269)) (node (lf 101716973740197) (lf 9371981903129110954012) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 9150566955237920948296) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438225983) (lf 5682263784414951669772) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112411) (lf 1144019866924613643) (lf 909820590197129258) (lf 4228112411)) (node (lf 5033746499) (lf 8633913994989921583156) (lf 5033746499) (lf 5033746499)) (node (lf 105784551419033653416149022) (lf 8855464092651374805076) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 101164465848332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 828750302432985110) (lf 13221666949)) (node (lf 11208532105) (lf 1026943869671735392) (lf 11208532105) (lf 11208532105)) (node (lf 110514274869385) (lf 128656283091016) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044900) (lf 9150639029324633423974) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 7600842271574581133446) (lf 1035913685531148316) (lf 7453223284083444187168) (lf 7600842271574581133446)) (node (lf 12819243183) (lf 136349911810076) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 8486529196882861523002) (lf 1712209) (lf 1712209)) (node (lf 16175186128) (lf 828750301493461000) (lf 16175186128) (lf 16175186128))) (node (node (lf 270359) (lf 15301927012) (lf 1071946878650482724) (lf 270359)) (node (lf 1414164371814629402) (lf 119858310889516) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 991319) (lf 9371999941716876279880) (lf 991319) (lf 991319)) (node (lf 3318163) (lf 5903633720499123699724) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 954875280517398604) (lf 999895881279586352) (lf 1318945)) (node (lf 55530505183301) (lf 9150503893848021368884) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332689952801) (lf 1053962166686400598) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 1071933684510949388) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1138699) (lf 3441009) (lf 8781442895090918227990) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1117018060974129252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314800843) (lf 128657088397396) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139946) (lf 855771897982861344) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10805715081) (lf 1008900883859898412) (lf 855785095008075808) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 8412634117704157593628) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595529) (lf 9150539929242110165056) (lf 132505178595529) (lf 132505178595529)) (node (lf 2023651) (lf 8191102041038283653128) (lf 2023651) (lf 2023651))) (node (node (lf 120407194820755) (lf 954865381221548043) (lf 7453340380972290916390) (lf 120407194820755)) (node (lf 96114251527134608856825886) (lf 8486457131592242069548) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1558297154224209946) (lf 8634085144969901506636) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 8191048000041778364428) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453079196) (lf 116557561380948) (lf 130854232637544) (lf 1008911880453079196)) (node (lf 125908377247941) (lf 1116991671688151092) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 1117019159478976598) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 693635713455046676) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 6493974571253223391252) (lf 286725)) (node (lf 2617548835) (lf 1026937269984591883) (lf 891817186803892286) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 9150566944242804670516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442787) (lf 1117024657037197398) (lf 15772442787) (lf 15772442787))) (node (node (lf 1155211) (lf 3473779) (lf 7305766419586253045782) (lf 1155211)) (node (lf 102815948431523) (lf 1080990361923141643) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634058123378647646346) (lf 15033172054) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856929895) (lf 101166210785318) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14027202705) (lf 1116987274648551468) (lf 7453340377673756033056) (lf 14027202705)) (node (lf 16174686383) (lf 8043735265026314502172) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353741) (lf 9150593972437638709312) (lf 132506252353741) (lf 132506252353741)) (node (lf 1728691) (lf 7305703361494888349704) (lf 1728691) (lf 1728691))) (node (node (lf 8043618171440365453450) (lf 1008908580441292858) (lf 7453376409769309945894) (lf 8043618171440365453450)) (node (lf 140200686117039) (lf 1026915279752052780) (lf 140200686117039) (lf 140200686117039)) (node (lf 14698504347) (lf 9150611993433217990732) (lf 14698504347) (lf 14698504347)) (node (lf 3326223) (lf 6493974566855176880140) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3293521) (lf 7453277320681902964756) (lf 1597575)) (node (lf 10773348923200854310916) (lf 123154362794070) (lf 909835983359918150) (lf 10773348923200854310916)) (node (lf 127007486189767) (lf 9150639001836842729524) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 9371999951612480929882) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 6346382602072256233604) (lf 3539325) (lf 6272613645666841002010) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 7084324429206577840156) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 131956428636256) (lf 13758980237) (lf 13758980237)) (node (lf 132507192058063) (lf 5534689829625983565832) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004465171) (lf 1026919680415924276) (lf 936836690403262496) (lf 29139004465171)) (node (lf 12550840499) (lf 8634085118581622439964) (lf 12550840499) (lf 12550840499)) (node (lf 14698586323) (lf 8855392028460266979400) (lf 14698586323) (lf 14698586323)) (node (lf 139654621749478) (lf 7674737322161552801800) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 10537361549) (lf 981890277923356683) (lf 909828291207708714) (lf 10537361549)) (node (lf 106115691389105) (lf 109963242962996) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008926177527169180) (lf 8486484175180238897236) (lf 1008926177527169180) (lf 1008926177527169180)) (node (lf 3211553) (lf 7231889365801174908940) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 909808495569223700) (lf 2483200005)) (node (lf 125906229436549) (lf 1026940571136852058) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436416069) (lf 126456722931776) (lf 5436416069) (lf 5436416069)) (node (lf 9076870067985174806694) (lf 9372026976508780085344) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 900805696709787676) (lf 765696606027989018) (lf 1433745)) (node (lf 3288719399) (lf 105563585773596) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 139654620758136) (lf 7449862223) (lf 7449862223)) (node (lf 9372022478413690945710) (lf 7453160220494521352200) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957683957892) (lf 13691347020) (lf 101166076461092) (lf 7822230220957683957892)) (node (lf 101167217918100) (lf 9372026939125384740892) (lf 101167217918100) (lf 101167217918100)) (node (lf 5839052823) (lf 9371954905720602493000) (lf 5839052823) (lf 5839052823)) (node (lf 140204310388927) (lf 6493920523659648335884) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829787) (lf 1008916276754251848) (lf 7453340386469849055280) (lf 10805829787)) (node (lf 13624729795) (lf 8043681235024925491252) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862815) (lf 9150621005030519259220) (lf 140202833862815) (lf 140202833862815)) (node (lf 3457325) (lf 7305793435686459179020) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3359083) (lf 7453223278585886048278) (lf 581639)) (node (lf 11879620745) (lf 1053965467436007520) (lf 11879620745) (lf 11879620745)) (node (lf 110514207752328) (lf 13690912844) (lf 110514207752328) (lf 110514207752328)) (node (lf 1925227) (lf 9372026982006338224234) (lf 1925227) (lf 1925227))) (node (node (lf 5435957261) (lf 1144000075715018763) (lf 747685506053357600) (lf 5435957261)) (node (lf 12819226791) (lf 864776896133988380) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192781) (lf 9371999934020294885434) (lf 62128917192781) (lf 62128917192781)) (node (lf 974965) (lf 8191075019440519381000) (lf 974965) (lf 974965))) (node (node (lf 270345) (lf 15704612970) (lf 828759099599880230) (lf 270345)) (node (lf 105015911211163) (lf 139649520484396) (lf 105015911211163) (lf 105015911211163)) (node (lf 696393) (lf 8412670172889455689804) (lf 696393) (lf 696393)) (node (lf 3178761) (lf 8191029985643268849676) (lf 3178761) (lf 3178761))) (node (node (lf 4362346513) (lf 1026932874555457612) (lf 909835988728627270) (lf 4362346513)) (node (lf 97926681079912863791333380) (lf 8412670159695316156468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025113761) (lf 1053965465221333078) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 7453160227091591118868) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3293511) (lf 7453205263087864905748) (lf 548875)) (node (lf 11208532131) (lf 1053958868151468039) (lf 909831585313407038) (lf 11208532131)) (node (lf 43435608825923) (lf 8634085131775761973300) (lf 43435608825923) (lf 43435608825923)) (node (lf 13134604255219359170628) (lf 8486511200076538052698) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1155085) (lf 3424633) (lf 7453376400973216923670) (lf 1155085)) (node (lf 129204361715875) (lf 1117019160754192486) (lf 129204361715875) (lf 129204361715875)) (node (lf 44535388921869) (lf 16107044950) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826572574767) (lf 1071961172771455038) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812111379) (lf 837768496066019380) (lf 7305793446681575456800) (lf 1812111379)) (node (lf 16174686381) (lf 9150539909450900865052) (lf 16174686381) (lf 16174686381)) (node (lf 132505178546321) (lf 9150639008433912496192) (lf 132505178546321) (lf 132505178546321)) (node (lf 958549) (lf 909828288926007304) (lf 958549) (lf 958549))) (node (node (lf 18143888236557) (lf 1035930178205564986) (lf 8191264187117543702566) (lf 18143888236557)) (node (lf 864796144299262110) (lf 9150566939844758159404) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 120410684874907) (lf 9150639015030982262860) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162395) (lf 7305631306099873546252) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335443) (lf 3490133) (lf 936849887495585812) (lf 1335443)) (node (lf 15369281699) (lf 125353654517846) (lf 999907975907491910) (lf 15369281699)) (node (lf 1035941177416278150) (lf 109963645616186) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 8486529217773582450784) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980775231620) (lf 3441023) (lf 7305631313796454940698) (lf 7527046286980775231620)) (node (lf 1351106279510409228) (lf 8412490002516081475612) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13758931085) (lf 128658162139236) (lf 13758931085) (lf 13758931085)) (node (lf 140203773485287) (lf 7010429355525432049672) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5704687637) (lf 1080962875944468532) (lf 1071944679627227168) (lf 5704687637)) (node (lf 12550824083) (lf 8486529180390187106332) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1008916274136924232) (lf 14698569875) (lf 14698569875)) (node (lf 16712122552) (lf 7674755336560062316552) (lf 16712122552) (lf 16712122552))) (node (node (lf 10537312397) (lf 1026926277485690944) (lf 855777394668585002) (lf 10537312397)) (node (lf 106115624272048) (lf 123157382692916) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825498701915) (lf 8486511196778003169364) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 765688909446594572) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3375461) (lf 999880488116797460) (lf 10000343173)) (node (lf 1324114368157466630) (lf 1053962168901124186) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 4899512329) (lf 112163608428616) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642343) (lf 9371981942711529554020) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695883) (lf 85767678558219) (lf 7305766421785276301338) (lf 1695883)) (node (lf 4228243499) (lf 10469687324) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 9150503897146556252218) (lf 16040730831) (lf 16040730831)) (node (lf 62129856716849) (lf 7231817306008113594376) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86871553228934) (lf 704523) (lf 7305793448880598712356) (lf 86871553228934)) (node (lf 136902151184565) (lf 9150395803058917769260) (lf 136902151184565) (lf 136902151184565)) (node (lf 8120885333) (lf 9150611991234194735176) (lf 8120885333) (lf 8120885333)) (node (lf 140204243271870) (lf 7305577262904345001996) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671579287) (lf 1035937874518523976) (lf 8191246178216592326704) (lf 10671579287)) (node (lf 15235375299) (lf 9371846808334429126708) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465621479582) (lf 9371999948313946046548) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211569) (lf 891789699013197836) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3506539) (lf 8191102048734865047574) (lf 1630343)) (node (lf 96768164659336) (lf 1117015862219309152) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829174317131) (lf 128656551526476) (lf 58829174317131) (lf 58829174317131)) (node (lf 1630363545428901930) (lf 909801899371872264) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288604689) (lf 837764098019508268) (lf 8191120068630932701216) (lf 3288604689)) (node (lf 62126769446959) (lf 9150449837458353291292) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553310987325458780586000) (lf 8043681241621995257920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 7453223270889304653832) (lf 974947) (lf 974947))) (node (node (lf 85232590831888008332066826) (lf 16107266160) (lf 891813892429758502) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 8486403088396713525292) (lf 104466155389082) (lf 104466155389082)) (node (lf 991329) (lf 9371900864724097204300) (lf 991329) (lf 991329)) (node (lf 3326217) (lf 6125012663782550487052) (lf 3326217) (lf 3326217))) (node (node (lf 123705863954589) (lf 1053954472319729740) (lf 936859785516154954) (lf 123705863954589)) (node (lf 125907571876035) (lf 9150539922645040398388) (lf 125907571876035) (lf 125907571876035)) (node (lf 6913040483) (lf 1035953265466703958) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 6125012668180596998164) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 828752501322055700) (lf 1106053)) (node (lf 15235080355) (lf 1080980466318344203) (lf 1071961172301643838) (lf 15235080355)) (node (lf 47834057990211) (lf 8486529193584326639668) (lf 47834057990211) (lf 47834057990211)) (node (lf 125909316706469) (lf 9371954915616207143002) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3187075) (lf 7674755344256643710998) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 1117021359777448042) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495239061920104460) (lf 125358956118106) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 110620845065368920025317422) (lf 5460866824533992112136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013707411) (lf 918833289358835764) (lf 7453376406470775062560) (lf 12013707411)) (node (lf 16174817457) (lf 1116978477548617756) (lf 16174817457) (lf 16174817457)) (node (lf 8855378520966094717072) (lf 7822338331533634011208) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147495) (lf 7305766411889671651336) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279039888305635348) (lf 1144016568389681163) (lf 8781587019075087368230) (lf 1279039888305635348)) (node (lf 1144019871287591070) (lf 9371954890327439704108) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1794253) (lf 1008922871206690900) (lf 1794253) (lf 1794253)) (node (lf 3293467) (lf 7231862344203410636812) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3440987) (lf 7305793440084505690132) (lf 1089541)) (node (lf 11611185285) (lf 131950724382806) (lf 8781650089261079969866) (lf 11611185285)) (node (lf 57729259987013) (lf 123157785346106) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726941351) (lf 9371972933313251541088) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 90119) (lf 774704907143184412) (lf 7305649328194964455450) (lf 90119)) (node (lf 97318390243469) (lf 7527082315773431414812) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 128658296356966) (lf 5436465223) (lf 5436465223)) (node (lf 140203773485231) (lf 666607518621007880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 117110136283283) (lf 12886007872) (lf 7010528450110397169700) (lf 117110136283283)) (node (lf 1387172460461703188) (lf 9371972895929856196636) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5704818709) (lf 1144024264971305032) (lf 5704818709) (lf 5704818709)) (node (lf 3113076) (lf 936823496263729160) (lf 3113076) (lf 3113076))) (node (node (lf 4228128799) (lf 1116998269764829248) (lf 8781541985277836836906) (lf 4228128799)) (node (lf 1597507) (lf 136351522422836) (lf 1597507) (lf 1597507)) (node (lf 52232909938767) (lf 9371954912317672259668) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 882806691430170636) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 7453178242589612261398) (lf 11074117765)) (node (lf 1035923583015338118) (lf 1117012563684425818) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 123158724870216) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 9150666049822886068324) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1433759) (lf 1008892087766876188) (lf 7453376403172240179226) (lf 1433759)) (node (lf 7449600047) (lf 126454307012636) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1116994970223034426) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792661942320) (lf 6125039683181291503624) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1543675913) (lf 15033491552) (lf 8191264186018032074788) (lf 1543675913)) (node (lf 1531963) (lf 112161729380396) (lf 1531963) (lf 1531963)) (node (lf 794711) (lf 9371981927318366765128) (lf 794711) (lf 794711)) (node (lf 3195139) (lf 666609717644263436) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 1117002667811340360) (lf 909823888732012592) (lf 14966579351)) (node (lf 46734412128323) (lf 8486421107193269551156) (lf 46734412128323) (lf 46734412128323)) (node (lf 1843297) (lf 1008926169741606998) (lf 1843297) (lf 1843297)) (node (lf 3375413) (lf 909804097522712588) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490004101) (lf 3285391) (lf 7453277321781414592534) (lf 13490004101)) (node (lf 1400875) (lf 1053967664244621323) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 123159530176596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 909804098395127820) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10805715085) (lf 954857684640038923) (lf 7674638256163890004000) (lf 10805715085)) (node (lf 62126769446929) (lf 9150485866255372320796) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858317001) (lf 954868679890862144) (lf 114912858317001) (lf 114912858317001)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 102814874558611) (lf 864793392365174842) (lf 101166210678822) (lf 102814874558611)) (node (lf 69823350956091) (lf 954857684774584364) (lf 69823350956091) (lf 69823350956091)) (node (lf 50033349713947) (lf 1144026463994560588) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260685) (lf 7231817308207136849932) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454609) (lf 1144026463994478603) (lf 114361558171728) (lf 123708011454609)) (node (lf 125908377215173) (lf 1026919677798563892) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504023779) (lf 1144039658134208598) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 7010456383720266088468) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 828755799856988180) (lf 1597573)) (node (lf 1351717) (lf 1117009265149542484) (lf 936856481612562500) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 9371972909123995729972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 125909249589412) (lf 9371972930014716657754) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 95118293082253) (lf 3416479) (lf 999881587628425238) (lf 95118293082253)) (node (lf 1417261) (lf 1144046256076603504) (lf 1417261) (lf 1417261)) (node (lf 14027432139) (lf 139652607492186) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735787) (lf 6493884492663606050824) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013756563) (lf 981883684142137396) (lf 8191264183819008819232) (lf 12013756563)) (node (lf 1466419) (lf 8855419025868775440412) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8265096218100487585864) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 7674728314962298044424) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 954868683179196480) (lf 7010555475006696325162) (lf 88521223397525)) (node (lf 175926223028272) (lf 9150638997438796218412) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843357) (lf 1080980466318360660) (lf 1843357) (lf 1843357)) (node (lf 3473693) (lf 828753600296828940) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3211615) (lf 882786897804951572) (lf 4630585349)) (node (lf 15369281669) (lf 139646433148939) (lf 1071971067906293840) (lf 15369281669)) (node (lf 44535120453641) (lf 109964048269376) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365720846502) (lf 8855491120846208843872) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 10470121500) (lf 7453232287984164061210) (lf 81605370723245044590002182)) (node (lf 95119165653132) (lf 8855247889082935050268) (lf 95119165653132) (lf 95119165653132)) (node (lf 6375989323) (lf 136355146301546) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762366017710) (lf 6493929528659879837704) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 810733704834072708) (lf 13422878792) (lf 7305703376888051138596) (lf 810733704834072708)) (node (lf 101716973740181) (lf 8855491083462813499420) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295802005) (lf 9371927884122838220872) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563640414) (lf 5903624713299868942348) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596059) (lf 954873081225707592) (lf 8781559999676346351658) (lf 6375596059)) (node (lf 13356277955) (lf 9150422829054728552500) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424664121374) (lf 9150611997831264501844) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 7305766414088694906892) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 7010483406417541988374) (lf 13221798021)) (node (lf 12416589991) (lf 1035951066443415563) (lf 12416589991) (lf 12416589991)) (node (lf 114912455614601) (lf 131954818023496) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 9150666050922397696102) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1187857) (lf 1053928084040663068) (lf 8191093047033168429088) (lf 1187857)) (node (lf 16040468655) (lf 139648446742556) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434573) (lf 8855464078357723643962) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175186096) (lf 7010483398720960593928) (lf 16175186096) (lf 16175186096))) (node (node (lf 188425) (lf 15301640203) (lf 828755801064947750) (lf 188425)) (node (lf 1414164371814563866) (lf 123156845821996) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510256201) (lf 9150666034429723279432) (lf 6510256201) (lf 6510256201)) (node (lf 3416479) (lf 6272568601973985820684) (lf 3416479) (lf 3416479))) (node (node (lf 4362346527) (lf 981896874993221643) (lf 909831590682116158) (lf 4362346527)) (node (lf 55531042054213) (lf 9371864822732938641460) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510223393) (lf 1080983764853276758) (lf 6510223393) (lf 6510223393)) (node (lf 3506485) (lf 5682272796012252938260) (lf 3506485) (lf 3506485)))) (node (node (node (lf 106507) (lf 3457393) (lf 855785094336987158) (lf 106507)) (node (lf 90068884532267570048622602) (lf 1117018061242564708) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314768067) (lf 131955623329876) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857655943338) (lf 909815093511405600) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879456905) (lf 1035922479140667403) (lf 891813892027105312) (lf 11879456905)) (node (lf 11216124835161333661712) (lf 8486421093999130017820) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 132506252353743) (lf 1116998268757917760) (lf 132506252353743) (lf 132506252353743)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 954865384912748602) (lf 8191210143922015158310) (lf 120409073901723)) (node (lf 11732696719070832476190) (lf 8634031084182186917932) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1558295504352788506) (lf 9150593979034708475980) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 8781343810401557757964) (lf 3211535) (lf 3211535))) (node (node (lf 8265006124671624773776) (lf 981901273039798283) (lf 7453367415764194721854) (lf 8265006124671624773776)) (node (lf 125907840311429) (lf 1144013269855027252) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772475619) (lf 1144040757645852758) (lf 15772475619) (lf 15772475619)) (node (lf 3547567) (lf 8781343814799604269076) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p33486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c269848280a4bb022c92e526d80a649b29e2c2e50d8d15de2bb8882a7870a9c07292f6a783019412653bf81e612e405f53bd84d20ae23c1c783017d4eee08384cb01b94ee608393b7899a0372986d30d01314ed6103824aa7670c1c06e53b18d9e13c29d7c8070ecd4eb60c581f8a7570a7c17c53a9817e20543bf53a7859a4be29d2c809102b226440a4485811a12129d1c061017e1df444b876700ea001c97e53a1862603729cfc10303f54e761d681f8891302342445399837a02049cc539b899a17529ccc111261d4e4e9c98488a72f00e404c5395904213c29c9c02701b94c1698280be8f0f1e1c05f5391817e1df444b876700e94e3e2ee9278a71b1df405f52fda5fa09329c2d385017d4e2e1ac837aa7134ce43e85387873a0bf29c2c7830fdb21dc3f65383908a1f029c0c11326f94dfe16f86c6a6fb01ac0eb814ea6ef06f40409376a6f72224401537982264d0a408c7f110214dde1bd816d0fde21143cb530da61a02fa9bac77f017d49e605f84f324f21df29b9c2df0db94dc61f7823284f70d6413d536f8a4a16ac2bd536d810609ea9acc70b26b14dae1bb839ea6d302fc2d681eaa6cf21dc3df536590521fc43bd5363812a4d863e088450ef14d7e04380f9056e4cc29aec12b025e2c2a9adc72b113b1cdc446889f11394d6638a872aa6af22b441ac89f1069223e448888ea6ab1e1405f535386420cda956c0fb0dc91ee63dc92ad05f14d46105932da65a4be29a7c321066b1c4419a534d8e3a16c43a1534b8c9649629a4c3b525e703dc9795347899e03729a2c0f50eb94d0e03581d502994d061d480fd03f14cfe13e9309817e4c243dd533d912e1ee299dc8890f614ce6444876aa61f018c05f930f02951f8e45587e2a62b03641cc52f58f764c5417d52a5809e4a923b9c8990ee5497e97a82fa91071bec39b925f11054cde44d8742a5cb1c2c9725335a49e213a999d29d0c214cc602b80a6a65f020c032820b26424cb613e87af265722643dd532980ca4c82993c0bf012e4c363be88970ee11d76043804d014d1d563d687b50eaa1d743b3880f26191e063c080bea61b4c3403a53259112202a991c7b5108a203a990c20b04994c7e0ea931d80d6054a98dc1a903f14c6606e8029029d4c5e04a82f90ee64c5644c87cea627023426480dca62322243c4530f8f1222243c047d38eba1f4a986c00908394bce04381a925e54c2e43b87948f2322643c84807912e201a984c8990efd4c169828784830b02240c25307822605323c5c78b10ee1eca97dc08b25f54c1612593038eba1ed2980c5f10cd61d963b28866a5ff22b4434c89f10d14bf63da80bf0eba1e1297dc2e3053106260448188a5f3082c12541898236062297bc2f925eb02fc3e688970ef94bce02a80a6a5e3031c1cc487f8daa1d8e3b1887ea5df1c6c976c89b0e81222e044818887271c5444543918726035c1c852eb8d4a1d3a970d2e10fc5425610a82170e1141ae84a906b0c4e424a974c72125cf0d4c39752e591362122454c16b032d212638a87428fb3227c3ec45e18e6e1784424889c913722a43b2c7651057226c39b476190561d84450c8a10e6d212644f8848a5c707941d052e191561f5a94dc3370fb71cdc94d87daa5bf079496ec3a125b71fd43afc75f113a1cda96cc4dd0db9221644286faa5af1e7496ac891105520ce41988ab0f354b4e390874ea5a304141da52cf907621343f252cd915620ca965c36d06de0cb414b52c98f3a4b1e44887daa58b0c6c18480dca58700bc0188608a583086c1728296a57f0b8c14a42f785ee079c1d252bd85c20a5a28ec6fd0e59144e28980c90a394aee00d803108094ae61b68371011608441718296a56f0e141b652b38b364aca95ac59d256707f40fd81cb075d4ac61a08117027d49ee25b86d124f549de1e39276a55f023426883c70911362e1a683449b0b044c09f4d839b06361432486551b1936166c8864b1b15360e6c38d850c9e360a953d2a71e6e110479352ad912e1f32955c0c501921732399d2970e654aa606480d903f54a9e229843b1e5510a60378428a54b01a407e807aa54721dc3c552a1864e0d1294fc70d0c2a4a7639b885325372244450529980de134421452978e42172a94ac06f0e5a1c8c218529381fa07240fc52918dba1b9416f928f89b60372946c1190a614a2e2669289839a173293dc009000210f420d927b09e14a1e3918732a50b16bc2f0528381fa07240fd528186860522101c113028107f610180c503f949fe3908730a4fb13bc93dc80724f3225c4105277811a13442405275847a1882939c1cd0bca07ea935c08d078249aa2e7c4cb00de116c1df842a8b97173c06c85caa4cf132c9335271839a179c26685d0a4df01a4265845f085549b6034810108c201ea935c49d09921202934c4cb08be10a2933c45f0a35499639b839f113a227c3fa4233848e08cc01a526388e615e4930c7371066497e455889aa4bb0b9414c525b84260a5292cc70b0e56184492bc88d10a3227c42852558552494e39b87c71102228a928c4730afd13ee27d850d01b9222e39587411116493e45588a8a49b04840c1524ba49636cc2a78de8a49715542b08d9ea49314a42958034a42b0bcc36c517fa42a4814315917ea48f084c1708256a48b16ac2928578a487490c629856b190d490e2aa855918ad) (ReplayFast.packedGroup 6 0x44ec15393168ebb3eac860808100ca01ac3ae8113029a03140eb807b04d246ec89d841927851d767d59021008243b4860818f01de020498b82a704d244ea126d0ed073a43040de82c9234e013407a90ed01de4304040806500d601ec134824d022605340eb91bb05f2062c20c80bf0efa225c3d285db03d5106625c84c32372117c8da42f981ea0ae43ae424d809a01ac134913b040e46f407a807b010e43b407790c1010240840878047049a0a7c3ae85a50155093603282f925ee1f4444487590f561ec400a8227049a106430691b508ba46ca2d6c0650f7a4f443dd41718592020c105879502e216b47bd90b105461e9e13e87bb11321f3c3d345ad84160b242d68fb922020394151818f0fdd4cc61518fb8a65b042c089879324d349a40c7818d1ea149a67c88191201d16b610585ad05460a848abc2691f3516b6164808306b20a043dd88990f9e1ef444487ab0f4e3e4407287ef032216b4027900e8fdf020c1ac82810f8221143bc8793000a02523d3c2c924d116b60c58f910322403c089813f06620d0c86e8043044905c60b890cb0416020c164826921720a843f7827c82e3082c0418065059206f41ac82810f761f0444c88450efe1e9c3cb932d0f2605c40859157059201ac88080ef073a07ac0a680bf03ae16b48f851578f7622643d3877f0416020c03282c900d61fbc0a682a104d2075c86e915701de0e749b4532d81ea082c0c5875d053e1fba97cd101031a40b2934c0ef073a0be23f7c7bb11321f3c3de88890f62013407a8065059201ac03d824d0fde03cc077911d1007448422f8629222d1fbe16482f905f60e7489086290da2445c22f911c8f6b09f43dd87c1113221143e7877905f202541cd93ac8f5b0a8c1508f9a8f2b01ac0e481528f27020c0de835927b205b220bc0fd25261d749de83ae87ab0b248b190bf037a0d641ea90e5073a03bc1ac82c922e2020c134913504120a843dc828087ab020c03581c9029a00bc014801b02160474089901d07aa3e8407282a30082064413fd36304fd0f5603580fd00f60f54941859d01510f5621980fd0106062c0b687930f2a222443b88030f7e0a0413f8013000e082414f9135015609a424583470492182c1fa83e723090bc61ea82f122fa471c8d6908921a2105c0ae91068f0b0a841349148882f020420b8fc10f0a1e268a4826923bd1e16163808104160a8c13e87bb11321f3c3de88890f560394021932f05f6089c324920e882f03f41638069009a477c1348417229201ec90780f30542482c997845f0c52480a20bc04d01fa082c163806904d2452403d920f05424cbc314827d24061eec22f889924161f3c36882fa85e30bc48649169234241dc04081bd06b2044403282d304160a040b987bd0f761f044448899108a1e243f4879702964e2c1bf816d073607842dc818b21ea475407e81cd03f10bc616482f125f21fbc86090731f5602040de8111082e44ec13491a6882f03940328069040e0a9c021824b0f6a1eb442288970f0a1d6c3bc878d0f9a02fc00a809902960bec1db841709be46d493491b88fdf082c041806505921fbc7bd82a326594be61649163217e41b47d08083037a0d64031811101ca0a8c13f87bb0f822264422877f0f9e1e5c05f816d0316063c0c890e5203a03f495282f9073607e40e6918f277e130c405d18d08be461a178c2c905e2202c8609073037a4be40ae90eca5f301a407a804d00f6044403291a725f24cc43da80f3108a46e43c6845f0296151c8da5331a5f246f43d688970f9a4cc40d4815920414cc6026806901ea01ec043875d01520a7c17c82fb07361b440fe850123714be60328269276a44ea405c2c90fde082c041806525f21ec444487bd04fa0a8485c826921951fbe105808305920d6414087bd11121ec403282c925f10bc602680f500d2458c85f906d00c64cc405a80f3231a0bc43de8889101601ec936843308be46148c385470772106a178d06d02220d6404180f5059209fc3f782f103164dda945c5e725154cc68368111037a458c1ac808305924cc40c5816d0f2a21dc3df828104124f7e89a938584d245c2998c04d00d203d403d808705921d7405487ef053e1eec44c87cf05f20bec1cd839d21ca07f48c885010da246321eac3d51e324c3e0af908882e702040b943d587aa4f6a3f7c083010e0a0413f8209053e4cc489a440f881e4c3c0a585bb0f1a1fbc1bf440f8b7216dc9c2837e87ab103c1ea53dd8102062c0d4816d021e3f9a207c2d300ca103c76990c120ae020c105815b25f242c43d8815711123fec3de92f3053e09f29a8c6fd0d010f561ea935107aa103c9edcefb27af057c836443180de10c2207c2d300ca0204207835904160a043de88890f624be2207d3d720e50f568be91c721a246b478c90891f8201941638081041603ac0dd811100720a8c13e932f0f7a1eec3e086231112226442287590ed61dfc3e78779002a01d405f82fb01320f5420784e123fe480c2e7920aa6a342fc8648f7b21820194169807f05464d420b9c17327b34d9c14053d782be3c0a9eac69f0ea54d9e9b387948fdf21143f747eb85a606f41ac92f906fe1ec444487ea8f1f225c3c753d380fe0394153804301294f4644488990f561ec43e78227049a4f3e32482faa79b00c420553cb8112074c9dc53c9839205329e3c1c901b9)) (q (ReplayFast.packedGroup 6 0x2fc0a88fa10546063c9ef918580860824178c09526c209f20a8d0e5009a03d407781b500f60bc480e815122e13a2604182a10412054a0a8c0f5010e0b14041826926f244d48c8906d05420824031827d26561f3c9ba82fb02a21b440ec918d231e117c261918685e303bc8b882c504d244d48c882a10412011c13e87bd26561eac3e7822705f618348c2424d817e09347d081cb06ea3a2489a92b1203a4e141788efaa5634ac48b852b5820a07ea8c2c6d123094ace066838ea5630dd47d08e89226a4de413493da9d13039415181dd1d12020c10492a3a5ba054a94cc7fd07414a061e283c30e1149ee0df884c849b093477d80bf039649ec13f901ca4f7072c178c157263a41b2126c0bf03960bc480e824d22e1499e112925b8f561ef2126c06901ee021c0e582c504d244d48c882a10412011c126827d0f7a4cac3d587cf044e0bec30680f3230b4614936918ca49b064445547b3820a14523b6c81f110d104e032824b0f664c0c951876d26aa052c2598075002a10cc20983b7085246d213fc05504fd1fa6140932b0fd122ae0878792914f0944452d3230839103e0e2840e82a70b140a948a380fe4c3244fc06525f91d5603387548f270b3c3c947eb80ca1faa13dc08304f522661649386912f0b4c9cc489181e649ea444c5a5256922162d192b2910301bc9dd487980fe4e5a43bc2cd265d21ce02d928080eb018403a46138e1a184a0b6c08102d9092e032824a813301fc04c427d810609f20b7c08102dd107e033841e883b019c20e409580fe025223bc08508ed106e033841a8843019c210424f80ca093a128c06504a1052e031814a88eb021423a409780fe025a04dc07f01350ce63888338866f1c4419b433b8e220cea29cc70f0a710a0604182808e571c2c39546158e1a1852307c70d0c1d1846386861090db224444248539122214a3e1c89f0f851d66444875890c3222443047ab91121eaa426c8972719204e44b88728fff225c40947fd8ffe1ff23f3c7ff0fcd1f863ff87e08f971ffc3e547a38ffe1e8a425c84d109520ee426883a905f2134417481f909a207a3d0c84d0f41219e440886c903b220440e485591022152432c8ab10cd216e455885a8fe31fc443248478fe2211a414c7f1105120163f88804908b211443c4863908a218a421c87710851d5e44c87569003226440047a991321ea239bc8a70e6d221e45287368eb7228c39b46fb910e1bea00ac75b00291d663ac80148eaf1d5c00a437b86b206f4167837aa48f0b8c34f83850539483603293a6a38f1c449a950d183964d02405c08b25811f0604592bc8f77022c95f47b980b64ac23d8c10124cd12060468480815f021c05740ab810e02aa241c08d0905121e046848684af01b412b429d81160a7214ac08b05290a5e04582968533022c14c47a78116496a14dc08b053510ae037842a80f701a403d40a9810e02a2053c087014d02b604380ac829f01ac0a74789811249320c1c0890305061e0448186885b01bc216442f80de10ba3c2c7230e591dfe1e39298882f01b492342f1809a09fe0d4875c849b1b343689193231a05c6175934682a301a425980dd05d6464c25d84c5101502fe178815122fa471c86891ad058e02041058795220e03bc05f8fc10546063c13e87c1108a1de404a803900861e2478c40bf8f2a441c05f8f1902c21dac81a41538f7209f205fc04d01ea471c3ca910701de43440da91ad04160204163806500d601ec98e81d7241a02fc3bf88990f7609f43c291de817f02fc9df84c32416117c901415185e2054c0b88151219245a48d08fb3010206f4169835904160a043e088450f2e09341ea841682a30b243ca8151217e3dec86090b100fe0a8c10587a682a309fc0a887b11e050546164806b04164cb40a8427f81020b248b18efb21ca3e841ac80eb031e00e4151827e8fdf07243e3c06b260d05c61788171219245a48d08081037a0d64169820b05021f044228797029a105e87a84170ed6409a20bc081021e06340b6414d80d607240a6801b0216105a0b8c15305e205c478187950f6343b40b0876b20411df630280348ed7044c346c06b02a1104644087c682e3054c178877d00d64bdc0b88ed3216205843f78ffa82e301ac20887ef02e11046164808304160d6414087bb11321dfc3de88890f621dac3ac81bd00ca043c3c9818d1dca03ac01d80bf2642005403a84b30c460edc20884330856445a0b8c2c90106082c1ac82810f7622643f487cf0efe1ef444487b1037a01940358eb5201e03ac1ce80bf26424e1c1be84b30c461b24346873920921b1406380d702e2053297bc06b1df643940b0901d0fdf044c0a8441781ee021c3c9818b082d1df63ca82f08ebb03dc0438417815216740fd41718216006c1ac80830592021c14087930f76062c44c80a70f9e4eaa0a9c2f102e243248b491a1010206f41ac82d304160a043e088450f2e054c7d9824d07aa43d4071818f0fde0a948a0826923850f5603593c8849b0204085811302da06448134153a3420b4c040820b06b20a043dd88990efe1ef444487b1037a093487a804d01ea0194035807b2642475c31491cd08be474c07880bf097247540eb8152849b01ac0e48417029a062c085879282e30bc416483d502e2430404081bd0f2a43b4077839d049a3eac0c7877d0eba469a3bec03700a2) (ReplayFast.packedGroup 6 0x227c42691551042076427785dd23a946ee25c91bb03b247528dfc2cd0416019413e8877265645549ba81d909724752276c0f5009a475c03d843323420b3410590c900d2021c0e583a921a208040d4818b0bae4c748139077021e06ec951835722aa21dc994829f0f6e02ac414848b237613b436591f523b146ee25984bb01ba0bac8ec51558c4e18a48ec93532399106605f92c122c646e407990c101020b1c032804d01ea01a4043807b04d210cc8de913b0da24bdc14f80ab0916455487681b5260e10648df81d923754c1e4269394a37f12cc25d80dd05d646fa8aac2070da203cc16381cb075208042eb84f522aa209297bc207058e0bec3e887ab26764f0431491b508ba46cc025860d044d4b0691a90bf21b2082c079826921b642e43689306a46b01c417c4f3585d61b12452c151009a01ec79a845f114a444279ac04d016a03bc0da81510416019416280831e6a4d549c188a504f93cd60348087016a02fc0b192f6914b0a7c45242f9816a054405f923505f2031c06280f501f63cbc9bc8ec70222015407781b504160194162808326ce4d5442693830fa61e9413e8281053e0a841ab93311dde0e3c1a1839b25620bf40c586cf03d63cd42ee92c0a6cf4de47638111036a082c16284b909763cc479a874b26630e641ab837125460c9c197818b027d4896998936685f302fc0a880b5246a06bc05f8151016a48d417c922504dd4d9e9aa938304fa4cf614f81af014d4cc625984b9096e12ec7988f251e6a45660ec806f22b10be613481af05f14c8625c815d212d4c1e15092f4a5ef12cc82184b90976411482481d922b14b063a58f30a46b082c162923504fa0a8496092f6a46748cc1c752c184d24b0297bceb502aa4c7c76352c1a032055498f9066a46b0b143de933b0416092a748c7db0669229698b80a68ee31a042fc860704911d761df8430816b05441058083017e0dd405a80eb0eba4e1c3ae80b502a202fc45280c7020a03ac10582c50ee247bc7dc82a3007209f497a87bd27064ce43bc807509ca21e23b8d235039603ac10582c501060dd41d4937922461dc43b392c1054600e443c815325ea01d427283a11d224b6a960c15f1ec948d610582c525823ee41519235267a09f2960c1cb04160b141d49123246a3d440ab931d1ec948d63b3877101d60a8c01c8879012a4bd403a819109ca410a891c20b267a3f261408e8b86ae0e3a452c151041602d405f81cb0f6a1d744528fb88f6b03ac1628083054600e43da475d816a03ac0a880bf0eba4b04807910125ee031c06280fb223a4de483081110376082c03282c501063a2c14f82a121ba0d0c958818b22460a041ab8399071e0e6c7e493550fa648d417e51238f7e4cac985937502da12e425d8357223e448c3a583989d17082c03282c5010609f40a992f526560e6c36793751d160e5a97bc75d017e054405a92c1201e06bc02a80eb04160b140539225053e437413e803d26414b060ab931f20c14a8e0b69367050148d63689120a44b0d0c02b80a90b4205227e4c4bb1d1712e4891874b223d1d760a880bf260e072c960914500ae06b43ae4e7fa67201d2737c4d9077e10aa452c1cb0752200e10087ad8b3e07e205ac1510416020c05f8375016a1eb473f8f910546039495147ad900603cc0728ea31fa649b47e48fb904160b1413487ad1f3609f402587bd0f56089c3068fd69007082c041837510063a8c737938490070dd407e88031d16014403d88a523de117c9989111a3ce21da452d33104164bd436891f2900703f410582c504d243443d6818b04fa4e0c3bc8171006e02549608f9a82e34da403d40b582a20b140b88ee501ea013403d8433100602d4079911d24da117c8889121222e0ee431488a52651200e88080f5041609a486e9121054221dc97a88030da244720b8c151017e072c0b89225272d48ce175874ca44b03cc07b80bf010e0134919826925ee01ec03481cb10ee489422f91e7a3e618a48f3523384da4bdc07b81cb07520804026807b00d203cc0438877244a140415c80aaa44b48cc3148627244a4d4c91a4171817e072c0b8939784fe3ad40e58159263a3b1a960c20b058a0a8413e87bd22ab4cec125417181ee02fc0e5808702a201a48aa826925ee05c295fd02d02b242020b8c20b02e24bd28aac26d01ee013403d81cb04160b148689155035221dc13e92f5257e4b0402385ad263a056484d4803809a200c03d538d8bd208029c5c4cb08614e1e73f8f91270b0a8c95153778bde49629b4c20b0f5a4bd4162827d10ee4b048c28fd70b5a1b440258fd324da3f229b1c50b0dc94d4e17584d901b94d060e5932f8b3e0802745c20b1d16020c744815305463e6a996c5030dc94bd616292f504f94c862d69120a62f1694055530d904213ba983c3a901ee072c0d681f8a5fb4a7430952f7853e06b49a2515b805e04741a38248a2b30bac06e5155809a03dc14f80ab09160a840e5820b058a0ea41349159040201ec2f485d70866455436884f5104a208c99d932b26520a04313835722b647d6175838e82e347cc36886cd23de05c48fa52c1a2b21b44314915508be454295fd0470da218a4821845f20813a2e1d08e8b25b50936966857882a3093487280bf02a23bec0b0901d26f2056c83652bd81f612ac05552b180aa05242d080ae82a3093487280ef058a))) (q (q (ReplayFast.packedGroup 6 0xb3c1f491a0a31f040c92693d6a26b0eb408192f303524f0c15b927303f207f48be85e9226a463c0d9918d04124f9e25c9308a7cb055c3ca906ca613020c167835926114f8e9958280a77703fc02792f303520c2c9dd81fca7c306b492653df895a06b405453db8fde3d929ecc3ad27a317a40fe4e8b83163a2a0a6c20b02994f3e265842aa793183487a53c78b4605129e1c1cb26354efe0718fb8a77b440407891eea777167405453b584160d6414087bd267648329d5d1df04164d9a9d3c26b11573c644558eb4a73b3ad40c68ee4849f1aac3a640bf817e093a9ccc26b234d4e5e25c884ca72b01ac0ea80dca137115c84d53878bce08029c2c79520ad4d9e9b38fb8a49b07249ce50199f36493480c53699eca49347f35367a49a40b29a9c6b50e994a8e7638f0f26f20e9c75a8357021e4a8a99ec18f07d2099477753318bf218621d3c1d505ba0e9c1c753238d3e19fa1eac3ab05ba072c1c783d5260f04741b84fc9859a082c041806526aa4e0c7e452f7837e47c297ac1bb02223a2e74592a2a58301a40418087268a037414f84b3267d4ac692d8ed2a51f0eb4865525b84d6432a91ad1df04161e4c087902ca3eb0b34135914523e6478c306804b21e947661859344a3af01ac9e351d5837a06ec84451d3837a06d488351cb81ae07e28e1c5ef0c2546fe06d8514a37b0e6c1bd51b383b20e3a8d0c265226946161d581cb03f105c60b89170a2d30e0c06e515785ba07649dc42f183b20bc287ac20904fa496c113507784ce409e05485a1114b05040a481170689200636286c30ef317fc34045ad8bbe13ba272c6a101b905c613580b582e2470c0b880b5234d1026940840889bf135c21842f185d64a3a13fc4d7085d05462fc8680817f4c8c21040b582e2432c0a8820b058e02fc151827d27061de4072808300ca05c405a81b5031e13949aa82f10136011478791e324da47bc26f92f4817f05c486581711f7202d40b880bf0b5a3c3c0b0815b04fe40b22d6c0b502e202fc07a88a505f3057413fd379210105c605f827f02e2468417c90f50b5a200478445ad9f6645a416690c921ea063c07183e904d245021f4c2a523090be617c8f0907d2409c9bc815f20ed0fa60e58157263a41da178c03901c20bc217cc3a9039603f499790d082e309fc05f8151058e0be40b890c11ef6082c1f48ffb26f2415c2d6815b1da516b607790c104160b1c7bd82a304fa09a485c80430b5a436a1f4c0ef032601041f4417182e2455c0b0815b20424de4839515986420d6a8abc2c70416455c01c84e4a2af05847a8937902b63d923dac4cb236905c607781711f563c0c0c782690f6a010c89d509da69e4b841ad4e858926025a3dac2c704d246f489d8207054e02543ba87790f564cec3e98227279e4f020b8c1b5010203bc16380650416427401b800502ba1ed40b882a3031e011413e932b26ea03bc151820b058e09f49c187790136461497a84df092a20743ad82691d09427610582c709ca3a8c84e931f1ec94276163820b09ca05547a8804f022205c68ab820b036a03bc163821f1d120e6c0f092a302e20d5c06380c5071d1ed67518ec700824de475a44e581de063c1f4c2a305e10be60a882c704fe02fc17c90c11ef642c410582a301ca072c13e87bd27064ce43bc83e91da600e403a887925ea13943da810521b10fa613490d12172062c8c242f982a209fc05f80b51f5643b40e582f91e06057c98e907285f30394163826921a244ec0c58207054e010c04a87750ef21eac99d87d3044e4f0417d86492379054685f815122c509fe05f83e905f23c2413f90f5100305840ad902726f241da13fc4e104fe41dc0ab902689db132c28a42f987d202fc17c8f0309da408413f880121d9423602a841890034de40ad907284ff072c13f44ed89da058487644ed89c2055c83944e183964c7220cc0fb035e12b405442f987d202fc20c915909c2106407784ed017e0be4400937902b6426c9bc805501f64cf410582c504fa21dc97a87bd0c4618a43289339211e01d42e7803f2119138684e80f707d202fc8d99159213a03dc8d984ed017e138417c51b5877e10a2270c1b501be082c03291b526f2056c84b84e120ce472c14f91bea397082c97a86d1213546fe1a181af256146ee0198406a36b03140b0815b263a3f9a8d9c0b5216142761f480bf083242748acced302c23fec9bc815b20ad427620c84ed017e0be484e801b00aa4d0c0b0815b1fcd13861628083054200f413e92f50f7a4cac99c937509c201d284ec80126f242740ad909aa13b4de40da80ef041601941628083010e056c84b84570da24bd414f80ab09164c1c25984b7097612e4847909d22b24262400c16102b64c7c7f3441987d202fc05a8ed32162072c13f8ffb263a055c82b43e988320fa48b491a1059a013407a807b24da09a4219845f2396475c8a091cd0c1a012c31483b910ee4ca414f87af0156200424583e687d3106402680f52376458c163807b24da09a4219845f236646f489d91b500961834103862907724f043d787b7100220443f883e9083e153c33051bb8832013407a84ed246a01ec134845f21b642e486b82a122ab18a443b44ed82a242fa20cc0bf083245a48e9808700d203d48dd90c901024684166820b00ca013403d843323ae13b487a81b501e246fc14f80ab0916) (ReplayFast.packedGroup 6 0x1fa40788fa082e70b341058f191e620d6414081730f7a1efc98887ed029616e41bf47e985f205c405a87e91dde103c8804eef81be3bbc7f383ab039607e40d49019a3de039c7dc4fe79e1e099c8c292a5035246348a44eef8166037c166820b04d63b1c797811101ce3a8c97981a9053e09f493987bd1e624c4475ac54502951fa695f87678ece05641358ec68ecf09ac75a440f84d63b921bdc0df04160eb40fc818b274d0be617c837b081e42c40b08ffb02b61dac82b440f86f60be43b3840f26f23bba207c17105f20dec3b38fe7081e1dac0ed440f8f8e474c3f4816706b20b34105806501064184207911e9fcf0dec17c87671fce075c777477d8c0e1df27f3c7c71ddf059c7774fc9899a174a31ac031022e0464218862f8c5e18d43844eef82be41823f4d10702b642223b3c16502ce403a1f4c3e920c205847f343e982ae056c807437b85f205c416680b506f61d9c7fd928f07d207240af905687d3432c08181f9031606a41328f7b07d242e23b3c15727090dee05a82f902e20b34105837b0ece3bbc3f48fc920311fa608181cb03f206a40c5937902be1fa2777c0b502e20be41bd87671dde057c80cc7ef21013bbe77781c9231a4c3a777c103059a07e40c581a902be3bba3b3c2cd04160eac3b34fc982060eac0e581f903160b7497a4eef8fde1fa67b283e904ca419a3b3c3ad0fd2477a2f3c3ad02064bcc0d48055056e409a1bdc1030ece179c84d81c906f60eac9c6437b8bce426c0e490190ece040c166820b00ca477c1ac81bd26120a0425987bf26164074777837b26cd179e3b385e703964c74440c16502be3f9a2f3c3ad02060b341058065110207e42f3818b010e09948364881836607240e68165059a082c0328083206a3f9c86d90448bcf3bbc08182011102179c0b29035208a41040de84c326113bbe08180d705be08042f38165206a412482281bd098e4c223b3c103059a3bbc83b82dd0756072c10083971f923ee401c91230ece01d48f7845723e53f2684d82dd010e4e5425985c525ee0b747e4509ba032420283bceef231a477a80ec20b059a1fa280cc15720593bbe1d68eef03960b7416684e102be425c7f3803b22461d9c84d80749ddf0b341058eef203240d47e0819104ca407280cc10302be4da4926818b04ca4062777c103231a40d40ab93e121110dee04381f901ba01ac9ee42f982e20b3410580b5217e0be47698ee511563c3c769837b059a3bbc20c90d686f73c3c797837b1e320b3483b80f921ad41de1668eef036a41dc86bd33d1d4541de166820b00ca020c04392249ddf015402d8ea3237a3bba1bdc1b50416019498484b91e620dec9c08ec686f7082c166835905021efc3f681110f2607841bd48ab9dca06d475a939d02aa4a8c45542f982e202d483b925b01fe435c027826b00f6117c17c90f4a2233e4486e9121222e0a948aa42f984d60be287ac2cd0416479c8ef932906b24f8c3d750d784ce0b3413590d705ba43d407f804d00f6117c888829f268a02ac8d08503063943968168163220141de05a826b219602d40b8826b04ce451405a907702e10be617c9100a0ef43940d790e504d6099c83b9145859a3ee48809145237b063c1f4507781fe013c1359076a1cb03fc92d826b21ca435c0d882dd010e01348d09101257e06d49ca81d509663f228d0c1b106164c5a872c26701fe0b3413590d705ba439487ad2692341439686b82cd041601940419345053e09f49959101036a0574960937503aa07649909098a1af4be491a50bf82e20b3410580b5020642fc86b90d31da643d487291bca26b0b7418e50e5859a082c03280830366072c0e481cd1e323b1c79890db86b2103e088840f02e5434e0b880b504ce09ac952926d08be434c0d490db229246348fa90b9054a3dea86dc10305ba0eac0e582010a160c7414f9110a1a7099c16693bb230a3dec85c90d321b6010c15293c8a1af040c166820b21ae3b4c75a90e5031622ac1d581cb0402179c7988159037e4a8a872cf0f0206493487250d7a4b6040c86b818b04d648d41d581cb2719435e081826b21ae07e40fe81cb27560134054850100f5435e1d591d9275542fe05a810302e20b341058065226a435c7698f2f217e43d48dec1f9031606a475183e91dde099478750f587563c643f4c3590fd246f286bc171059a02d413392a523fe42e486d93bb1ef6010c15290f510ee183431490d308ba435a8ffc0b504d6099c0b882cd230a062c0d491a19f720fa48a25185a54a099c08193bb231a46148a4518d859a4ed28a4c2cd1f8245249078043054a43d443b860d0c5247fc22e9202a26b02d40b891351e1e02d40b89135219602d40b89135020646348d093ab07564d028d0c0b502e244d48c6818b0206021c95f81c9231e0b741d58397272a080425985c525ee3f228c7d23502e14636081918d230a4eaa8c6d1d925264afa89ad13522fb09ac7695135875a3e84081820b00ca09ac75a90bf03f2062c455931f21cb056476350bf8366072c0e68f1927ce3cc2836d019203b3f041f49148a0331e4c80c810f07d23d427d0cf2f04d647ba0b8c1711df63e84872816102b640743b5906c87930f2c1e487089f4305c477d90bf01da03848c68fa102ca423480e50bfa2e202d40b88efb27ca407403090bf226a3e848c7818b234245f49bc93d6a343)) (q (ReplayFast.packedGroup 6 0x73406e527385b20ac492dc2110529495e028807aa49b195430a9235a4ae1caa912c5f10c25483e8e980dd01120dc2905c48f091a3d328ffc2f324c9224e36a8763112547d60af8f3aa3e74d5c2bd51e78aea11d28ecc2a323b1477e02d8144a3b302549b0936ca3ab18e412b51d381160b8c06e51bd8cfa4aba086c10d02223cf28dcc11f111546c63ab8768a35b0a8c17d51a180be00d28c7c209054a4db28c2c2c504120a8413e517d898a189420e51638d9e0bf28aac1cf2293046c0a7510789a2441a8a2c3670f752a463368a8386ea29ce13b836a94bf20ec459883910ce1a2433586ef0e7d292607c80aa8fef4b1c3fb4a0b84f21a248d849b183560ec2494c5ef0c21212e42588b291ff0d4c39a4149846a0d120a1c1490036050a3e4c6890e811bb63e486ed10dd1f263e486ed907626c43d086ec91b70fd430c46ed8dda236c040807f03c606623e4c8870f92021404186e9150601fc041870d0e2229cc49485f90c36087c12182ad11fd1bb6376859f14bd1bb62d18a0b0e1e021404086ed1522166452492612069448e388882aa23f219c830511d85c60e5a888c0fb0a31441e1e3842aa2031c3c3ad50f586721bdc309440d8e221d6a201c403003e1032872c75b0ec61b6286dc0fb015543661e08404a1af1cb437e861aa1a71f8419a50cb8e1e498285fc839103a12623b6c76d0931426e1938370a12f0f8424c45818b7216021afc37706bd423612183488cdf20ac432866ea1130c5c36f5081a092418283bc23d069541b63ad88670ce10f0e381861b0c32017c1e18404a0cf0a2c1b850618d1219ba82bc5f90cf541264328818a08b0fdc30c5041863e0cda81ac5af0af9409e37c8360950719c4541501d862e0ed2798c5fd0bf600d2376cf3110761bb452f859b14161c3c443501986064e82807c6ad01b93f9e09d83489f430bcc1554f318dda26c64d88a5e9dcb04c40cd4ea3847a0d124d8c081010a164c2cd8a490826282a4c6c37507411efe145867c8ddb1bb454187bf010202140418ea31e621cdc443882b0f4620ec432866f0ce21a1437a874f0afe263452489b10b323b92798c081010a020c38786e90dd6282c338859510de2924797c83b0afd3c663d187369e1f17e430d4ee58ece236a543c71113d320ac19087e306c12636040808306ea0d7c1c2898c91570a2c1b546ed8102021403f86ed11b6168c2cc85a51dca282c52489e9150e104c34f8839103a1e7e96c84968ddb1bb44d88081010a1d9c3cf879b0f46207496688ab149215fc37587369157021403f859713d222ac24b8a8709ba3bbe34f86dc8ddb1efc04080850dda26341c287510e9e16a434f8a871dde29242cb85850b0627a473c8f038eda22aa777c081010a15f441c883b103a221c455870f13d216845054ee5810202142d185990b4a282c52489e9082622ac769c81d10713b1e18886e08ddb1efc040808501063a8c1af836106ea1bb43a8874f0eb620ac2d4869f103a4b342be8a87149222ac2cb89e89d47020404287e50fce20ec39b870f0dd6282c2bf859514913a2e1908360951b1c344154a3184220a5a455c08500fe1e4a440c70d110d1fa6042808308311efe51887210aaa2a323dec30b075d1e4e27384968ecf020403f869783ca0662270c4cd0a22037220cc5f10ce1104e291857e87d30194407932526061e0400693c0874f0164054437f8b3a12121bdc77310110be61de8445050310749d7807482e7073408293b682e317fc33d414d809a02a2087c2df0db6133c36040e98b161e2205ac5ff0d8501ce36586250d2d00f605a807322c64e64781803d21da05840ad90210ed641ca01ed1a727323c0c1d680e9007a03b407091b906fe3eaa01ec0e9007a1fbc839403da7323c0c86080e9007a3eac01c83ad020602040dd8111021e05348d681cb035607e20a6c2d30825043e1038265227500f61d6810301024bcc0d493c3056e49348d6913b20e647541698207007a044420940e9a7323c0c810815720e6040c1d681c90402167c92640b38102019416981bd260901ce05a817105f2037c05980e901da01cc070814d223a3e4488082cd0416423485883e9201e043c8839343260e0e9a087c10f06b21e4c140818b02561ef49af87ab21ba089414f80a700361a320a6c173029a0dec7dc840f8bce0dfe0d493d086f705340b2902c829b05347bd837b02ca3fea0a6c14d06f6057c9ed437b83524f620a6c881029a05947a8414d859a13840a68165206905ce7e9817302be425a0b9d0d9059a13840a6920a816702d495880b305f205c405a817306f60dfc78782f901be05c405a8267009e01ec22f840f277e4442207c04f08310dfe1358ee501c64234751437b859a082c455826b21c905ce05982f9016a4ef4207826b01e23cba059c2f9016a05cc0598ed32776434c7bd80e721b102ce0b980b306f6434c787437b816a05c40b980b31fce072c3e3837e82e702cc86580b305f2037c0b880b502e64afc0e4837b07ab0eac401437b9e1e4eac026807b08be43d20b9c0b506fe0f5417c80b3203202d40598f0f06fe05cc0c5918e82e7476494940b3816a45f405987ef016a0be40b880b303924c7c1bd40b386fe0be405980df02e20b3410580b5075a1d9c8698ec7022205cc16e81cb1d1607e20b9c11104163c640b98793039a4eb21bfc2f9016a) (q (ReplayFast.packedGroup 6 0x89aa28c69d0c81511e2c68182a3f714c4384401782b2005a8f8c59f0a2946a68fd91f10cd246a2a1dc0172876055c037806b288d513e17983a4938f271c225845124555136132861aa87750ec00b544b858e1e0aa24c19301c6025aa1dc06900de01ac0ac8ec4a15f01fc16380e50f0d40de21e90ae9d630a9c04c49c7a8764862418c2070495008e41887e10675005e2198027002e271c2ce859f0b3610140118017028201bc0348eb11d66113c81b4eb1888610d475849c78866271aa23c45921255116220844d1e35510e227845924355106166918ea6530b34994499f933e0bcc50a49b795320bcc4db47cf8f521f3aa1fcf2b086a3c8aa1ec38f1e2d50ee22b921aa863115422c922aa15f10dc78f46458bee186a320c6450dfa19027bccf79215e06447c74f79832606347bc4ecb8e4a50c274cc3bd08e90a061408eab1d2e063c754428185023a6c0c88eca8503064c0c68e98800f004c0038280a8730c441da437b86f6025aa1bd0d312514e269c482fa938f271c513856d1385271e2ab855b138d02d632180b50c8941be2a3906ea4630574760519b82aa3b028ccd19902b605847f15199a012055c82e510382b6440a8c5d2312332462c312919aa46350dc9178627246150de314862b248150d61cf94338ffa22d2a18c06f00da1a94322542f8b4a07eaa16c385076550ae037806d0bee190aa14c2c7113d1d563aa93c0a84f1c0c383821ca84b0ee421a841aa847081c16a93c0a8430514a0fc5a3027d39fe2778e7f1049507602680f500f5506e00f8027005a00cc9248540a833136421554178bfe1a0a8ecc0d9019208023bbc6b10bfe18f22c5c3c1090100462c5888a800b0d64151877702da001400891d88eef1e5c98593830eee09ec0038094a3b30b148ec414b837604440a5541580c6070c9aa5413879e1c22a08c8671071503e43287d6a63301ac98c540d8af6502e4198198a5af024c96b54098e421cb2a03c6a5280b1c943a6538b88ce4e2c23550f5905a20c442a87e121e9500e2f8860ea8030f7432c860ea7ff072c8e953fd8b5e4ff437a86f10cd64bfc39f53fd8b5e297c9f853fb8bee18629fcc81f10ad436630d861900be43629fbc09327eb1d6c40e849aa7e70cac09b8348a7e316bc2bc53ef814a0af29f6c3ef07f600d296bc19d25ae14e29e6c01b27994fae02c80ae8ef302340458778a7c70ebc17686d4a77b1c449de487d90a621f2869d0d310b14d469a8819aa793021c0458243057d4d46043808b06164cf611a82baa5d708d41a54f77a3563ef415191c48337066c49a4f5b811a022c9a84e7b8e4a4baa4adc3750e9d25462f7870d1105251e06780cb011a022437f87210ba616420cdc19b121a25cc7ad895b128e25542ca894b0a9625424a3ce7b117e168c73d88bf12b625442d5894b0a461c3c2d289470e5e023404586fd0d02498c4b34e7b82d6256c2b980cf019602242e6895126de16ac41d8e7b110d3d6e9e4859b0b3e22fc0b588ed011a021c0168019011602244a5859d128e024c7b8827912ce05444b0840b1eed066e99088ed267a4f8c45f895b27921c2c043808902d61cdc3d1859d128e024c7ad819b02aa06629f4c59b14854f9e1f0860e9eef0f847bb53e38b3e256a99ed3e326794f9618b86e4a67b175c45f85a326794f8e3858561129620ac2ca92cd12aa05ac9b78950a7c317343a953dd8d0a1d029edc69d0dbd4f661e9861ca7af08f430d5309a0123fd40c78f48921b243498488eca78f21543ee53af8aba28ba805c23905753fc6043808b06220af2486c93506a625cc1a68ff10e1624349d793429fe71a6442293549fe30d3406580c10052006409f900b075a0ea40fd88bf1fe24f1c7f993d18b364eb29e3c029003204fc043816b06b24f1c7a582a320493fc606580c103f600a400c813f01160224486812b1fe205ac9e4c59312a94f1e9d685950256247a9e1d2c7269d402e45f835312e60d3480553bfa002063c7a0500b8052006409f900504f24c8406680cb011a021c045808927860d644b3816b2016054433f868107321d2c38185ed0bfe16449df8a4b148e247c325822324b14f0e0148019027e401404380891fe64f0c7ad81551ed54f0e15182a5032642a413290a29fe7021c0448f3d05460a947f982651fd945367e282a522994efe38b8964a77b1f6c9a753bb8be218429c6c279200b022c9c693bb031e064480253bba71a021c0458f45031a3e129dbc4730cd54ed62398578a75f04bc2d1894aa75b4eb4096812b12354eb645d812f11994eae2f8827908e619c29d3c0870052006404493c703614e86043808b05794e763ad87630da521fe43f875aa7331d6c42a860ea71b021c04580891ee2429c0c98ff0a70b219c336538192ea0ddc49d536d80720be625e82f8a613022c0439308a6d31d943365367811a022c991530986160af2856c235057d3fde7fb900ba612402c0c88f8a9fef3fdc8565357a4c215ea9a1c32125354d062d7857aa67b252c2b0895aa64300a4065814ea62f21b445753118ec61d6a987c69f0dc13fde7fb81931ee94c260c6818f1e954c1e2d78984a60b1a4497752f984f20d6e41587e306b5086610c821b0e114bde384821b06e14bd60838518a5e718ac21052c181ca03bc74d45c18bb2170295fc71b0e814ac608192a383960372949c103251f) (ReplayFast.packedGroup 6 0x367475987110caa5334a724eb39caa153ca734d9d8e223672733d4d31852309ca678c189c03372c732854f1c012cdea4a9061166d390e26a86c29c23153c58a4d9d9cd23894291882b259a15e42dc8e029ab3373ca748dcc967f2cfc5f84cf98b3a33e26a8cdb11b9a15546ce4cfba92a306a67cc27708da52ac1ba838519f635443888d5919f2532ca4a875f1cce2c226accd5119f609dc23694e09aa309dc236949d0ac6526a67dd4ab070a0dd45d987111aa236c458592df19f535466528d4d8ac2531269dc3f5297d30960b4836c95c317dc7194a0f83ca06724e3cf1903391a3e417853889d717bc32493988747271c26a84c909660364064859729f653e4957846d0916167425384a31a9a52fc13b83a31ab21c44a5e8d592a0a1c44612949515c2157c6a843a383fe09dc14f8eb30e22390c69d8dcb1b6236a45858cfb141e16bc0f29125225a444c7c984eb0d1e1b3c02288a306f20e8a69dc2771d66390c3888c251a76350c7188b271c220f7c09885230ec31d8429c4d3b8e2239442af8d3a984b050c6124e438e22389c721882b259a49147024eb3a93a526c6148c050e1e394693095029a9b271c06c80c91a9938fe18594b69c471c6c345873e9a9b1674185835303f60ed259fcbed27fa2f92570d0612966157c6a649c78b2e1224018801f028e0f041e794fb29f2524c957827708da1674253849f11fe18646128e331c4648f44e38d431c7238c46d88b271c8638fc32b868b0262414a4e3c7351c9607f49ae8ae11d662cfc6a989c709d2412a719c7230c7930962328e4b0e5e1c8c711872f0e4607f4612935d1c65392e134826b058138cea5a8ca4984b5274a4d8bf9183230846128c29157a16c40968649209d388e6ac87111c4638cc3889495297a418470d8e4b166616bc348813120a1388e38894f09ab3526c38794de967f39446ac8dcb1c4640f459f81311b953446963833a95c32b846888b4303ca4042759d04d2029355634486911aa9271e81b89c71d65413682885dd209954163888e329b2b16bc2d88d94a47b30946148c21180a303c5e4868b0b5e13a491e54fb8e421d3426a8489079a0f3ca7d55038a464fc2a80c721049d008e0118538a9ff303c2b08c269bcb16e46f254fd8a9e379aa7dc7210e120d8c3a854f9861e53da67cccfb292a33e281ec5af07be40f2419c8331dc953de24f86e4a9eb13543704cdda92a19bc66f868719b90e8e96d83a2a9e73a2c970934e9b93418433786871b9119ce2fa86910ce553c6a4a8e591c9e1a1c33754dfa92a537c33754ef86160b02733c7f525c5354e6a98d5895c3399c2748d5c86b72b84190835aa9db141c37254eb8422186aa74d4cf1b75538e38894e30a9e525472d90611cad539e3888e031be2533c70054e59c0a153c73454e3a92a37cc8308df6a9c31c44a4a8cb30ac2532aa6fcc1f0d12306aa6ec8b10e81536e4479358a9b304c439b906d0fc2535e37b8336a9ab21b443554d38e161c3c5f754d18d164afa88fc1c701b938cea4a875b1c66447c71b54cf8caa53363af888d26b1532e3889495114241b46d68b23258e1bdca64c131066d531e34286dea98b152c70154c38e1e04c4a60461f8472187a1b0c7370eb61f9c4338360a9831f6c19d54bf84721882a5ed4950eb6370488f8dbca977157c2b08d5aa97308e430d54b784720b02a5ad02f2012177481854b38e225252a58c55f0a9633b2a57c2e50dbd52b610982e1053952ae3a987510e4a1d52a54c7210ea1529e08a8146a94b079468954a38abe15842a58d34a9430c3c372549f861a0b02a4ecc0b2932303a4f4c71113d23342a4dcbe717d652663869494a92f1be419b54958be241b2a49c2e50d850d8633886f70be20d845dd5491985a30ac61390618eca4182a1bc649286d39fe0768e7e800b0b24002515b8226456a0a9c08302a5458e07991628b8312e42e04073898a01ca31ac4d90c693ac60218eb0a15f01948575037888a40daa21c44328854ff634493fc9d6b070c75a52f3898a4bca742c0e71d094ac616e92b08b0314942c0427b859e09ea44cc0ef11310e4e3858392a8b712d4a2d545583a65152a24c04128914b0607592c09253192449451d585d247529efc0f727bd21e60708878a91f0c9c1b5401183a60042074c1d301d1202e33a880a8f4f0b843d35253a4a60ab2a46c0570491522e14b82e505b21b8aa44c26b0dc5521e37a857ea90b02040418e8aa907136c17280dca90317d4836547f8066095aa3ec085146a4914526547b8e020daaa3cc223055951de1f0876ca8eb1c4439b54738e3a1cfaa38c72325cd51be37f872ca8db1c14321546b864e0db2a34c3b9083d519e07d80ac8eab135417286770d81001e0038754a8cb136c0ec874b0ba1518e1f09224a863041c08185ea9aaf354c6ab86871ab9354e34586891aa54a9e9538443286100460908010a8c30b4c125414d81ea0532a2fc04f04052aae5548aaf07c22aaaa2ec6030069516e1dd848d08e951661b883988f83084c3e0458f8242163c445531b839203dc98d54578096112430683e6a8ab134c2c685d08d7f083c12b46bd8d7a036c35f543b85160ae280bd0231d5a099c80b5279859203cc3689278944f15442ab855d1b69280e5138a030aaa27e2513c5610a9e289a00bd43b002e110c035806908823b22a29c7750f56))))) (q (q (q (ReplayFast.packedGroup 6 0x120c0198adb95b60a5a733c09324a51db63878b4d18322f641f080930ed938c602b80a890af0bb436f433990ae21643f0882f1c020ce2714c30f0571388e10f82ed0571009e2cb8599004e37e270dd2ad015138661878ce68fb7221c3ed8337105e380637c85389bf30c3c6f8c2b9057a1b9411b80fb0151374e5ea8bd7094f1a4498040278b2e129c18782871b62120c0138031079e374c86c4de7890637762648dd989aa1b726e9c08d27da186431083cf048a00d26e7c2751b9705341604dc99b62120a6e1caf9090536ce7ff9015031e3d626d8c4c929e936a678c81969627153c5894d9f870a1d442c38d7d8e024ada6b9c4c909052fe604782c0962b192c395483589ba1b92337d4970a71129e5fc82770b2e357c23684a70cde526463e466f8e2236ec6cc94811b7241b433785ed0d0a38cc6df85550b2636b2253cbf90e2209dc2cb859908da129c2c98785106a52646b983e11afa2c9c2a58b149afb1c440988d9f191935ce6b9854b1af920d641a94811be2152c71848359c5e152c6f744a797f21c4413b85970b3211b441a9499094e2d046c78e0302620f846cfc5210ec1129e2c984a6906b2fe423685930e2209dc25388351c692fe613b846d2936164c6cf8c0f0a962fe26cfc70f292a302c2a58bf69abf0f1c2688482894f15842a78de7292a378a1adc35b094d354694c88b499cf08e415c461f8782187a253c4a719cd34cea3d875099f31a149804ce7861e0af2672c5f1266520ce419841299ab031466a4ce38b7215e266fc71d0b724cda66ec1e315d1336606c839699ab060c0648031091133462d88dd898231c2c3868c1c93a7005c4e9435b8b4a0d6a59ec02f00620a7406d84888ca7035c06c8652966f07441ca4b33805e222a597c54f0ac2378a282c50501b90d860138360961715546cc49e98a9e378a41ac54b1be91f660b484128c8f0c3c16043a38062007c0a2436181aa12221adc597074609dc236836118220d6c3ec8647167a1c44a4a8835166e418459f816b19c5191e3ec8bbb295a4abc13b846d167a1c44a4a8835167e19bc83686870bda191c66e816b165d20d66de8b3319f2337a3ecc71104ee11b43ec8b3d292a386c8308e1e8fb31c445dd94ad255e09dc2368b3d292a386c337906d0d0e17b43238e1886b7165c1d18361182211b466c835b0fb22c2c5a185230e2220ac96688350af11f66608835b04ee11b44f4871119ce3344291882b259a15e42dc8cd486b71f64388827706b60dd4a5547d98fb209dc2368ce513d305ac74587e51076104c4f44ce599a233942a78cd499b3165c1d1836119b22c746d481311a4d34c697091589a4f1c449a14cfba59e104a67cc16b08264b3c7454c1197761b7c36e82d90992194a5dec82f10ad2eee26a82e50ca52cfe59f86e90dd619c4a08857e967f20ac83692cd290d0d862cb83a3167a0d82323c7250c8d2cf6457829d01b6122457cc3cf19f52b6e16c94ae915f086ca75436184ee11b4a4d870f10564b34457949506c22eec601816b157122be5de8c05157a05ac20947d98e4252a43a682e309aa194e14e8033091115ae5f18b3f17d50e8ea7c8597074633e456d827708da304438887d90ca62be42b590611b921d7c8368d9d111a1bbc695865b0e5515ae6e78da90ad616746d8456b8b5e15ac6928d9d1b86193c71194db115d2be66e690611ba9194e13b846d1b96374c6e886531b8a367469385591b3d194e339886b111e4d643298d3b1a4d1f66608871129f2165c1d18cf915b609dc2368d5f1a661f64830866f114241b434392c70dee159459e8d9d29922be259ed4c916791f6623694e50fb236742a785651a6120d62dc8b148fb3153c6ee8df90fb204c458a47d98e2a1a2c32783930e560dd444687d9106a354419b4da7863e3092699c46d1c0236cc6d38d9d0a9e15946994da78e22153c6ef8da71bf536ce2a78e089abf1c4413b846d1abe36cc83088a120da2d2496392d50bda1bd437b8131202136ce7348e251b6616747204db38b5e540ca5d883b1b3a22cc7118e5c9abf1c442368e651cd638a46d38d5f1cbd369e38d86910ce6369c433837529b9357e6ce8d5f0a9a381a6d3c5230bea1c6c339886b10de21b441d8d51863e30942094c118b2e53e41d18cf915b609dc23694d318222fac5f8906117d93046236827729f20e8c2cb8cf915b6534ca488d510b3a30426cec3f527f5304660890610ac23052608c561182135462ce94fe95b7399c3888d510b3a4abc13b846d15b640dc6d9866f105641b43428687259a17b46ce8daf1b4e49146cd4db39b6615546cf50379ba219bc83686850d0e17b46ce8dc695b7399c3888d510b3a4abc13b846d207a40dc56d866f20da1a1434385ed1b3a1584592503d9cce1c446a892af04ee11b481b8b450cde41b434286870bda367459d503788da09dc6a88e670e2204c4450906d258e4b542f686f50dee404619c8539043e4f62733cd51255e09dc23694d31cce40445f6866f20da1a1434385ed1b3a2fa2808c59d0ac23ace2a78bf49ccf41b433785ed0bea1a146118d9d8e4a18f26a8c59d1aa216746ce8561194936762ce8d59a98a390267dc3c10c3133e61d194f90b2e09dc2368cf91ab233ec6ce8711297a1c4459b871129b13676a6994de99f733ec38894e3297933eea698cfa9ab3380473387111ab2) (ReplayFast.packedGroup 6 0x1c3c5938e51163921b65a187d98b4a2dfa199c333004e2dfc24f92af0dba1b9458084d50d8e122439183cf0e5e097c32145078992141a3cfcdd909090cce199859d17890cce0138b5906651e5e8208c0c8e771a4438d873e8a6b16e46f143338eda009c23687970f3e14d4291870f06662f5c2f89301293220ac13b92cd0af2104c39d816916fa220a199c5230e1e1c5459785f1157a0ccc4504535993a1c3c38a87d90be22af445085350667214c4368537066648923ecc5611c191e7e3cf870f0fb2394460947d98a461c3c38a8561181617c4836882b110609dc966831f0fb11e7e6008561180d1e5e2368bb916de331c291870f0d920d5c5b9930129322af4450882b05a204a444792cd0af2104c26381bf02da1e5c422879f0d312dce2b08e3696df385c2b08e2c958716ac6fb476d804e2d645b78ac3004e1c3c236876d02622e4c5b9859d10564b34652950319351db6387846d180a30a43b6859d1056303c96695028a0f141c242437f9bba0dfa5c9ce55224a2e825b7c02706b62dfa3b0c3e10ec12d3618b94f695970a5c1b54ac3804e2d645ea8bc506b62d340138acb0b3a04c4387846d17b24c0445086850d224b1c82692af158637743e58489079e38cc5b7855f17252f6638792af08da2f5c6ee8489079e228441592c710ca412c5ec868529ae19aa5ecc7cb1c6638bc2af8d4897af1c3c71a8e511c392b2e5ea8bc506b62d34565859d17ad2b2e387846d260220ac34288650dba140c565822316960f7c6314bd79c6e152c6fb4bd5978a2d340988027157a2f5426a848915f216745974bd597062f1255ec70f15792f160138b7e969b009c5bf8b4d0e1e11b498086851707127c36e4b7f9bba12123ecc7d906e12df618f837096f7127c6ec4b63a0c212125b0c7010e0a18f25a6c70f004e11b441592cd169a2d6657c8ddd09112d366018c1f0a4615e42dc8bf6969704c419c9224967304c41f087db8e1e1f6a013c597004d2cc62f7871726952a96342930115492abe5579300962b0c5c1d74b13a78e0cea582cdad0cb2347a580d3730dc92bfe36e937f0dc92bf638292b88acb153c2b28d2e95b30c5c9964ad5811e06720cbc169032d2b2e5618b6720961e145b14ac38f962dc42af86dd0a0e2e5255ec8a1258e223c96a8abb86760cdc37c86f30a7218343954ab985ca0daa42bc31927651f2e28186dc855f1c843a64027855e379c01387cb18fa367c620846d0e2231e498086850ea60dd442b92648f97379c0138ba88123192c9ad40278b32009c56c846d0b322b5481e8aca804f0abc01380910f962dca40dc49927f2184a3e5c027055e024423687cb10352ac61118b5a955f1a1436e481b8e1e206c81e93010d0a1d343908c709037502465947cb82621c3c39b87e116c241342a78c888123501c236809117b22d3460c8c2107c2024c2f784991036214c307864b2812309a048d40706ae11b4048870f280e1f2c81e8aa5982e30742fa875b0e42219c3a686850cd51f2e5ee8bd50e4233e43a640918e1e1d7c44687cb01222ec23e5cbd717aa1e7e38b8b14855f16645528acd1bce009c552879f16fe35ac0498beb08da36ec11187110e6e221c3e5881f055e3ffc24b479f9bce2a94013879e9553015c057479f88da357c554879f0e222ac4388846d0eb6219c8258ab9110e207c39b87cb18f2088c98086851576024c24b8aaf055d2aee6af8d6920a635b255ccd5f08da2dec5c08b7d26021c8c34286dd20a218f23cfcb4b17a22f9c049870d2602221c342881f0f3d2aa63858aa915621c545ac870b110e207c39b87cb18ca024c24c849709ba2adc1119301055e1a145554ab787a61c2c3af888d0e5611342318d209563221c40f87370f9635bc5c18dc10126088c9808497055e1a14557c4dd15570bb43714aa98e162d2c5e88bf117ce024c2f89301110e22843428691103e214c5f48499092e50041e984dd178a1b8c320826108c92a962cc802718de2a945548b0115622aac6f38b309557088c1f08e1116821c3c45088530c2617bc3c28b389553379c013859918de2a942368ab715521c3c2368aab1a962b52555c75b10ce357c2368b0315fa2c146ee93012096120c3428aff079e38ca554c70f08da2aa45578aab206d2ade2cc8ab71572352c5894ab98e1e228442987370fc22bf4111904d0a6e489255bc599155240f45574aa58e1e357c2368ac3154a2af455b8af90906132426a8e8b20822aea55bc46d157a2adc55c8d4b87c21c3c44388a1292a207c4298499054a518a637cde7004e374c8898b7382621c3c6af846d16e631bc0498b99110e207c24c849707a60f6c26e84631a952e66387947697130f34a094b738e1e2dcc5cc83e1110e20bc29c85211711449611194c0a22711b46f3876ca0c30c5c6d850418eb6219c8254e8b8c8a190412c86e29ba7374c74581310e1e1cdc3f0858720820dc281ec70f2079414e71986dd20a30f3c6b94b618e1e2d82826c22306752d865b0903d16ad374e6e98de795f2379a825c5f50d2219aa6e9ce8b1abe11b42c383710e021c143878bb11ba640f61f09037910e4c0440f868525b2125280ac25f0dbd024638780912929404628586dc9ba71c3c5ef8dd326021a1431e409187c21c3c44388a12602207c42982d10932518c04980910412499c8c74fff85da20d2745c0271bba)) (q (ReplayFast.packedGroup 6 0x1a14157473b8b321cea632d3ed0c311cee5f985a30b4a1cec391942b27f61914397805f18ca0fbc6ee8ce31ba5319602f85f7080a0efc12d86428e77169463e918f0e22168c4438eb3107605a439d8c9f26de35dc8308da28e771c44443883b0ebe22b46328c99190a16c439d4c6596fa414c2398c6498fb463c2d18711110e3acc41d816918fa389c9b78e0498fb31f48298c9aa23b0dc488e836ca46b0bcc36a461d87f618728c7c5a50e22168c2cc8eb302d2329463b8d4d0a463252825c21f231d3ace8258711115e186c18f821f1d21379e0978b269b3f0b641b54c138192174a604c3851b3d2fce2cc886c960b134c241486d960a21b460385a317c6153c5f9486d8b462c144368bef0b4a2f7460994d30a46309c604926290db169458285a329a6379c2d18bb30ac22f442398887107621b2614c16924c230a2728cbd119f22fc26f3c5a31d662f92490c9211246221c41d8e511baf05a457ec8af15fa0cb419793ec9ab31aac27e86dc960b16946eb8c9d0e22221c40f8b050a463564654854b1aea11cc93185d9092a14dc6f34b058b461c44443883b1b6a37346b684731609375e91a8dd70ac2168c63a4dd78b4636942a78dd6a46b16942b485a3246a48f463e84730e22221c41d924518e548f62d18c64a46f07a41d252358b4631da908c5a30a99463e1e986209853414c2098bdf08e630a2889d04b25722aac00e8033080a1872884d0530826364c2398e68a0c3148c92850538a464d02828c23f0c4141362fe85fb1ba5412e38285fd1555338e017853119c515966e1836a851b009410e828d01b915362a694a30ab315bc5138da08a9b15642b2854c8ab3365c6da85591a3d2f0e044802b155515366a2854d1bd51f6638a87d889d3139c2748bc2915f2aac4578370a07b121481bc4d309aa0aba7ffc23d06913a2e2fa86870cd930262d58bfc97ff3a2c60485ab17fd3a2e2d885af17e539466008bd324a2303a719c5af0d2211cc91b4e2f86da0dbc0458dc29bcf1c446f38b269c2f0224045836e9c23136c9444de78df236ea6eec0c1019608049d34dd39b8600d40bb8aaa8bb7176c90885df2215176e2ed85d92211370e196832f0069367e1b7836d01161c046cf4d7d9afa357a6e0c385076126de4db89069b7732746488c71197e16ac9314db785e60e7a6d7c2d9052d367e1c292cb06de35be172874e9ad71c646434d6981b617326b3c36b10161c226afc3850ea1353664a8c691a9320ac96692509a230f042414cf988e62df2671c32d0bfa1c2266ac47327f9334612d872e98df139c7044a918bea1a4454892be984316c438e8c1791361cfa606c5b928e52bf630c8afd0c41302e321863f09b210a25bec82b259a1d6c43385af206a4fc40b486f50de219c499b827716f9301612e8640980714946714be99a221f125f0c6890cd61bbc3a04bd98fea0e925ebc1e517ab2d8c0ce4bc58bee18725dcc71117434b6c1d24b83854e0cea5bfc3c1090d2dee0cf818296e716bc99b4b638e223c625a6c4c91b85129e1fe8618804f009c25385a116fd2d0e2d78cd0964f1c4494d437f8e1a0dfa584c6030e112ade02a80f9014d2abe2dc85af1bd52aae1b8836d05c60a5a552c70106d91f6638b87191bfd1a5e229844d08824862283c70506d5129e2ca802688db024c34b435b8bfa08bc30d42318bfa08c430d43338efe1902013c33318fa009c5ac835b178a0ccc388846d17061a149808c7886b70ccc283802717ce1c34957846d1bba12241e7835b19f238ca1adc3330a0e2f14013835b1bba2f9c386872908da2fa42538aa50fb1129e386846d094e2fc2447c69120964bfc95f479f97c62fc45f2888f17d1141e2838b4d0a0e009c5b145078a0e0ccc6204507804e2d643cf85070666009c555835b15561674555846d155e1a1426a86ad091200cc14b85a50e2234cc3af930106ea1fd46d692e316112abe6ee87d89557121426a875306ea1354264871115564992283c02716b2141a447c5af06c119661cb836a8a0f196401385070f3e223c388846d155d223e01386590a0e0ccc3cf8dc11b7e167438a8711255e11b42438d670782118c55b88871142348440f888f092a114c9ac465986661e7c0138b2716fe1c4423686591b5636d4443883b160b49146d046598be211b45b98b430a06128432c8db7160a1c5492c821f0446191c5bc46598e22221c450883b111e2dec92293590cb2346a5a1c46d255e2d0c2f8871120da4c0445082770d0a223c5d08db726b22c14371864104c211a25d0c711110e20ec5bd85af206a4b945c9c16916fb0dd41b74b7b8e22221c41d92451b452dce2b78da496df48d4a014b438e220244597cdaf0aaa366a593c3331b7e2c2e5858dac957b14946d040918e2e0242436d24517c11e7e1998ba886c3412c97f873a86670ccc0138361011a1e7ca54950107160e342428abd01b91e7e5e2859d0f3e32fc3cf8d4d29f91e7e436859d004e21b4283879e963b148c441c5211bc121b6436802716b121b6199940708da21b4390874d0d0a220a55ec31929ed220e38793010e1e20ac432866b0bea32b2436c02706662f141ad8b7b0e1e11b43ec868526022cbc65947d9891200cc1b0808d0ea61d341c5838d0e020a5c06e85a519aa0dc23b6c70f0ebd0dfe94e94028667009c1bf802706661db4236886d0fb2) (q (ReplayFast.packedGroup 6 0xd2928c0592579491606380c90d8d2e465cb8b910b562e3291ec4cf0a29369626685149b2b36546d251f3a7e60d241948034a31f04ec1a54cf799ee3952619c377186545a688487409b4b365c2dc8da49407158c50151138e4e1c22884c3771879434e68085af1a0d418608b81190e1135be38a8d6ea0a717e4a5c4bdb86ee53425e5cbdb09c62f2a826c09f0579187e2cc85a5051617e4340867d09aa187c2404eb3870245a272ace5519f933de2b48cf69d27135c2344cf78aba33da728ce510ace154469a4e919ba215447034e558aa233fa5bbc5690aba2dda728cda10ab634a2713cb810aa22e2a479c01711e538962cf823283df07bc0cf911c96b32d649284e05818e03141cb4ddf87a2370a6eec3bf0859375e27f8511241d374e2f8866a8aef13542bb4dbb84e6495c1364dad8a1611a26d3c4731ae936261a6901c9b030b741cb4d798f860d1268bc3e11a2d35c65d28d1523fe39aa6b7c71d192135361a783b09a9750cc3a04d438e3a16e429291f30e7d349606485d49a47226ca684d1d871a05d41b64d1787be346267cc38b0d5a1d3a55ec523157930663248687183133961c58d6f06d5338ea08925099830f4c2334cb78aaa32225e3c70d178d32be300945c994b05e41b64c6b8b722e125efd0d3244908ce2d1823293d34894239884f259a15f23e1c22d047600d22acc39705d60b9c32043618f861fd2119c55904662f7c1b089e91b590d862ac823306c232ca60fc83b1101306e35294070dbe455c36e4c198e1a1d7c4158ce510f6219436a82a117d115662ac8c770ad20d8465445598ab215842ac859906c21c3464e85230b4a36ea601c3190a1e1b8a5efc5630ab12ef67128a531af515661b0855896b32d649124a63977a518a24aced309290936126884e86c3298c1b082331941298e53183611949298e1b0870d0b3216945318cab192a20ac9668c69190e11cc6014bd385e650d2550c70d23fd298e2cc8361154205a42d28b7d16be1c3441588a1258e298c11183350df23532531cc0114c62f4a5c9d4a917be1732550c5a30e421664386836115420c7c1938baf11424b1c19a822316bd15de0469392883311cc20c43cf865e2aaa1b0c599046616942bb94090b96325c1b083cf168631ac5c98711183211cc66a8e93004e306a5c9ccf9195d0f3e6c48e551bee307c29285ab0e22498a1b0c233281216642d285770b96325c1938b93168631ac65b8caf08e60d847498487079a0f3c3848723195932de11994090b3216942bb8c97172634746354b938aae37da2bbc5a52812338c3868d17198233e4646870d10564b343af88ad0b5e1c749a68b93248a4dbc39f83750f8215dc0b486850bda17bc1b68cb70e0218fa660c70d10564b346608473248a324a2bbc82b259a1d7c456871d269a4dbc2bb83751b4d347e2398d4a9a3b155c67c8c8c9a2f155c6334ce38b3231f62ab8c848de31bc42bd4b93a6de2e4c9a6473186a21cc2614c75f0fea513a607c5af0b62377a5f9c8ad17e31c343af4beba83a09ba5f4c5f10cd90ab61118be905592f9697b8aaa873f0bcc90a87f9073d2f8e3ad85f127091fde3fb833697bf4b4c26d94a88a0b134c2e644f789ee14125e8d4110cd52f1e1118e90931b16a44c694a8978711cc24a4b7d86a249fa550caab06e200bc5504b59a59a213a57ec6e504ce1192550c0330a620862536c70d19c9298e966886518f9294e387929d28c5280e2b685571a3508ce2cc8232915f159c2a88d2e8ff31d8c3fc4233846622bca048bf293e7036428a48af864e22bc0d28ffe92434bd408380db063921b606d82e527c11cee392874e8ad7036428c42338ad61ca443682330b46280c57e456b84661cec2b58921181e298c57e49218ad624842d194c51b9924862d1873b16fa158c5f5456b8ad608cc490886d14a62bf2490c73b16fa2eb22b5c5a50ad608cc490886d14da2bf2490c5a304661cec5be8be50e1e148c490456b8b4a08cc2d1856b13e62a8c5508dd50e1e20ac9668dd7221127ce39d85a313e62df45f849f38e761c3c2918b7d17be2ffc931456b8466168c2b5886d13e6286c57e49f38ad621b42d782330e1e148c57e926313e515ae2d7873b0b462df45e18bd10ad639442398b590b963a4a5e1cbc30e021cb25e1c70f185222ba5bec327178d2bf61938bc3048e413457e861916fa186a5e4c4d309092f1e1a88ea296fb05dc9b849bf8992121243fc70b299908ce2d182330a991e7e387926120a515ae5e88be317d611cc2b543c385e621fa119c5a504661cec2d183c317a635946c08d79064e1c3c29191131ae220ac0b485b9259a15ea1e1c5a30466158c2b68d168467168c11983c30f2f365c2ad8d1e87870f0c2b38d3887871c3c29185671a86351c69785b924c508ce24585a30e761e5c193911302ee2f0c1e1879f0ada122c6928d2b137e11cc2d783611a461c8c119479f8b46122c39d8797064e444c0b483c30e1e347441592cd20c10f0e2d1856319c5091e09c8247069108ce0d283c306921c242fd82328f2f1e7c60a8c0f17ca3004239870f0f0a1e5a3cfcbc716fa2fac23987850f3d2df62af8b7d17912f1e5f1855f178d2f3e1a7873496fb11cc3878b7d0abe2f3a68ec82b259a414c2af8d5c8e770cc45f988ff17e6502439d4ce38ada347263ec47324a215f437a85a90cd6) (ReplayFast.packedGroup 6 0x558679686271df1557e06780cd28121e14363555daaae022c780808d1e4a3cb43348a9715c22a12584c7251611556e01a81811c5d55662fc803105160cbc3df815106e213540c08480aaaf022c0468150aaab0afc07c80a8aaa708d415c4d4b86ee352c96c4337864a049c19b529da53a24a2aa5d54b17dd554607e9256aa9f0e14aa6cff10335552e1f08bdcaa931bdc19a527d861e4cb2255d27d05310e9e25583a686f7039c14c848f06f5551e2f79398aa8b123c73f5543965604c46da5541961e04bc560553f8d5a1b7aa9ecdbd0c963712a9dd2930db954e628786e4a9ef0124a7b55378bfe19f26bec34d1629359e0e681c71af903a61b480e91acd18461768610a13b0c8484e5535a0c200d2a99c6af0bfe1c9431f5531870a0eba4adc68512b554be357863ca37700748dd552d80aa02ba949c4db252554ae1aa826ca727074c9c9552980c254a2191c323066d54a603180671d8951ce1b8833f065e05129dac2af22ae4b4a026c04d28e5489e02b90da849b148c2f883e10c1e11cc12651418a4a4ed2855c5ff22813dce91390ab1ee517ce153801300121ebc3b987a91d62089c2f983d92731549e34e8170a453022c1729346a44f064c7b94f6f832606347b74dfd9bfa15446e348a78c520b4c45350c7810602048634be181c201d2458c6bd0d82136c3a846e985ca0a72373c6e710ce19ac5f086e911351b9e458875b0dce1d02378c5af249e4b34378873ea327525c3a8519187ba183a8c3d00d2322489c3159238a01b40348c3862523254036314862724513fe67fc8f4e9fdf3fbc7a14ff9a01a063c7fc4fef9fde063c8014f739f1206347b950ab832242aaa29c043054e514c758552585d61b0a918c16724613afe0b3815d1d7d548e017813eaa4317e49b993b8aa3f086414a551d9e5215d4792551b89a6162a7f4c15b1fd154662b98182878b0f14203551584321eea3dac45b0f693ae60b3815d1d71145e06280d90a2d34462648d109fbf006ca8a4ea99fbe056c7545517810602047b855158062101a8c6cf4b1e7a3d0c8c68f44964b0b1417e4aeb964a07a4575551381fa07241005511809e0512a87c0fd0401508e98e868d018a006c03d4b2d89a20f1c218489f8c4e508c3db87f10cbd0fa61f4841d001e004c44f4ae783d2078c5734af1965a34240f18af0965b07a40f08b2c8b5b10ec2d6538981d64e2403a550d896a13c2a85c05f04915426320845f04e54c5e98b87429c4f134c2404b959702158c5ca4b798ade15a45bc4b7796ee389a428c68b10a121f643e860eaa0f03f40fd53e3862e191437286df0c36188426785f90d8e4914174826f00a6118403d485192524cd4428837510f64f8aa82c36f0766071c9a35335a9a24cd449454d7a8e20d4c20b826c8c2317c442a886729ae1842a81c311076553fe02f92fea22312848884be38e1a2f8aa7ec62b0c4e47aaa7dc291050608ca9d8c0f327614e460309390a9f31234a2b5425896e151ca1251bd878e4abc8de85ff08610b8604582e101b90a6625e83bd0835086e14c8295043619eaa7bc3b9086a14dc1f254f581f6132425080a9003e1202879d0f921e6152482d54c98d5e5322a78c5f90cf953ae34f86dea9d3139c2f054e78d3e19f21f3d37b07cd539610f8270a207255c2ab894ca107087c1374f13a106440c78954e38ade255aa70c6770905537e0b5936e86bb0c841ae54dd82622c9aa6dc15702aa3ba2a6cc5950b9946c68d88074a9af2fa410f82770571534e34f9056a99f0c4436f54cb81520b02a64c06f00da1902283c7bf0516141aa62c3f727f5458e1659162977719dc5dd4eb181ca3ac2608c71118212e0e3af88a10fea4b1c5c183a4a97b017495d8140a9771c843a682eb295152d611c8644a967013c03d54af8e4a1cb2a55c7250d761d3aa51cc1b1cf5527630c835b27d94d1e0829346a59322a496491c6a9371d3c1728ce506de047c0c1500f8d56403a646cc8d0aba32fa949c2df2525525e1c4838701b91fde3fb92d8a7af17dc9eb5495818e0324361549181ae0364361548784d64a9aa40c3070d521b8aa3dc6ff0e02048aa39c0f5015551762fd83f10c3100160728004a867188430d85fb08094db6070936ca827100482849c98ade15c44e454118196174aa07c6370e11500e2d1859f0a99500602e8144a7f3072c0d853f18bfa186a9ecc03502ee38ba9e3c2bf05820c0c14e4d658ade3592154c2790551466e8cc8edd23363ab29d9d40f0cd9450634e867ca277022404583709f373e6c8a082a322752cce5998294a5ff023497f539383b20db29c2c37716a14dfe1bb835c85b30b6414c537385b20b7c33e5371a4e619f29aec2d9052927ce06289f2a6b3491436f4e85808a3a129a5c21105354d0e1938346a68307444454da79bc2369c70152ff878200d297bc31105814b8e171829c984f309c5a743cd879a1202557caaf1bc216c470a4ddf8e0e1c146ef4d25818a3492970c71129a54b6e17586c699d333a45d252d986ee0e8295ec5f920ae1a04108926691072af44418daa9b6336c4242523d8dca48f436f5109a212312a956c377185d4a6e14d926720ad4a6606380c50729309e5df8279184d33a6734827919d1115e21e84571e194a2630d87050689499e34086a30529498e30d87050bf617f41a49259826600d2929c3290656)))) (q (q (ReplayFast.packedGroup 6 0x3b149a8440792ca25cc06680cb1d8a0e3c0158257019e0234045808906a249fc1388935046a27ac3978f5b080e17543639187101a45fc2ba896711f525964b2897581c225cc49dc351250d24d649d893512e9293e046808b282d22fe01c866517c21fc43b740e1804203844b942f9a1fa056c83f40e185f2038445f80cb0052053c0608019011204fc0fc8071149e055c0b09054949f3aa47f5493586ee24d24f5d0cf0c5242f2070c0e1117f4e9c17c88be8fef0c843fb48bf8196030499740e185f2032c06081f901c10be606680cb0116022497382d10e021c84a2c40e182ca0064014813f011a021c04488bf151249a44f5893b019a021c01581e11e7e038401c82f90c4618a412b900293d7032c0148353029e46624f3d0071f0e064485449d9a77e3fb24e2cf81214606448004967930a09e4527494784f22614239897a901b2034313862522c120fe93686e4901b46dc314916486fb06447c140218042251c4068021019a021c045802b04ae20fc4e2837d13ce09944b28a7912ce276477686291dd5259e78086291de10df6010880d107e555c06780cd0d8e0df44b3955c93cf0084406883f019a00ac12b927f151e3bcc3148f0c938b0084406883f2aae033c06680cb010e022c0448e3f29720c3c38286fd0d820dc41c7874f138920fe133826b0c361bf43978972901b0084aab80cd0196022c044880d06ea279c53a8ec513d620fc1c294590e024b9c54b893315462a3c3889304907f03340658397107e25ca544cf791ff127ae4b9940913d529e675086291d3929d604394b70fd927ae4f3880d019a032c0458089072e51641be870125ce2a3a4f3c021128f251c4b9480d92e65024010880d128e27164b2837d819a0084aab80cf0d8e00ac12b837d2ac1259e0109557201a2a141bec62906f9251e2fb87230c86334432248ed84de191412b480d92e6203441fc83f24fd2036406894712ea0ddc4769557010e022c4b382791f4a467c153913704d24692476c80911d9251e70b8934921b09a430d480d901a24ea420c2630c8520fe13490d6901b021c0458e17057a066a404c0870116402a168cf2d2135008601082d112e51fb606680cb03360e3a3a5c70128d90b46168869b86a21cd2168c73505a200a413583530d361d2c2d195108e970064060807b0196021c04481b126c6543a34dc35304c60b4400c80c100f610cc36480cb005207e409f869b275a1cb437f8f5b0a82557c23094888d370064014813f117e021c04490051fde3fe431493290cc61fc43db42d1a8120b4232bc2a11e8d170e7a0860d1e99101e2c9894685a3033c06582d1287a3c5a168c0cb0e5a0334015872304ae3d6c35e808901161c04a2c83730dfe02342c88735121a0d44168859d12ca461c2e1840708e6291c3248a50880f29e43248a9485a3023437f80890b223d6c06587230d7a021c01482d12a1e1684a8881b1275a25942038a810c922a7a203c96f010e02240d886490d1636cc46c42d18d7a0b4420385c393ce19244f84407811a101c54f8a69152a38cc52844078c922a0452e8a7919aa291a168ca8914c22a145498a4b19aa27aa010d44100420b44a97837d819a00ac12b80cf0196022c0448ef11d9a0df436395630e0a516477a83731df10df6066802b04ae023477d808b2a3a3bfc312867f15090b46066802b04ae0234045873906fa54bc7788efb2a3a3bfc25e83bd0c4a0b4434d8a75150a21d499193251512195c20e437daa5e259401480cb019a00ac12b837d029e3af21bec0cd0056095c39c84071dfa1d2c2a3808b1de202247668ef506b20b3c0dd8111011a3bec25e80871d3a1ce403380cb018201f42e184330532202440693250f221fb43c0816d06fa038c0c5839b03f23b5a2e1c9c50c9a28ba203c0891d9a06ec0468efb077a12f401680190a9215d42e18841107e4c9440a841b08ea10cc21b848b080e3bdaab1c08d01161a02806c0cd0056095c067808b0cce1b1c806951d2a5f18a44b2551d9de219a477f500d819a00ac12b808d201a2592a20c78512e550f62c985d2a823033ca08509b9c2e1ef40cd4f2d811602241b7890c9df30d6449a4ec58116022484d4905920a2a5413c899293b30a9447648018e4a17fca974021811a022c0448f251e023b447628ef914fe1de40108a970cd22004796874b2a3a295c2ca859713b2287a78bc0cf01961752010c0891da2022c7808021005a006478b8e2f06b226524ecc9f52ad2559a400c08b1e02023479286691e5a29fc06780cd2aca20042ce8dad13ea55a44ec83dd1e353be6391872f0e4651c41a895630c460224768808b1e020334065801900563be4321820b26521c143d7932b28823bb4124829f06e209eca1e544181163c0410580891da2021c75080cd01960a94a20827b06ae50f2ab1c08b1e02021c12f825b1e0e0aec77682a111d93b1606580c1005a00a400c89652ad6558cab6956f06a6053c762815d1dc608042ce8dad080d55be4b0864912dd55b60438019011600ac78d89610c1a3bb41a88265057a0922ab5c0871d4202347928a7f0c9a19244ec8a9b1b5a55949b38a972ad63c6c23284910a0627d2ab5d5690a0611a2ab4c02d003227d420584730b2a295aab2caa3019e032c53785d32ac9559e1f08f1aaacb3ca42d88a3caac749fc39780cf019a00ac7ad86c704ae) (ReplayFast.packedGroup 6 0x2306385875b10ce235c46a8279011a022c23993ab21da07a452e40e182aa066c46485a500422304070891b16ad03860438089036229bc09d859f11aa021c04481b11d8a04ec46c8473010e167c04481b102761c2c3af87f50ad228140f480e10741230648d88c091b315a44bf476582aa066c04388c90b3e02240d8813b1d8a1d944bf8563130d1d960aa819b010e23249e4859f011206c409d876511fa158c47c476582aa066c04388c90b4a167c04481b1027629bc01088d50eca235e4ee856313c92356500856114851d9613c80210e161d940cd808d011611cc0438155119202240d886710bda186c1a191a69193066c9d38154918b29bc394839b03c20d54804415582aa22de010859513f920264da89a9133a23444bb4155833620240aa88c511ae22dc48d8ec500421c2c3ad8867118236244da89a9133a26bc9d589769183362447848b7833620240aa88c511ae3b14010870b011a022448d88b711822d5c48188fb124e23ba460c8c1011602244f0897b124605ac0f090a69183021c0448093119223044c881e102d63daa464c0870116259c0f08f849183024c046808708e607847c848b791aa230446c88c911be22dc2f8847304f241b2493c16b03c211cc85848d184f2234248dc087011642b246bcec500421c2c046808b264642ac33f89f10d0a1c546c492ed119b0084466864b13160ddc4d748cd931e0ddc4d948c582aa20243d6819b004200a400c808b027e249c446864b215624aa0aac8090f5a066c01480192aae055409f888c82ab0554aab8809033602340458ec52792233448d88c11192237c45b827908e643b42cd88d703d22034462491b9d8a066c046808912362d5c48188ef08e605ac85881e3126b166c47e491b9d8a066c04680871236248c0498935132211cc7c881e30b36261a49ac19b010e02240b582791ed6078c2cd8a0c924725ec13c89ee92373b14045808911a225ec0b590a703c6166c4f248d1811a021c045808901263eac7b8847302d62642466cec5010e022c46a89e111f6024c4b38f8503c64fa20aad55710121eb40cd8029003205044468ec52792055446a88fb12ce40120aac19b0f5a202400c80290282223476280cb011a022c46688c11192237c45b847304f240848768155029e41ca466cec50336021c04490051296233450989ef1322240c096809302d63cf2466cec5128e291a446c91f1176245c496847312952026404859d0f5a248c01085a10ac2246a404c59d0042023404380290032223425885a10dba050446883f51012192c50486a5119a3b140cd880d126923464e48020911b00842ce850313911eb646887ad111a00640148331031604fc0cd89d112952836010808b14ce555c8558a5d0c9629824e8c595004216842b7855d0b36290c4e8847313c92746010808b13a228bc3258a67215629824e8d5570b36299a4a5c08d010e022493489c12162064c7bd48d18662066c01093a70aba2342446c331003200a40a289d10336021c04481b1275a008438588090ebe221c450888d105e4b1c55d894a941315a450649f180422a4c3258a8093a300840cd8331003200a40a28087011206c49d6870b13a123362b488cc93a3221c59388a1105e1be4963833b043e18841e98539129527060468087011249a47fd47ad80421eb44fe48098ad228223d6c0210f5a19549d7859b13920fdc06780c1005a168428c93fb100710c4231419b9d3a066c3d6c8090041066e0cd80210caa196c32793af0f5a27442fb861907fa15a44e047ad8196030453a8501285d0d66010892f0caa196c3278927122a3674495419b9d3a200c66881dd0042023404380290032066c1ac892f123e245c32a864f124e24acaab85f7125a52e423988e90f5a07d409f88bb0b36024c9d68f508f5b244c1798ba086b3066c06580c106b21eb2404c55d146d0d660cd81f513e20d6440193d086b300640148803033607d409f8cd12aae0234045808917a23fd480f902d10120eac1b7902906b226144bd8473132120260438f49011a40b4045901f2aae408c40482a3120623ec523c47316ad27c600c80291006066c0fa813f1d3a334404680870112291c52889f111c204ac5e88ff5205a3d240b58575091e38cc818902f1c2e0e149384a47833607d466881dd0042195446c8a4702562d8c59388a9063e44ec4c5419b8042066c54f86550ade297254fce9d12dd066e06580c10402066c0438e3e83373a7401080cb018207ec100870b011a022c0cd913b1c2e08cc1c2870506ea555c3418a9f0d0a1c54976419b819603040cd82009d3b032c0608e9d040207ec7f8819b1d533fc489d82330e0a558a5d0c70b1742244a547c01900562a3a74ece9d1fe2066c70b83ab0bd21b9274ec0cb01821eb2401c0cb018220344014e338042262c32a899299ab3c644544a9f80422a7c32a8a8099a3032c06085990b2607ea168c0cd01960e641684bd187523cb24fec55d0ad227f2537c595005200645e84a1f94de165450f4bd18b32050254acec50335287e2b18a1e951f0c3c1244a7988e62f442bc4a75811a021c1fa84b0926b03340658395010e022449a8ff680430084067802d252a25ca4f5c30f0dbd25d6067802d0d4a1b74285842892cb1c3498044078e1e47fa070c08d01160224876835921610086070880d12ea00840388406901b)) (q (ReplayFast.packedGroup 6 0xde625a83bb08ed052e007810d84c63d2201bc6d11181003e34c8f431eae008407e80690f163d34226800f1ea6133c01b8f4f077204347a293ff05ca3d2c0b98f550986229a086cf431eae00dc7a786290d32003c7a9878b1e9a113401080fd00d2043406b8379241a1edc408854728d100de0078f5308be00da086cf4304160b3413b84cf268e05cc8eb814a801f1e2c34c8f431eae008407e8069001e3d3c26c810d1e8a0b3410585b301ba475c0e6814b8396071c79d8f551e963cf48c6854502961fac33386230e721b1a2d9c6991e863d5c16f8f4701e61b441db820b059a3d347a085c300960a842d987cf044d00de7a18699021a3d141058f570f1603f492b807b1e82170c00f80372832188c99487af0f523d24113826b0cad1a6634c878b80a63d5c07e807b24da11747a9800f1e9d1a667ab8f431eb23d3434c844d076e1e2a34ccf570d9a1a623c5cf410b86227a086c4d901fa01a404593ff05ca3d2c06e91d705a607340e38f3b1eaa043475a878d260620c4407414ba7821e2c0a54845819210c2409c4b9271d203e1db8f408fd301a407f80dc8fab06dc164884c8b6b020c1678780883b4a048d0407381da01d2007c02101fa10ec03484b700ce10740078013077a3d4403985b509aa1f543148f4305d203740d981cd03963d547a585d924f21a623eac0fd087601a425b84210a8e150c79d8f550392455498c929305e23cf41748f471e9606f47a180f32851107620e80739eb201cc34c441d81fa10ec25b85b5083a106c31485470a863d0c79d8f5505d2072426d93188b6b008407e843b00d212dc4079325260620943ea86631e8e16d432f47d5a64a209421d84b709b63d542ec865f0d333d1c331c26b1e91197e07986d109e516d62ec8f55039a037416182e505d23d147a1820b0c524f022d9c2a105f510f624e8d10876f09a47a44379a63a3cea039c3b722c6189421e82cb0d9e03cc25b80671ce216cc20e880f264a218c42288250cbe198c039869909e62fc441588ad10ca1fa43c083790b6a21222d9c6cf059603cc312843d096e019c00785b30842203c9928863108a20943c086630d3213cc1bc85b525c916ce00786cf059603cc312843d096e019c73887d5104a21d43c084f30d3216cc38e8379266d1f5600980090d9e0b2c07983b705f60a7c312843d096e4ce499d886100ea4f043318e971e8609747a082a11e8a1f0433380731026208448143b78c4a10f416586cf01e612dc3e887cd0faa4c94409882922fa10840398699276213cc1db83bd0b62199c2458f51160a3d52481c55509e5240606e900f049e133437048fd8ad22c2a47dc30f2aa523e67b9930891e3311c1bb8c3891df2d4c9c28b6691d31afc13a48e19dba057c82e48dfa212331a46ec15f02ca059c7f048d996f22e5246bc63909b20ba4a3f843091ab482c81d48cd919a410c2488f52919b124c2468f50919300cc10b861b0815231e25b85df087613ca462c5c5049d051e02e814691831234a8648bb951e0afa45bd36509e105fe0bf946a91530dc40e8836a84ff50240aa85e304fe1cb2446c377186d212e08094b290134dcc3b6c6a30dbd09fe26692970ba6165c4f941558e5a05542ca859b252d055647f86e50dba1cb4389870104fe1a8434282ed0b5250243b685930b3e17549c9880902aa318a404ccf319da33245728cef02d6350a3b6c72d0e261bf4380827f0dba1a8434286e505da16a4a0492970ba6160c9c9868124e63c3c3b688ad0e7e318a3b6c809109605543b68d2a82ab1cfc61781551169212ea588cea90132fc46a047ad80a601ea13fc6dd0dca1a7413f94870e691d9686c84028cd304c47008b268cb717d49db45618bee1a9439289750c790d66425928483370c5c13a41558ffa4daa070c09302620672010c021010e02240cd87ad01c21d94aab83590ac2055448f892f125a29bc32781b1125622ec2fb9005297209e4474415586b21d94070802102aa29bc4608a510c9e191452541558eca4f242b083572aae03840cd8155004115861ac85611d8a22dc4c2456186b21d94aab80e10f5a066c01080cf019a021c044891f121e24b42ca8a6f0b324eb445d89c1200a231433489131b66385c1c286c286b3066c01480190ae615841ac93a7027d15862b0876501c2008476289930c9e4f5c4c745618ae6158432d83598336021c04481b10eca555c07087ad06b2223232dc56106ae1d940cd93c900420384aab815582aa193c9eb8087011206c446e8a85271a24022b0c0e10f5a0084404865b125e238409d859f14321584534465b90121d943d680210052006432d864f1152051446086451411230611e8764915322a449594c5122922a609d88c711ba08f41fb8bc4901304941ab876500421c2c0148019031605ac09f8141110e1e8445485a10ae6555c01088c103c62324406880891934f2449a48c18e1607846d4476581c200843b2865512dd1d969d7802082ab021c04481b111c2241480240e182aa066c04388c90b3e03845068089036204ec3b2955711811d9601081550336021c464859f01c228347628089036204ec3858d890ebe22b43b288c18ac6284a3b2c021011a022c99190ab0cfe27c43428715119a1d02070c1550336021c46485a50b3e3b1404481b1027629bc010876511b203846c488c1135226744d18d1f135d) (q (ReplayFast.packedGroup 6 0x167c7544af586220ae255fc03917c12aee264911085c301b41704975835225d20e7c07f2a2d06260e78188874f03ec1d34a9f8716526a146c32d05192a4e7658c1a90db0e1c4364a8f8036456a2b8c5711ca12a166968d3f0b6234e2474c8e904e520c62c688309503117c425413f80b604fc2d191de94eb07448e94a6f85ca19dc5184a69838a1cf47f94a6794ce110c21d84351e3d299e533844f088e3c9a533d21908aa3c6a530d0b502ce3b5252fc68b2739297618a81f30769294618d95388ebb11ac3ae84689127224c3954a4b89b61b0a523c65510fd290e26785c2946f1c344894a2f97e21fd2482c2650dbd14861f08521025a4b5a3d7c70d25b91ea61858ce68eaf27bc20b836a82ab055457f45f386422412192c3251cbe1a4473243258d121a2c72e42f99cc639ac3438e68844b0be47854127840e0194153804300fe1ebc2f987730f521d5c9e98225064a049c5934a278d5e05c250cc70d0e1e3482509c5ff0c060a72506c2390c8a3c3c9e28e18941315a46d14a0385ca1b122b8c5710aba15a468d48afaa761b923cbca03115e1e5a502c083267d2806149821c93fb2c4c49449f1a1c641a40ad8ef293df0b9c12b439783a20e5a4f2c47319c619aa4e3c9c70ea12786385935a93bb139c87249d186ee4d324e6c31507691ae639285c50d721d324e4c3f50c41271e1d883af25261d3a4e0c3c9085126d600e802f028126ce17391b2935f031c8e549a9827204cc65749a380ba10224cec0f7015912262cb84890961264e07e93fe93231c943a8498fa4661d42167c2cf05a643824c5c4c90901261625f91e692ff030406581fe92f74f1496d836a8487090c8f94977822a060a4bac0f712df015405449679866310a4a5caaf1c91251e32a8392926b0a2c15f46d389ce1b4a497cf0f00be4cc2496c2370c8d24ae34f874e924f0c1ca9f4923a93a0d6c79893ed20a1247e18886e489cb1a8c2724915a4a60d2230ec5f70c39244e0f092dc921f0c34137490582562c9a481c031003e04fa470c8e1025a04bc55f48e1961a04ac5f648a7944e229c2b4856f1b2d23062b48b2e8b830234269928e854317047da8f9d05423eba453ca271bd6289c2b18da0913f227c91d86cd23b5227e36586cf23b9225e2d58e0890eb376c2d88e0e9093384c6078e2a9087071ca83483183a61412409c8131fc60594760481382be0564756481186220eba407ce73138d1f3e03f82c50546497a3dbc47314be15f224ac473092a45021e2d057078a19ea3c6d23111c11e2e19581332119174e0ec85d28d330a2c3404241848204f41a440a781f6029a331c1c716664d0c08a8b7a8cbb2abc39f45c385d64a8a2e0c5c123460a948a145c1854e0a8c89e45bf83a24fe228dc2df0db60c7228bc0f1272d112e35e86c509aa1a02039c327069100fe01f844b00e5107e26a82df0fd10b6e33b86e8829719dc24440b385b6095a003c0071e761e340a580b287d312242cb8482800f001c98e43b786da0a72198c6330c761c2217ec631281d0b1e3a386750e1104363a686fd0cf502f60dc8812801f12ec16b8780800f1a6474b800f0866001c0868f4e801f02f47a9800f09723d540eb8f3b039a02ce0ae8f3e801f003c79f80b31e9607540ae8f3a821b0364062842901db007c03d400f817a3d4c07682c7021a3d0c0d9800f038e072c74b8f3d1e96020416993a281db03b4078878a858f188c0038f4f017a3d4c34c8e9702963cfc198845d1eae3d342ef82fd000e3d3c59680bd1ea604347a180650366035c7a888cd077613bc412882310424dec40a884d29f211dc16682c71e82199c7a28f4704220ac414b4331800e3d3c06c842e85fb02143e74007821a3d0c17e8f3b03aa3d2c16980bd1ea6072479f80f106623a5c21f84b7000e18ac7ac80bd1ea60bf479d81c91e7e03c425b81cf1e7a02040d9810d1e8601940ea8f4b05a6213441081d71eaa17741988e97087e13bc24588130d921e0c42180d901ae188c36287390b7e15cc2ba8f512722162c01f8f4c86630bf479d9423017a3d4c25b82fd1e76073c79e8081036604347a1806503923cfc07881d51e960b4c3c188430f024c940eb8f5501b2035c21988130d92150c2e0842125e61ce431186c51eb10bf605e8f53096e04347a1854702ba3cfc00781c703963a5c79e8f4b01da225a05ec0bd1e8e1a643318e96817b3d5c34c8e9702963cfc0868f4303660b1c07782fd0866117c2308f4f1e9a18a41dc83e9017a130c3db8f551022075c20f85471e750bf606c80c505fa146c2ce851685fb1a6474b814b1e7e03bc0868f43058e3d5c03281b3018a1b241db8f410662081c936807b0b86188400f89cd05fa1f443e6933b109a4f0405e862324de3d3a17ecf3f01de04347a182c711320bf47a581e103a206c457a43318d921a6474b926d1eae170c0868f431e82081c176826d0d323a5c0a58f3f01de0b1c7ab80c51e9a012c21b8f4f00f6007c937862327821ebc3db933b0f521fc43e882290cba0bf4198872907360d523f5c219053909462ff86770c7d02f605e810d1e8618a412847cf965a3d423c6d1f51d2d043634c810c8f173cfc0a58e9681671a6474b814b1e7e057479d8f49039e098c13582691e7a3d0c7a38f41040e03bc0594699a3ea059c0e48f3e821b043474b465789b210c22d9c10323ad) (ReplayFast.packedGroup 6 0x1c1437e932306e220c43a6482f8a9a50242ce859f1432221c417856910a22bdc09685390a46164c69e494d8efa1efa49fc2e3125524de00b94a31cf6032c9594763853a1ba4171874e8c231d8c30886d4879b350c32084d71381086e171821b079a5452192d323064a539a483c0170d3e1b74a759367021a19ec8ab86fd125523d618794ea9003200493b8a26879b1bfc1e6858926a523ce35a82ae90fb488490e857521a921661f0954690a334a468b8d4e8efb005c3be47f9802e35e236cd44f0ff248d2192c6051c4d09ee1928d9681ab1abca0240d386ce061204ac043054a082404a936104f5034600b813924b102463248850802f024447f801681870ee41f240b586ea0eca055c3271d1101be360874c80d715cc2404069815606c2012c2351fcd005e061806f004a01ac05a87252992005c03480d501a2275423383d301a50346037801700d215740688cc1138503562ae8a3281a7009403580b50e4a030c4b580d19e3650ac2ae8a2b1e862dba061c02500d602d4a048970816b02d4048cf4112e101b611e8f0e804b00944b1406b804a01ac0368dad127d01b64ab856f0aae28e2035c0170f0a23cc4e74025939623d44ae80252812034c31180d50d8a0244036806b01860344838862b214103462a3894c818701bc036806b00d23cac0af906a812319244b5402591ea024400b893701a6030c035806913ae29f4068802503d2255c6d6831d136e3afa068c06900de3cfc00b89d708d2137423383d30bde188c03680d104de08d41aa40d185da0c3c54c899f10fa1b62012ca7d0bde01a449b806d004a09bc1768a2f0749009653e890700d201bc79f801713ae119c1e9893701a2030c012821f2a160d0c30988590ffa513c54c8dad040201ac03488dd1d76056475548f5812201bc034893f08ce0fdc47a8a390aa2286a47ac93f139625ac034806f08ce1cb437e940907ee52e44a685510186034c18e8623144223d479d49cb927e23ce6d691029127485c8c186292411024679f80170e2e024453d8a150c9e1cac44a87fd13f2272c449826504723bc447948938c9e01b40348f0f04de224c4e94ef1926e01ac03482f31d7e513a4fcc09113f2157451549f980de01a423383f713f1224e176889294f729ec6d694e294f7005c2ae89c2942b005c037806913aa29ec23383f70ad22852449c7170d0e224a545cef12115267e32a8649151523d64cf88f49e871954a158a2a9b5b01bc0348dac9e770354069806f00d61ce434586c51e753cfe79f8f418aba253279fc73512e132961938ca493f315a42ae89f89e7b1c1c1a34f3ba0fa151c8e8493f802e24fa05ac0d501a601bc036872301693cb61fb93309e4f193c4f0460f8bde192430744eb8e1a13aa78dc71912993c5ea4b89c69e1b19ec34082e52a3d3c2e1718b7898031dfc82b4bff8dfa41124ecd105210a056c78a418d831a27624e2c089223d06364e28193031a3db25facbff17ea3002780c45d1bb93bfe3a683989dfb0efc22e80c908513bee03f80851ef51b9e38485898b12134c1e644c58d121b9a210c4c508413be6386870f1b7d1c5638c87149def12d424784ef26ca026277ac5470a8a473a778c5450a8e4812776ce351cb6395c72993fd1c393bae2128b609dbb3b7482d80e51eb93b7607780e31ec13b5e76b908f097e424276bc4c3097a4262296c7090a5e14b401a4ecd8e9e1752279c4bb0d9e13ca765c10307560c72760c69909aa1efa75ec5110dc13ad69258ead9c8a381c2a58dd09d53181c144867c9d4f0a2c15e4e9d89aa538274cc1810a5e048a01bc0f3089200da71bc08b29053056040927a97eb30542dc8bf48a6b14d471b4d378b5e16ac69b4e97891a19aa744c38506d539c6031806520e13996034804f2a6938ce029840a973b2e6c5d18ba5266a2e72716c0e51d1138ae70985510ad23242709cc730aba3202707ce631cd6192472d4e019baa158c7244ddb8e9e4a4c3a84db381060b143c04325a486155c6a242f9864a0be26d1c08300fe3ea26cecb0b274a0a62122c24504624fb26a8cd5129a1365e9218d350ada37aa6b2c5430a8a421a6a5c70d0e6d350e38087050c7d3506292816b13c9254619089509a7f032406c81f89a7313542c54d2d8c9a17bc8c84d2b85120872690c71b0b5e1d0a68fd2cf2069346e1fa933081231c2c04848a381ce228a688c239061e188437283a7058133ce0e5898e99df3abc0af8fe499db05747534ceb85d60e52673c14d05750916122861899c70d547fa4c658d6605c2122cf31048a1882563c23118c92b165638ac495bf08ac11b8034958f2b7c5634147a576051a451c48f096a228a668d541025a04ac5f74bed82562fb2664c37710564cdc3f186f326fd30e673e92dc90ef460443b91ae95bf0ddc56f4c33a026536c8324c1b983643dc366912898371b4436590fa97db07843fb4be18ad235925d0c71b0d22352a093c207024e5182579ce45294a2d12572cae503d22bca5cac41704ae0ba4a784b7b831a4b621aec37706b92de638087070fd5047e08f81868e2b1c546494b679ade331a24ac5ab09c612525abcaaf1c592d4e70b92ca9487041452148c781e2231a599c1cd270d2cbe25d93b0961b13448de4a93952639ea436c0d710d900160de8004961712f474c499380d2264a20fc08d083d146e083851a95ff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x456e3b5868d06560d1a8abc05d08cd1566454855881430284a4f464387a21bfc321514384a6087232cc8a90cb10afe16082bf06020a7289ed28121c301742054fbb8e4a3eea7d4c1fb01fa04147d48272a0ab2c5418b90e120a93eee6578fba9cc3166c2b84e59847601741a549a39eb21f0c1a54409864e10244d1823b00e5272e1c6838b139533ce1c6939313211fe667987508a570d34383852b0a521fe26b5c9e10ade35aa6fdc9bf08c515662ac836a9be7094c89e4a499cb2192c730454f8a9e37ca15bc2b7149137ce6f9864b1bf5218e2128466802b218c00a513d850e087278bcf1712ad187611f861ca26f32c43258cb89dff31fc2a78c8e9bdf13342678efe9b7336e42a78dee9e2f0a1c78b4c7998fe195463c5129899e1b0a88fc3f70c4144463939060a2131c0c38286fd0246075c0ea8750980b117c602492d814624b27b7c46908d6109420548fb861e3dbc47d4fef829a09ba7b7c417046a410a115c01d0456532a478c031003615944eb828302f6037246dc8f119791c66197838d02f60dca297c52f0b9205f42c8437d9fde3dbc1be90a48913140c4e483f511b64cb49af85fb09111c5e38b87189bcb008411e8a2a90eb21d42d78de4a2071c14194832b13aa186287ec31726c50f3e460864b11f906060c083ce9d330cbc74c50f7862e09d413986bf05d21b7a876c3f907da286209cc139047608b487250e98e52229a09cc345069604e450c50e581a228641a350e1862e2c541da81cb07321aa412a95092901433e867872921ab166c71550cf8ade29a62ae8c86898f131c53450bd84f243a21cbc327254242f41cb92b8a17b0c9c9508a3106d542d606b8297215937061948dc0a15b0e0ca4750a18dbe0ebc3728a43076932de65b8ca0a13704ac19d4ff5a8ce3fd284cc9f316dd42464328a90a11f28ac30d8705048d2fae47d8235061e105c5f582c08e331c64645507f812641fa7fdcffb0571423666092daa117249c12b4f1181ee0af2718d23d01f60af222bc4571e2211148f44e1f81f638c2561cac31c3d40660109018a10f11cc13c80931f5541fe0968006a0fb050c0034dbd9b7a153c6f9507385720af42cf8e30a0bb0084549505b8f8601ca82ac399018e09546dd5051995e18fa821cdcb04dd406680c80dca083195c26f874ca05f1ad42405029a0c20502811c7b30dc94086460864f2495407e18c9538a033215c7c24bfb8aba2fea809c35b047e00d2807c0c701b61462806c2f324a9402e97a92d10a31401e0fc85ea84873d6412150058cae1192801c6a10b15400632b86dc95d707845754ceb83a233aa7fdce31057920462d58e3c8a13533c48f8a43102113e628484f901b936662ae85691b313fe69f5804d015a02bc2328c03003e195a7fad3eb009a11aa6cdc5690aba366a7f9c4cd0db93fb642b826e9fd70c3ca1d4fe5899e1b6c28789c50765383629a8e0c9fc35004a88846a9f77255c3844c13818a304a7dcc69d0db93ede2cd85950b95149e29387089f6b0fe4235804f0a813ebe27e850f01b93ea617e86e29f3b0a1c15c4f87933e1b722f1c5e30db93d6609e8f589f0b14443724f83861e4d8a504c55d14113dee2ae856f1bd93de626589c09ee713ec2354187822a061a7b6c56f0aba37a27adc47320813d6609b8034921f01e44874197832e0db24e6c1f713993d5e1938d8b069a08ec95c93431eab04540a046d38d121b4a7a9c1cb25e207ea697ca850b5e16e46974f518d621acc06e4f4f9e9e30fa3bbc6b10eee13440b84f4fa55a318a7a6d15528d5203e049880e9e971c349cc421b8d3e086c4954d69a80e35a473d4c558b2a31527a4c173115d3d1ea05857e9e8b09e45f448b198c21574629421b84360c92331c8b10e9d02ae33180aa9e87213c4328be8905f5024417827a9ad307646b4838e9e830c0418680dc905f166c4174f3f8dd20af26cec5751b393cee1d58dda891b3cec79f848f091a3eda79fd1e309263ee279dcfbb23de12448f24f318fda3302708c7511c221d3a795c71124c13c6e2d585e09e2f094ca134ef184da1fa41384dc1936a0d22055c385069a02aca988dc102fe0c540fd4ebf870a329405546638b2602ae1c2946b01560c9c1a695311b82052418286629c6f03e4056482f98a250244174017802e38da4e2c01713893ace00b8f168a5b005c2964ddb802e376a56fc01715bd091600b8244958f005c5634a43802e290a53ac01714e9271e00b89c6915f005c4574857802e215a121c0170485245600b89148b83005c2e04caf802e32ba4d4c0171351139600b84e49c5f005c989441d802e10726efc01729fd170e00b85c29203005c4804dd7802e556a6e1c0171e6136b600b91929b2f005c9da4d79802e548268bc0172451159600b85649983005ca4b4b6f802e4d1a54cc017201d29f600b92929247005c4914a7b802e541251cc01727b128ce00b8dde9457005c9314a21802e4bfa50dc0171d65286600b9252942b005c6eb44f7802e13da3e1c0170f8527e600b8dc293af005c71749d5802e4fb24e9c01727fd273e00b91d29397005c90749c3802e4ac24dbc0172031138600b84e082e7005c0b942f1802e0bc24cfc01722ad25c600b93ca92d7005c9dc4963802e4b124aec0172521037600b80dc89f7005c27d4035802e00d24abc017249120c634f87bf0516) (ReplayFast.packedGroup 6 0x37427d842708d10b460cd8bcf1b161c04382859b0b3e40a403b82d1069a09d2168cbcf1b161c140cd834d2542166c380859f205201dc8d1915b05a20eac3c642d1860a0b441d881f11ee5066e1a6819b068e1c0439782d51327168c45342d585aa0d340cd9343007a456c7a9919304ce466a1a7c2670eb90b561a6819b22b600f41d782671025066e1a6819b203a06ac1a6819b162a40740e58317007a08d454a8341047608b45e782d50dfe1c0c4ab902885ab07ec6a38fa900f223a20cdc34d03360b540d583b484331814341419b8336086401e834105aa08ec0a08115114e00f4116834d069e0ebc8c991992552264c1b8421983360d3494388a683370b54406803d068208b411a834d0a5604dc4d1819b11fe165439391930e12181410c494b97e2395a0cdc137101a00f4116834d0336268a451c44b1749066e5e7842507da14ac11d85a108ce118c03c825d201e066a424cdc70ac638ea2bbcd8d1cce2cea225cb491ac2203c6c942d5807a0b54133834d22b606ac3c642d5807a0c54133880d047a08d41a68bcf08961f0c5478119022a212416a946b0756286c268842709ae16442bb42d59092112c1a688a3250e0b5421848a3807a2034225834d045a08ec72488a690eb0e0ca354849807a2034225834d047a08b411d8e4904ce2f3c23384690f6312a4205457793b215dc78987b1109219245a18ac2909321d471085ab1bfd1ec63d886491c191ec643a8e3c8aef2124789447990ea32f2225c03d04ce20341a0823b179e00c40a0852b07da23fc152c467084a0f2c889419b806232bc3208d2f0c86133c23c8518807b0d345e792a106960d1440687010e0a0ca40cd8e65007a362418b8d7d039609b44f790550d4a3baa01ec34d06960d14380880d03362f3c03c803d054a3acc1da81ab239d0b36557894b16ae16ac70542a5869a0b342d182a4859b0d3401e92a1232500f601e85a3069a0a961a287010e5e229a01ec34d25420d14194830506160a541a587010e0a20340cd8e65179e01dc03c8707114a43b401e89c707123acc2118f330b2a0f442bb8f22807b0d344068bcf033601dc8ad834506962294876830b268a1c0438283291cca2d849508305052a098439791030e0e16842ca85cb023e46c42258dfb07a2108c3d88ef1036600f48678e0f197e2abc8d4403d9ce200f417c82a5186500f67b68f7b007a0a9434586890ade38e2152d19d247e488c8ae91c11fba0b3402582a5114500f601e8689247137ee5968dfa986732fc4b28eec96c310948e5419b869a066c1a68275069a0d14380872f101a30cc79d8b61114d30ce1a6915b0f192d861a6830518660d14194832b0e0a1c1c4068bcf134643b4212846516c20f4489484cf08f24bd2799c7050e021ad43a684d30d053c8e269874c9e3f39bc9534d4d8e1a3352619c34504e20ca412b42d5a3064aa46a642cd85aa0b348e048d58aea3cca227cc3302c23fa2226c44f08b211342298f1e88af510ca228456919b286c9714455919a235481c444f88aa113c2238f3688ab3c8c22a921e94871b7c1da8a43075d42b62428bc9049d2f96a6d8ec8843342d410c8be5215a25da85ac327155642d44bb45298e0e14a47ac83489cb3496c3404de99cb202341e08e488a131424a1c4bcf9bd2166c5e74d55a6be4d225e7cbcf04f7463413d4d539aaa354a8e7d2a90769392650c8e48a31b490c8c64f3d9e7a15028e5c2610e9546f60af9068a36f46dc313862923d946de8b7862522f146c6225867c9e9b4c7c7a651a785ca0a528d2c67d0cfe02343be434f869e0ed28d1c05d205146862f492b48a133fc42844d73893e35ca8cfc031003e0502721c8a50695355e1938073155601747aa4d47818e035c0fd4d379d8a0c9c2964d2f8c02190472183d08fd702a406387ea950b34bc5428d371a8d00ee01d8039000d35566ab8d54a33309cc4f783aea3270ed47a983ae88af510ca1f443f88ae10fa8c6c56d0ab637aa44bc3fd0a2510fe78a91f7087e47aa424c897109139267ac83469bd32f3c2b84d619c92078c5a44d559aaa3582607cdeb03c62c5a424cde91c8e16e44244897981e225c424518381b64c52101c345068e016c101517f85be1b026aed1ed22f218a48fe4d539aa635725bdc55d1bed0d761ae8b7b238d45f63ec89e086270c4c05493c685d30ba43a751658dea14e28b1c3d3297d22ee045808711760af25c1c7010dd22e0c3a751619b86186a847c8570dc13fe61b888a912ed3e76019830f15be3e725b5c1e316d53cc60f08aec9e17024c7de4b7987e22862189c0c706262de415c4d039a062faa1dbc23d2792423a08ec68d263a455498f811d005e035c1db4efb9f5e1b92515c247145501a698e91550ed603140e480689a0734443c5d3c90f16091266ed4671ff12ca65738b1095db2bb40f48b2884874f24a2e82310c4210041214ae995d2078466e8d0291e300a44784ef9870a3cc2279c0f309e5232610788c88b5b03c42d640d383a2034a765c2dd1d9515862b08a92966704145994dfd81023bea6ebc70b1df12e0e1b18f0a81d30d9c0744a9f8e222e0a53dc06123611f5670b8a7a8f9f03943e7451781ae2a7a146c02b051903be07787d4837306e428b48c9803a23226cdce171bad35e66cd8dfc8b5b12dc2d64b23aaae35e22b2ce170ac92ba657481e91645)) (q (ReplayFast.packedGroup 6 0x166c5104a0184a62802602c3271d8a17fc11a943b0f7e0a2c18688a91ea1288615283510ae11a0e3418c0504dd1a0e2ff82530f4e18dc5108682980b146c3204be5a9220ec2227c44f17ca3ada5edc2a506a209ea5bcc70d19652d867628f5920b52d5e15283510a992d0e4bb911c961b495c1338f84958745348d74ab9a19e331a494c40116f11b0e86780cd019e1b0a43bc92910ed29762ff8c651cb10a96152859f14b9282e882815d210928266bc8eff14121a2c5054aaf81b6549455c4a0b9dfe36644a38a088d871b0c5054aa381b6336247ec8fd0dc92a6e79a82eb19b1282e0458391152e24244ca8aa31536237c505437f86fe397254ac2710aa2259a547c6270c4a45ea308c6490c21292606380c90d89148630285208c87180432148c19492118a1e7c3cf118129262678a4894bb0a942d18735114d259e4b38c929493146403c84668d2f19dc14d44358d2e10d490f843b243510d622384352455286663c8c809137226c50c49b1aaaa0ae24ccc999136236fa50ccce11cae342c72d8bdb1c992766a9e8dd084e3320c6208377186102ce13a80b304e1273637e8520938f433c65d49b187b60f7c6c3499987ba0f7c6b64987868e1c1438087071e7a37a478642d185a22e92152c7350549258611e928891fb099c23548a5a3fe3a42152c2a51c5520366b792ec85cf0b9c70743e98b2235cc6ec83e8872f07f41cb43cf879e4ddc47e447b83c6078468343978e1a2ba473e42a58b360a921a2c7032ac6255a152c345047608d4116880d007a11ec39a82a504ce22941a38137130e3b144ab85950dbe0ec406b8961072d24a68d791c905463f12452c3411e7a118437242a592520d1c1528ec511490a967ac895707da0a924b0c77d0d3a444a23dc03d068a08ec11e8235045a203423d807912c20d1c09b89871d8a3d644ab85a107da16541d880d701b21cd41cb85190efa118c38484250e4d261e01e839103fa16542e58735219e237c1668ca92216155c5734961843e0d0479e83d321da008494f896088f70d14406803d12520d1c09b847a92530c9c1a088a521da3cf2398c30f1b9d0d162cd92a1007a20341a28705208a1c043988391125216542e58391219e237c16691e12402452c3068cb2925343b401091e11ad6237a452c3910b2a2292406c80d0e6a15c2406c59b1019229699080cf019607f42e882251e264e044c393071331203639a827a900717bc3ddc70d266514ae547868c8a43499c33d44f78b2a0ec2265caeb188d11ee34681fd0f19108e06b80c506390ec60c1911c869b2294027876b0f1902469dd89291cb900f6048803d16fa435209ccd790c9202ae6fa85511b7d00f6055880d01222f3c1a6803d045a08ec211872522b611ec872813921ee4664182831507624aa43c6447b88460d3423d915b0e020d1c01e81ab076a099c3c6447b80620d3404884230e020d1c392803d047620345e78139028243dc1f685a108d611ec23343b1998203748bf83b1039a1d4a211c091069a00f4055822d047608f44068bcf138e0e1c1c48423006a39248728a1902720d1c81481192586132c27b8469084e0cc4660831504e5132e9e68f6f08ce3ebc23dc4cb2015108e211809116fa264a211c34d007a08ec01884230282456c5e78091101a04e44094423869a2f3c048880d007a02ac09c89c707120e1c29583ed08f60d1c2d085950e0a15dc21191cf0b9a1d3487b86c088470c5475984230a4115de212852188ca26fc1e8447b979e0fb41a083c908cd086635a847b0cf504e603c8267239e33041d740ab807a08d4116880d01220d342908701068e02ac09c8ebf14ba26c43a387bb04323302055c09116fa229c01e823501220d3411d85210e020d1c055822d179e20341c081370b421c942bb87470f7646922bbc3b1075e4aa413392f50eb9086623d82188407080c5d1452181222df4453834d101a00f4116823b179e392429583ed0c0a1c241a08540891b35bc3af88ad0f92131472085b11c050e0618b90a085cf292432786551c9d0b466c98e671691066e5cf8b411ca6380c6e685211b1d02460488bcf062e4d8c0cd4091869a02440cd83470e021cbc86a42039b2237445a28e570a42381a048c19b0b3e066c168880d0b360d0411d823d046a087c1a689cd179e050408a820304ce0ebc1da873506ea07740e5848d06e20e0450d859d04ee13ec9e68463084e2abc5ce8dd705ce330c2bb80911b0e399c59a448d83360b442cd823d069a080c13383b50476050401889cd091a2224205448d85a2066c1a6820304ce0ed42f4848d05a2066c2cd834d0406099c1d79183179e08ec0a08031100512360cd834d05a2080c13383af076a273440691830b8608d411687bb0b3608f45e7873503ba0dd412e8d55180a1904a9b90cf0b261232262cd6f266d12365868cbf096232045bb855105ce381c6d384c485cf382c6c98e5b1baa14845a4420385a208ec0cd822d101a166c0a08115046a0d346aa8341040608f44e68bcf05ce3d5c1b6837110ea16741488a1b09f64f3439a846509a2109c8cc83ab13b212346c142e785a208ec0cd822d0b36050408a8235069a0d0454a83af076a1eec0e5945905ce09ca557cd791dfe28240488d98952b0b4411d819b101a166c0a0834d0682080c11e8bcf060a00c43c681f109f611ac2ce840a85ab) (q (ReplayFast.packedGroup 6 0x47fc324868b21a64902294c7d9113a408439542d192ae444a10ec8a110a64b5463883e122ca4f9a0edc1db0b3e0a941a8899303b70a941a890cf198e0b442cd803d054a0d440ed90cf043a237c1c883970a510b461528351219e0b4470585511ba912361358ce685a300f4152835103b6433c6eb821d11be33dc6b082d125ba1a240f08b40851b078456e421d843a08d41528351064e0a347f38682851b087411a8327091a0a940398ec5007a076c619828d27e63d645a1870b08971094320826308cd0a36152821d046a01cc193803d03b60d446198dd708961564141828d233e15dc320826308ce11a402e8501081515dea489495002e44a4803428da19e331c146837506da3d5403b9156891b180c6f9444b843a08d403982a50896097c31d863320520154160444b9866109c152821d046a3b14193807308960a0c1a890cf0156375c09288a70aee09bc7a0848d06ea05fc64e8abd0b3a31c43b08c808aef01dc03c8a8102820374478939321a217aa246c03d054a0d4410e823504de0bb46eb86b0851b433c1468eac88970dc44548f551e82108a146d0cf0919087601e82a506a2076c86781ef043a09a42258ab911be09941a1870d051a166c294c48d19850a3686788df07222ddc67b8d6105e60a34812444b854a087419e825b045a0d0c10f81db18660d4401e8ec525722b2c0b4915505b2035c5578641084a1f0c74c81210baa05dc4d781ef219e112c2d085410b360f4c1668c9d18e227a465f444b83de433c4538c810bd6140458e8c71177a0f845ac8cbe85b328c432c428d82ca3c1210ec03d054a0d4410e85a3219e0a3416c425383c22aca10ec03d054a0d440ed90cf051a237c36181ef0e1a30cc10e8707067e094c8768540884701dc137425396ee33dc8ff8d60843b00f4152835103b60a343618c3306920874129826308462d0c4318f58843b0d2401e90cf054a0d4414681ef0e1a0874211859b11be112c320868505a1112e46f83911502165438a4423a19e0b660f7870d18962ddc6b082f3084508761a4803d054a0d440ed828d0d8607bc3868c3304de0bb416c8423026e04f4657821d006a16845a185290b2a15da211d0cf11be1ac2146c1db1c4a112a0f7d0cf1965034601e832700e608cc0f78255084601e40688641155e44a452585ea81a33b1403989a9064e10942138a8101a217ac9c9828c884700f4193807303de09bc6328d55084611a42f58ca5084e1752225c03d03b60c9c12a82a500e60d44619844b06ea0db40b486cf219e168463885950b360b3464e8cc719861edc65f46cf936a2aac7aa807704de36bc6aa836a889700f40ed832704aa01cc61986cf026e112c320870ba92213da225cc3303b60a9401e832704aa1b3c7628073026e04f438585a11fea1c4c6578125219e0d4421284271eb21ec403c826b15020a342ca859b272607f41668b6508961d0c456894b113e251a3d8c26f084613da3bbc77702ce057476147779dbe057c82f470b995e149c5f290508d9f01cc193803d136a355c5558f5500ee11ac632826e84ab09543e0865883b70a940ed8351073f168c71542d1901a331a0edc39f186600f416882350ef230141a483910e020cac3bb87b121da16842cd868d0b2a3edc0fe811f03b63d041609553029a0a1406e80fb013a119421289148d67499462546b1a4ca33da168c2a518661ec401e82d107220e7c2d086670c460d442ca8ff514021b3c116823b04ca096c38586b30d62496c43b802112ae15042c58a5c8e17096c320927714b91b3e01e82a506a20e7c1688a010d9e1a1438589468d9f17fc4608aa085a330cc1cf87b10b4217fc01e82a506a23b141938073043e08b411d826904b63d344ab859b0e121c4c36786850d6618bc32c82770b2a119c1e98b7b059a2de460b82d096f73db49268cb68d9f17fc0398ec50d9d2d1e2ff867d0f4e18fa550cd43069123063d3867c8d9f190421287c31d3249dc33d439f873e0a941a8813b0d07167c453439f854a30cc1cf87b10b42098c3418a8108c219042cd88c08d0730cc1528343067e0e7c13187b106a21684341826b007a1b3c500ccd911bd1b3e2ca83910d9e166c38a4947928e396c5d28e6b154234524a3cb7910191c560fe8ca90b96176a367c3910b361b3a385c7150e164bb44f08b7b0caa31344898b468d9f3db465b8f7b0caa251c90986cf23911a0e09b8ec514022d0c2cd8b61084a2304320453d8b3a229a1cfc2a5067e0d0c2ff8c33007a0e7c69787b1026e04f42d08d6b07da14f422d87090d061de463c8f589ad7119c21284270b364bd428c826f0182094c7ac4d2f8f6214fc6974cd98aba259a452cf6d196e19546b547b1854a0d44715439f854a0cfc1a18c331d8a0e7c02e8a011686467c3d888a496870fb47ac4a018bfe2802452c39f00ba3014619919f0816165c5a18468873f30cc2338c3319b20a9419f8c051d8a0d0c1a8803d084a34bc26e8c6504de0954198859b09f64a346eb817f06ea0e7c5bb8cf7114a366432a8efe873f2ddc67b839f1ac33bfc7484d559c0a44d2697c46b186534ae1f08c8096870a9419f8343007a4a34198826f08462d0a66ccc05054a0cfc1a18c3306a200f42358c6504de094c2338ec5084a3d644534c9383c2354263cc5ff04a634aa632c107226a367c18e4acb81b62a8c5654c3397b6) (ReplayFast.packedGroup 6 0x95413586de85f305e401e82a506a2165418e425580e6467c10e80d10f96438410e817900e6467c9c5421d854a034412a821d17b624140688179064e3b1401e82f90b36370217cc7571596077c7f6421d854a0d44730821c84ab09a4a44884b00e5087606882a5120a0a941a88179064e3b140398b5727e604f48d2877d052619ec7ac87271711076e55581df12ed068e23d8aee82f30a9419380d106a2433c9eb81db02f208d4187859f0b32009403982c11bae068c1b682cd06ea1314663417983b605e471241db81a20a941a883271d8a076c10e8235061e3e0c03982c100aa09544538f1705fa09bc2d0814c84ab300c371850312dd08760ed80d127ae05e419382a506a200f412a82f90d521a9c32c8a3104ee079c2d090cf043a32ca17cd3d701a20a94482803d054a0d440bc90cf03b6034419382550c8232cc21384251d8a01cc0f393f31eb204f4657914304ee168410ec595219e1c343ad8867197e31c420c8c9c83cf01cc1938ec51b822aac0ef8f5510ae108a0edc0d1064e3b140ed81e7046a0c3c1608073283a0154137863705fa18c478b902883cf00f419380d103b61aa432c817914620a5c6e0859b007a0c9c0bc825501a2076c3548659052e00cc40582a51462370460587130c8a1a148678351198e1654867865d17e632ca0edc0d113d62f6c2cd80d1007a0c9c0bc82550c820a9448281da83bf035c14b88a883b70c9c0398dc1233e2b2c214417981a23b1415290ab0d3a0a4c0bc890500e6076c5a1844b1eb1076e068869d02f20a941a89011114d05e615280d10d3a549c80a833281a30a941a890cf198600f40ef81db054a0d44068817903ce0a4410e8ab8852308f44e4878b297e52e411883fb0e061bf415f87eb1361087686788df04e22d944e382f3286a53420f3c03d03be433c152835103b608f40bc80d111be2f14a5a83f7157209c40f38d6f16ca2f4c8b441e78d122e7c2038dcc82f300f40688391054a0d440ef90cf11be079c35e82f9138e3184328921681a3077c86782a506a2076c11e832705ce08742d1829113921e2c06882f902f2398c7348dd5174a17d438791ff15064da20bcc327219e32ec0bc8375197e31c46528c81193a1c3c7ad41798e361d0445688b510d21ff46db8b9f16ea3a2c447827708e60dc40bc8b8e81a3076c11e878b03be0342148c2a506a2500c10ec2a506a2433c66381db047a087488f821d0522076c11e8073064e077c15283510a9e0fec1c9429183b608f4039832703be00f4a5a94c504aa1b3a10ec2e703b608f4039832703be433c152835103ce0be41c9805d0a9e0fc49f98b61050e271c6308add0ca20872143c2870521153e8678f5506da0dc41ba8277138e534445688691d1632fa1c9d27503b50b9e01e90cf054a0d4462541e7a7ae076a0efc06d03b700f4152835103b6077c86786bd05f2079c1c888df1d1e0b9c72f92ef1cd50b9e0ed803d03be433c152835105f2079c1c888df0d7a0e4c17389c68727433c46f82f90d7a0e44747889a85cf192490b41e7807a0a941a881db03be079c1488277219e0be465990cf17c632fa148c235064e00f432c8301057109c68678c4a83cf433c66181ef219e0be40f3421d96ca078436c41e78e1a433c65d864903ce0f0c5b241e79a1e30645b641df83b600f41528351043a077c0f388df0b46331c6618c4b04e21c343af88ad29a232ea138ce4d19262cd20f3c1db0fb20a941a882710d06079c658864b10fd09c6152835103b6079c3ec8f2683cf09c40f38cb884e31f6434141e7948e32b20efc21d03b600f4152835103be32ec66388df1986375c69141df854a0d440ed87d90d06076c3ec82e7043a00f4138803d197231240ef864b1961077e0f3872b112a1ff40ef41e786ee30ea0efc29f07261a4c34a8c3b26d64b644b4896d03ce077c92f42718522193c34583930ad209c2148c29110fd0b9e15283511bae08740ed803d05ce237c6b88dd711be32ec3af88ad29a2330a148d1370caa36e210ec3b10522168c17382a506a2076c6598577054a0d441738cb303b6320410e8073043e200c65d421d854a0d441d8829105ce32cc6eb81250b4a0872173c1db0fb20a941a88dd70a9e0b9c9ad454f854a0d440ed887f0c7619542a789d88c772864656864f0a9d0ec6193803d046a0a2ca1d83010cb10a4601e82a5064e14a40ed83510522165418e83b100e609a42cd860383fa180a1d8c2910b36229218ec3271d8a04dc09e83b10efa22a414982d0852300f415283270a52076c1a88dd7052201cc10f8269063a18ec6408cb30aee32cc56e812d0b3a0872341c2e713c118ee3ec89e10c762cc432a85691b8918ee6de864f1b710c760fe831d0c07113c6598577998615663248cba8a53455488e81d506d90c766eb852885230c9c0ed8c33054a0d4401e83430ab216741488593024a375c2bb8c8119662c7410e87611b050a464da8757233e09bc6328d5506da0dac7aa829100ba0c7442284648aef01dc7aa836d06ea28222acc1db054a0d442ac82e722fa331a2acc2a5007a0c9c619855904d631946aa836d1eaa01742354559807a0a941a88dd703b604942948cb319020c9c4da8757068630cc137807700f23d5488e836d01b24e4c1ba8a9b0ab2165c28c85771d5a07f43248c1b15d634322bbcdd70439156675688d91092)))) (q (q (ReplayFast.packedGroup 6 0x4f349c5857082d701cc1348f4d06a2433c01e8c4b0b3607f40c6403ba19e0d4402e8419015a00f4012803b0aaa047e148811d023e2c3a08ec51b03c204740cd8dab170235b46698abd08e605ac0498f46823f2b7408ec12d000e2d940498c708077433c1a8805d08321b24056803d0b360a4c0fe8cb30e1a047c8aa811d263e4c7434681cf01ae036401780310216312c12b8431043a31c456e837d15123fdc16793f3043e09a4132828113ce00ec96088a110a614bc1ee83d9271229ec1058e668a5f185491286291cb9047e01e90cf06a201742cd8cb3083202b408f826903fa312c0c6c21d18e2153c56e411f8b2a00f40fe83510526433c625821d18e22b741a4811f031a14bc2ac8b648a5f433c5bf827b0a5e0084876455981263e543068f8c8a9f2d9404980071d36055c7ae452f889e3e54890846118e2123c893405d804a106401e823d1e1e186c31086fd0bf617f4493855900ba14fca5e8d570282356480f80290906037429785a70a9e142c2e385ea8ab308f430d87050691153e3fc85c7251607e406088ae883310648678351007a153a2aac593114d153e6258cc319021c3c1f881e10aa22c5a296cab316822cec60c8b3484072d140f082028a43375c1f8451b96da2bbc67a907f19f911b611e90cf06a20d248818e50883302b401e8351219e1064092851b0b362de423683d08a37106429f927488db101c66143d183fa0f4220cc59b08da106227bc0731d321f0a262c5591965106601e8351219e02b420c8cc3007a0d4486784f688971314685844b173513de659870d098b19242038d0c883307f426284191b222e8c5a28af301263e52262c1fd0e1a2ba474140ad955238dc9a280ad015e09bc063801d04ad11b6012823d1e1e18840398fff0e0224a406687ed0cc5117e67f85571a0d0dfe275837e889708746144427a4ba4bec3a744258e6e1e8c211cadd043a06720d1caef199634040d18cd487a30f445b64253a3fe094c96e44199896101e10e83f18e6e1ff4a278b6487a32bbc67a81a3101d06160c281d105c3074c3a8409d813a097c160409d8d5e3aa42ff8725013a0cfc02a852c813b1abca9b8915013a0b842e49404879f26c4340867d003e40ba1e5cd3f13a6376a1d8d1b30e990e4e94091fa86671d14713867a863b115c41742fd845a3d64302803d16860bf413986df0dca29bc22f83d085fb099c47e84670a362cb433d42f9845a099c17c90e1279a377c302867b0d421b6c3ae42f984ce00f4233846b27162cb41e5851b0cf50b9e272867c84e31a7c9b3892b0e9a1b744cf94ea84370be41168025043609c417342f9804a1a7c17c94e726461bf42c1874c85f3249c92d42e78d3e0b9c10d86e10dfa4d74a7342718dfa148413894e685cf086c4c589cc85b34d74a75417983d205e2168c5ef0c590a6e39286af0bfe18fc357872501aa26cc3a742938b2a00942d082918d3e0a1e10d86fd29ce19ec138c69f29d61b749ae80331315086e34f821b0e99095639286af168d091e13294ea82ff181439286af079218f20bcc1e11559034612d9532804b05fc0bc823d01a23c3c9eb802505222faa0bfc03d054a0d440128179047a3c3c86788df0c361c141ad93d70c420e4414d824702fe16749f5827104aa2e945a48ce91b26024c7d24255987a2b7465f8cbb03c22e82123c23d1456091c6f28087158624220bfc2a506a200f40bc835b004a08f4787829b219e237c1c881fd02fe30e410ec1e903c22caa0bfc1fd16da343c66581a3217905e601e82a5004a05e41a88a0082f305e42cf82e7054a0d448678cb3146e2b720bcc2a506a200f4012817f054a0d440bc8ca914d205e61528351004a15bc01e8c4b198e05e40f483a10fe6493c4e88c9082f305e4670417f82fe079e655888d188905fe46f855512cd05e60f487ae82131654453407788f6068c0f48b2a804b03440bc80771a0601dc152832706a204242cf8025114d042603b80d102f223ec2d08077046a01cc068830f0582015414383b102f20a941a8919f02821824888407780ee168c03b859f054a0d44453407782f200f40f3810900da01da084c32712f6036c06c8acb05b200bc27b8dc080ef079c19380d1007a1a8c32c867500ee00f41938659052605e476282a506a20be4039823b05a101de0688179054a0d446eb8a2100ee01cc10f826526c604240bf8c81109231c465985ef07c24bf20bfc7d9079d042615280d1144201dc0398265265901de0688a2103ce05e4152919f00ee16749b1850b04d643848024077854a467c0928a2106a2375c01e832701a2079c351865905261a8434281791d8a07f4874821d2a5a228c4158849249e1c6c3a0865d06ea05fc6cd84e51f5e215c03b8108843b0a941a890e9007a03445108dd703ce0c9c35186590cea19dc34285030dca2adc258805d23463d54389836d06ea4bb470041e7843a079c11e86211e1e447c6e08d5683cf034410e8c0302f20c9c1528351007a09540f385a1015a166c17e8125120a01ca17ed0cf03fa07bc386875b0ebe219c45688a319762a4465f41e7807a0a941a88255219e087419380d11bae079c039821f04ca4ae437181690a06142c6388cb30e6e320452987a31a1e2e7c5a0846d1c81079e10e8179064e0344152803d068626d43ab8acb03cd095615280d1120a0a94068807305f2) (ReplayFast.packedGroup 6 0x90402a82c105da3d042e3899106ea1aca02ec5930b3e433c01e803b004a0a6c08e872500b2017411e85f7178a01bc8d1907680bb090c02e406f807608f475189291789016603788a70b460162037c59f00b3016403785a1114d01be01e90cf00b200ec012806f0e0a086c10e94b5067a02745bc832908be2b74048891305da0dd401d80250e4a1d3c3749552813b00ec01287250d5e1de4a9b880102e2094423e847f0139086e39294071cf61a9410d421da19e01b401e805c80db4f5c01d40598b3a00f401d8025048601bc2c9832b0d1a0cf419f83290e0a433c036805d10020a042cd8dd70ae2016423584670a1a0a342e3821d16661aec12982d4851b2644a0283750c72410c17686b284a70084227421d8e4a1cec10dc9b30c7d0166867806f00da00ec0128593007a090c02e880106520cf4140859b0ae22e0c02c83a70f6a4cf412f874a80b33dbc02c82be80db00ec0378593067a0cfc86794b500da2f1408e892908d901be01d8025007a24dc10e90cf007a01bc11a823d0213094c659406f843a0424037411f823e3952037c03d219e087410d8cb30e1a01bc129c70d023e117a037c06f069108768678025007600f4121821d047a08d402e42438e4a501c73d86a50b8e26cc1c783cd0a16520210ec59d0b2600f4867803b004a086c02e821d0e4a0d242cd89b50ec612348cf913d024a4a34120857108ce11ac3178331280a1d3c4cf826e843b1c942ff80d50dce289a02ecc4b19661c3402e421b8c8a00ea101c2f3170d00ee34d803a83471a1c9b4418786323af2037c125034601bc212814185da2fe208cc427127e061a01dc1190a7a00ea02ec28d00b9047e02e84071e6104662d0803a81573a4c3ae403b80760a940558119023d02ae2cf80aa8233168c055c03b054a00ec93f80ab0b26229c2ca80ab843600ec93f90cf0232090c2d3821d01560c9c01d93431ff209dc950822d0292076c11d823d043e00f47aa836d06ea050417c93628283375c67b8b9d201a080a08cc2430b4e0874055803b254208b419381492686076c11d823d219e00f46eb8ff91eaa05041b6811906ea0b1c8088cf704a6080a121c0ab00764a84116832702924d0c0ed823b1d8a00f4867821d0b3608f40fe89571ff21d5c29582fd16f2282c2258cc2843b15c42cd827a843700ec15240ab807602ac152420b933221420cbc70d25f9063638685b9182d061e34f83b11255049e340867b0d6e496a055cb7d015604242c980aa823b2a5c4728995121227d44688a56815702ac08e811f96fa229a08ec11d0156049c01d927f027a1dac01e81fd0076433c08f8187046a05241948313059d061e092952d189606345b2411fa19e25cc09e8137047a458208ec03b015649fc01d92eb007a07f48678c4b16ca2b7410e8c7101260d2c5548f88815700ec93f90cf0b36061c01d803d023a04944da80ab046a086c72140ab8156312c5b2820b18e1047601e90cf030e166c093803b25d60474661857119ba047a08ecc4b1902375c2968887023a078409687a115a9061e01d8960824f061c01d812706820ca419581970485049e01d92eb032e0a4c93f8126852700ec1a54197807649fc0c3803b05260d0478781970b361cc401e90cf06561a340fe803b059f330c2628a0a832f065c149c187065200ec97589868487050410dc04f0165061e5be821b0aaa061a10dc595030f061c10d806d00760494867927f1bae02ac6408c71110e2c741f0868e848323944ca89bb14fe295c0f08d4c843700ec93f8187007605240cbc03d219e04945b2952d0b3606341e8418780760d1a093caa9047a00f4867821b0a36330c56e81e10a4102463af821d17b101be659870d0ebe2b743fa847b074901761f88cc280972e046b68093161d00ee1a8804b132600ea025c59f00770d4402588a70b2a00ea025c593007701bc19f8125007623ec11a8351219e00f4120829301222de402e804a812308d412188a680bb117c10e805d0e6e4b743d18375032d012e3b58b79024a330c0c38cb3098a09ec21988a106fe214c0488127091a431c025875f0fea07f4638845f05ee2b741ec821d1b5241948788ee90222082453d4127882e243c4b7875f0fea07f422f8add043a244c1d28f95024e439a149c35121a90906037803b11f608d41a890cf1e1e330c4b982cf04f60a4c19f88fb046a0094120813713621df414484171eb208645a1890f12de1464160826b08d50b3e6618f0f0b360a4e65d8c71196634ac275406f807623ec037859306a2042209cc26b1b9501be1a8803b046a01cc867834906561a3438294b906521c04012803d027201bc0fe8cc3098a113c140cb83091901be3b1848d033609bc1808663071e03642e3806e8337095c4f782e882730d4401d8235219e0d24195868d0e0a52e4012803d079e246c20b904304d6180c38294b90e02166c661826b061a0f2c09c844e815b262c36e405d962e155c595403b80760d0c867835100ba02b401e819b0b2a467c2c990e1196631c40fe8c4b15ba08745b280931f2a3e343068f80833700ec092805d06a2433c01e8c4b19662d94638819b0417320458e83e115ba078496b419b807a433c1a880ad007604946258b650b36063663881fd15ba0874407403b80ba10640568351004a00ec1938073045a09a412381df02d6155495c81830062)) (q (ReplayFast.packedGroup 6 0x1192089c47b169a044c39685f9208a229a0b6d2730dbd044e23d8b4d0bf241149988f0f067a182c23e822f08b651442878461086613242c5808d1bbe16641d3817d154a202423f91d70e4e1ca408986db26e1044e08986c907662a540b6910d1dbe22fc7c5447fa8f61c9c439873482fb05f44048fae88fb096410793db172911ee5a693310992162c2fc84658b2a1d9219ec33d27aa1a7c26993310dba1b7c2c585c916450cf657c833c86af0d24a81433d89062c1426a8752852b019c04284bd0f0105b60b181671d5d02b657681e31e623412034c5a500bf05b422f805100be007c02d821100d2142ca458fb9052901a60b6845f0b32016c056801f00a2017c034952727150a568008464843701a44834177804a0d520b6c59f00b6182c219818b0422022c05693310bf20fbc4ea810b067a489c28784fd08b6118414a835729f6086c0bb8faf272a274c0d985bf03b241842cc806902da1b6c82b416d8d9253ac9ed87270d7e1ca423d866510be1fc43c8816d1d7242948588f6b215242cc25f90ae88f737f4a948a6102da4c2c0af907b20e23b5c76e944a82bf05740af8ee8867b016c05693310422022c23d821b24e60cf4371447b815a016c0458211266227548a286dd0d421b941338057138606c408982650f19016e2cf805b2421115ea0c93cf0db90f1622693cf08ad02b6119934a80d319dc056405b80b60a54712933100d2099c41f4069804a016c14a8e250b4a168c2fc90d9266224bc1e286a12576167ca00873500d2099481183fa80b7167c02d429584220a54939876d2695016e236845f00b6014400d85a513e6053c39a8265247a04141fd43d987b210dc2288ee288db1b94233c2650e69117e10880250491113e83387050d31112e18882bd15ea3b1c33f84a11c3d10b61f09463043e247ca678af525ee13743428277011e2fa4824849a884f1a1c308441d84461072212c2232385108e38894c0883b00945db441981ca36ca204c62921fd101e1b291b888033bd483c854320e90fee46e83fb02b2058c75d43fb91ba33b475543c9879241021f8cd6515150f762268f7908ad0f6688784451dc10a8632682a087a31b6c6cb43cfa55636921e6ccef02ca056476143cb971212021d8d46f0a81077e0ef818315550e3e06391be86ff2b940f181e119e103b6217842d019203b21bec4cf0d890d46314936c869b1364231434b9206506a1a4cf111ff50aee56f82ba868f16ac53c4341a68a38dc5548274867f17d49b4433da4ba19d434b929a86631c3c3888be68657139436e43298c0a05dc3be8adf014624d2193cb89090d0c7653182d486271c3442c430d9b260f846ea4035852200d2184d1a50d0213542e1430181ae036436342fd8d3e4c3c495874d03b213e217cc4d709b21d4a17bd2070c564602152c70d05490bce3ff930c85d31a74a6742d587c214e2167c2f313b90afe2b99276856f024c2398fd6854b088c92a429b8bde088c3dd42938446024c7cb429180563e7210cc60504310a365ff872c85030094a95425b818a41ca078c2d7098d02f607880bc84ab241ca75869f06220c2418d86dd1c5e0e243a793d50e0225c42e492b70521094e2fa82518a4a29e2121c3e1169509061b18a14847b0c449b1423b820248f211ac0e71ded08b62fc8681200653c210ec4010069086e1fd83ef147105fe34f94f082e335b40498b8082d753c482b829501b6162a0a4c0c50ad504f65338465105d04ee667847319b504deaab811c8267133c2668752823f3d0c9dd411d8d6e1ad406e411984f24be44ad936880af015c15b410988e6206a068c387295501666bf80591ad90276063830305c63fec15e84ad0dc102462698a2680e7324438f8cba80df2e2c0498d7480db1a7c991867b0dfa046202ec1070a2901662a58d74807735642444025804a2df401d403d9b6a0f846bf403b80ba166401e803b004a1c9419380591d8a01744d48709026604ec1c98531079201b40a4859f0a9a2104233406d80da389401e406d807a0c9c0bf803a80bb01742ca855480bb0174453803d064e01647fc805d136a00ec0128725233e4a3438485ff03b60a0c11a85f71d8a1ae42ce8cf3227a03742b884fb121e01e4319846480bb00ec01e8ec5064e009402c813d026e3eec29d8b0880b300ec0128725007a0c9c762934300e63d34116823501a2096c95c805d00b205dc3e1841d07922e24321405d807a01cc11d822d1d8a00ec69b860109ed016602c88a7219e016401e8073047a00ec0128725064e08d49a180d1257208b40ef87890e1217b4134821f1d8a1ae46728cb300ba13ec03683d308d501b66eb92fc80bb00f49a1807304d208f401d8725064e10244e0831c80b3168401e8073046a4d0c554816a807b00ec49d802500da1664037805d00b200f4048823525d607f41a64091807601b402e90cf143e2a4c01e90cf00ba01bc640870f023d01be2ca806d804a0174453805d007600f46b485a3007a433c02e806f00da32cc386882b259a042404e8aef19fe0244665409d80b24bac0928149065208d4867805d19661c3439b87a3057e023c21140919a0e537c680406f80ba016401d86af149e095411a81491d524fcc4d18eeb04f501762ce805900ba08d4037918f1c5501be01d805d296a166c6eb90cf00b200942c9803d25d6049411a86b91c86) (q (ReplayFast.packedGroup 6 0x2e25d84bc800300041df917322ea177487180fd020609ca000d175000245bc07c8f9f00e2438c07e8039001645c201cc0fd1de600e40dc83bf22e612e421d8e7f0206459c07e8ef300fe019c1df9173097210ec06f80c9018a122c249823522da457c1e082c50906199c03a932b27064dd4a0a81bf20d2452485d407585460b14033827d230a08148988ddf08a610640df81c32176046c834407180fe019c1df9173087601d405e80711de603fc0b0916680eb06e41df9173097210ec0388ef301fe459c16482c522d6457c03a882510464c9440a8773013645c41de848f0532261423a8549217615cc83483670311026e1df917301be031c33b82351d6244c41088a3105b60a7c1b38447013508d624584931d3a0f048b6407180e207740628354837345e40dc916701fe040c06283a4837301fc03383bf22e612e421d80df059613cc410884d182a070c1ed41618da245da07cc0f901ea09ca000c3bf22e645d425c8001037245c41e381611f3e03d407c8ef322ce0b2c162807522f2457c4128e9d2672129411a4161a2ea00040dc9171078e058477980ff22ce0b2c162917922be3a7433b8597255d05861df9173097211b48b3810321c60d340b0901a88db10ec03a882508a74ce455f4447831e42ea1a6c071018a114a0dcc3bf22e612e406281b9104a208c99c88150ee6111c8b380f9020603fc7cf90e3091e51241a644538f8e27c2223c43b077e45cc16482c522d6457c2238f9f08a645b455f8efd1de5114ea2d8e850ae615d40c580d32175111e07a80f71de6438c0b089f126f2406a11ac03f22d906e621d83bf22e6037c277848f1f3e03e40dc916680030efc8b99175097210ec0008f9f01ea03e407b916703723bcc03083bf22e612e406f8821182a27c48aa90ba80eb10ec1df81b922e500061df917322ea12e421d80df00fe00048348063038621343c38821108e13bc245848f22e249dc2b985450b7900061df917322ea12e421d80df0192031c060800121c603f42d98ef322ce00e403a876f105206e632f917680f3059480d400b9de600e41df9173097210ecaa2400180fe0efc8b99175097210ec06384470ffe06e4030800100163bcc07f916700f245c4247823508ee0a7c15382a30cce44c4518915e80f3018477980790efd111e21d83bf22e6037c41084ef0926123c8b691710efe11740b38ef288770efc8b980c90866111c21d916d236a45ba1ffd01b079a45c21edd0bb22aa41a21e6c18b031e42ec08a9446877f04040838272869b0d344f843a5a1c63bcc1aac9f102c20d363e3901a81670aa49e187c4814308e4310834d07fe52e437e82311a7652d4050807b004a02cc3968354869b0c2c1a64017939e005c76641a38bea068a1a6c4af05810ce60a18812828307943fe87a3074a0504507431d870a0c4448f94cf099e286c96d80fb1d4d0c1e14182bc852723c406e818305060dba103c71126d21bdc59341dfa19e3342070cf1f089902fe01280228117022c00c808d27421dc2011d0cf03be11b40ef821f017e164c2cf859b0b3a0384305820b040e0a4c5818d7b004635b2149c2070b36167405f80e10c16082c0ef821f0b3e334487a829305aa1bd419c8612852734a458992251a5a373434e8dc6840f03840ef821f017e164c2cd859d180e2f745f78bcd040e148c16a831d105a2ecc42a869d1a5a308a070c1df017e164c2cf859b0b3a17ac0ee80e1183a2b046038bdd17de2f3429183db040e4b5c11c8b4e840f166c2cf8cd081c3166c0ef821f017e164c2cf859d040e33440ef821f0b3e166c2ce85eb03ba0a4c2ce80bf03be087c2cf85eb03ba159c68c8af706761f7c3d080e104722dc2149cb0f06761f7c3d0819d047205c2103c20b166a38746df80238a4604c401141df817e164c2cf859b0b3a1a1410390d71e1e1884a19861b0c8a4fc46888e6f2576077a103c0bf0b3e166c2ce85eb08061b9416f9431062e081c396873528121e540a18d3f03f21c04135844d138a072c1b68f4f0799081e2cf859d0bd61b94187899d017e166c20185930416081c93b814319a240fc81d845508a634620efc0530bda1c1495381df1a6a346457b8d3d1ab635046664207886a18845e68d4f1a322bdc5b8820b052502fe2cf859d219e164c2cd85eb028602fc1a693631f060c64183831708c611ac4ce89c524ee09ac39a8cd119c611548168207206102fe2cf85eb017e43f469f42078aea35ea05fc59f0b36050c86784330bd64d8c18c831705da07e40e483bf08d201c4130826b0e6a33448159017203640c48198fe30a8e130c1038629017d0efe2f5859f26c60c6418b81f90392166c0a183bf08ba4a541aa881289f7163471344f781b247c2263c4c717610cc6386833089a71a341fd44cd804a2e9a263c64917690d1e2928346898b0074a9144bd8d9613c224dc5730b9512360c78fbc891316142e5447f83b2273a23ecd31238d11ee2d88c5288cb04ac0f192c888c3167c2cc8a85182d116e2d18d1087d309e49d991c686bb0d4c284434f86a60e0219ecc0115c10cae3fe87e10fce0d72089c08d02262be419e84870902032406c832a867b044c3728587069e186c19e834f95f21c0c2fc8b0507d10cf6089833d15f213542418fb90b2a0d3c86c433d82261b720bec9f906e5044e2648b4d0bf24cc42c581130a16) (ReplayFast.packedGroup 6 0x40cc80b902d06a240aa011cf0f00be008c0eb859b0671025e1c183b2812b05b4a78408d805e060203dc72d0a9901e61088ada80eb1074659407183ee07c406886b901b9018e0128bb480c3334483e4055825a04ac5d4401f8066007c124404589b2133c231403f807e0002021d195247e18ac9154041a32e18a4916403fa9fa357201bc03709d900e644c80ef0f9900de2cf80a8802712a428a859b0805003e69c816a801715cc93540098dca099c30d400589b60372000c00921c600040098ef2800300148b9800921c617a400291730012438c000901b004a06ac8d081fd2552050c0e585a1162a402a000c00522e649b48b6800921c600040ac853720d2072494195130b4616942cc81a12176002c8b8808d1c5e132480789631485002e0058f9f0922358c5f0857500b21ccc8ba400b8012438c0d6800522e60024871800100723bcc00781fb237a059480d89750a02002a007c0391de601840029173074e45b400490e30366071c0e681cb039242ec8ba916b20d202040ab901b081e25d48b3848b094203ac1649171077612fc9d48984800b00248718001000a003c01b8ef3029a4d142ce8889061607f201bc00f000a00248718001006e07ec2ce896f00f100de00780050012438c0e581c9006e41a40fe8157075e179c80d4037801e001401b8039829a1cd42d0802503be050c80d40378012438c0e49069000a3bcc0ab901b0b3a25d2007c005001206b4871400b80aa06a498d8bcf1b09001601c8005237a3bca002c00921c6003c0e5916b039a45d40e390bb01b200e48348063001600148b68f9f01ce01fc000805304ce01ec8bb8025226210cc22e81590a8a45bc01f901b006e050c1f985950b1645c42478d9c806f010c06c80e7031616641bd809522e2457c1e0814a801f00e4834800b000a45b47cf800921c600048de81591de6406c95291770866117400783d522d5003e8b78547004200dc03180e700fe0704020917514fa45e48db800f264a1082020d16f01ce01fc2ec803f083e45c424784aa807f45e48db86cb01e100e6004879521c5002e8b3800921c60004012800b04e636ec136803f20d2056480d8039110a050a01cc00921c600148b68159203611748b78547096e019c8bb86d1004a3e7c0c5819f217606ec3e7915f0b460e8c0208e330916224401c40418c2e52e403487351ac100fe002916d000236ec8b391770da2137401f83f700821cd43728eb480830fdc39a93631ac100fe00490e3039200148b68273000236ec22e916f096e459c8bb86d104da014c0058f9f01ce00fc0fd81f90bae0e6c32f88270fa62c9417f915f053e117a01fcf9f0012438c002916d04e600046dd91770fde406c02081c908ba45bc25b91670da2002c0c580390916053c2d193cc8073039c45b8096802746f40b287ef2035002e00084331b750016002844922ed00167cf8493008a0f4c26e80050016004c01c808d22e212c41dd83e5004a14cc0148019122e0514097901a80730bb4779806109260114073800921c63a1c01b803f1cfe1da43b793390bae1dcc4148e8510f213c40c5829f0d924e7c76581b322d616d4a729254802700147798f9f100a00e2005c0051de6459c7cf845309261dd440b882510f23ac4597829f054644c48bc915f042229bc172829722e2199c1bc40059f3e124c0228005003201440279131203645dc306800b22ce3ac4a29877500260f9a005c493008a0024871803700164dec29b83ea8017124c073800921c61dd44128e8509de062c0c885d7108642ea002cf9f092601140739177000a099c898860d00e245e4365800b104a4dec43083eb0ad21992038c00921c645dc010800100f6001401b8f9f04ce44c430680250926011426e8a7d22ea01c43d5937b28ae0fac00983b90a6608a48b7812f203618d47f040718926039c41285d909dd00de25d84b922f229f48ba4005a2ee00947cf849301ce137400490e30002459c13686d1000a42ec0e3803709e2208c3b98e85031607ec2cd94a70dca238480d40378012438c00084b7096a12e48b7917122ea0f1c44484fa800b1b44010849301ce0024871800100e200dc59784f509e245c48bc85d7096612e42e1917522d617046a382e5031600148af407189260114073882510464dec3b98e850132062c0c8829f0546406c8af814308be14cc30583ea801300243b58163203500e63b78abe80130574834400180023bcc8de8165203603143e34001800210ec1df917301be031407a80fd1f3e438c2ef800922da124c01c818b0326063c80d90bb079a25dc8b88573096a0bcca2d403981ea3e7c1df9173001245b424980fd21c6177c07f91670876037c742877b1052058427a400980123bf48b7400981ea3e7c03f80fd21c603fc8b38001077e45cc06f807122da0024245848f22e20f04a8d84fb0ae642ec0c781b5007205bc085811126fa41a201cc4b700ce177c3cc930b0f1e20a43c187a5118e0bbc0f54009877e45cc25b80fd21c603d47cf8001087603142d6882510464c9440a87732892406c01c80090836151c3e39068807303d47cf80fd21c6512480d80df018a025c01c818b031e15cc4bb90ba80e303f487180f51f3e10ec1df917301be124c02285ad104a208c992937b0ee6509406194f7012e41a4299901b0316517a01cc0df018a512404b8b0b07fd))))) (q (q (q (ReplayFast.packedGroup 6 0x1c141978abb234a430c1b7830905e2429c2ee90c483d702140f589df27fa27b2154c97913be347c1af42978102020c3f18297134e29641af8982852f1f8c9668081010a020c81a857f204e265a148c081010a01fc54e8a59147e1e4c769936e83d7021403f879303d62064966947c84fb3e8c7ed862b1f99094e3298b3d111508d67d08361289d089647f8225039508b68658412844b08b447182250102021403f85930b3629544198a1c845b167c11242299e5640d2112c95911fe155c51d4207840e08264ac854b129d081e2ca894883f32a1c48c41eb810a01fc04190810f25072e0128930839304142f491a1138a21d40fe41c384d20fea0e0c3170382070c3728b150706407408281fb15fe0e020e1d01d0bd24f920e0c3172a9a42820dfcb0319ea07946bf405f91f2017c57b8b031656138c8f741bd82ee07f488281bba19e01da063c0c7018a3bea0b3c31106ad057e0af8166837307b41d941b5835a0ed2002c1cd000906ce7b385471f9906ae50d836c82cf3b240b3906480ab0154566812f156906a69538ddd089901160228a02833f270c6ed41358c92193462f4117805e04d408b81da833b195465d417982f22dac553419381be43cc15190eb21de152482c41918e1a1cdc0cb87e12a91063e2cb85ca817f009c2cc8bc881574d8c808850b0e6a1e1413580ab017d042e1ec810a8303558c173405b81b2016a039c71700e505f6017829082df2fec615413183a2101a04ec2eb013904a637e833280b7036c6f74047854e2f5a00acc59002a317c0238ac90046315c4a187111a222d5439b90cf0f4631840b7834f189e30fc049812b141d011e0119403008e016c0b5823280b7500c0238c5d185e05ac5aa83210e224ef497c821f27c63d3a023cf0f20a64cc402d85990b4a08b200acc59026200542d28c4e802b316409885a318b2318c458848b026205f43888c5111424b1c00a8c5d1e1e17e410f90d9066a415c37985990d0a305c2cf8a84802b1c4445092c72202219c3948941127a1a240c086ef0de61c6c9b4866b066a2c9c330820908e2011c094801483031a24388875f115a1f241ba8de70e221bdc18f832126d229cc617413198c6250449e8711159205bc627875f11421d6c43d88ad258e4b54433833703023c3c62e8689031e314409894dd0cd2081c19186f70de60f4c1f183d71d2e19ac3e48c17297e1d6436b846f038a2d5417a8db2831f318c45881811e1e31740b78c4f0e2231547ad878518b506063888ac911424b1c10f909a82fb318c388817d299a31820bec17d18c61c440c08ac90ebe1cdc3ad88ad10ce064461f818f065652e4a5a9053185e1c1462d8a9118b90646564848b02ba0d4c5aa83411e15063e61f8c630e221d7c43d81908303318c0be87112622060461f818f0b3e315a0c8cb55246a1a14345868918b60cf462e418f89ce1b4c90a8c5d20a62d520c0cc630e2251c49738c5b0e261a2c230417d989e16940b7cac902de1684628416f8262530c82587da82db387c07d84f71c5d05ae11c90d682c308c44f590530dd2386204ac0951e1d0286a5a94cf123e08c41888ff101420584a9c824502d6414c0b1416b846252d40508161062254e47f8891f299e133c6608a0c82c7006c26783112a0623c49ef8f3e82c3533c48f84cf1fe20e3c4f987b30236540c923831d0731051e29f814682bb0c2c3d4823929ad0566213875a82af28bca27414f8e6e1f9c664937f06be16ec37c820d1a9228120a5c303060d012611185f1064209e49a794f317be1f743eb80490822219c3f19479055219b4338915901ca064424882d7098206f4993414595e600946898bb9185504b62a88c7682370c44718891e82233b3c21b8ed080df01bc58b410ba236445421c8ee88193301c0648bfc820704744a640c981922f7207ccb63153e283a07aca9f033901d603a8b6481e304ac59540ef8e22221a073c5991a2103268a08bb2805b1e5498f83b28047164c064802d0046167407380ef0b364aec26940ef804a167c05e40df9f263e3c2a48f5c8193032428e86188193008c73040bd8b36050a02fcb41164211cc5814053a19a1234882402d80461674586861b0c4217ec029859b0809008e011850b0191008e073802306b6037c808936321fa3e0c26d82df15b600b4363864527f61e1430e826704ca0fbc07780cb03a607640eb817d219e237c112402d81be4d8c176901105be136c80f80e70b3600942ce8023179216a42b085c70e8a2a6480c872d01120064014802d010e051405e84df0362096410f8265275a017c8bb40df8b3a008c5e480f10b8a171ca04859f1a2203d442b8e3701bd03d62ce8023179203c42cf8d11124e50242e386e509c2519c06f40f181de03c407a40ef81de033c2ea40f580460c042f140f18f0a3982077cd2527362572073c5e50bd2032206fd0cf019b008448488e5152e27d415b8a56819302fc36e40c38a8a48ba05ec64500461a1454c859d219e32ec54b89f514ae094c51e409b819a033c36340238b3a008c37285f90c323c3c9b1859f0b3617a404d8269257600940a384d28137008c9b187351cc1026604c8fcf08863a9204cc44108b23a82011c5f90046026480886190b2634e204cc0230bf218642cd87648047555c82b86a110ae415c2fc8f0f0d020ac413386db004a5134011405f800e) (ReplayFast.packedGroup 6 0x29605d9053016202fc52280b10b3a166c4ef80a513fd02fe05c80ef029e02fc516808100fe040c6a5414f844a0204042807f0b0220e440e859b029e26b484b89a0829f0204042852500fe04860f08f4681df0894077859d133503be040807f01de20f4081c7a3002103be0408085082616742cd89da817f08944d240bb816202e405d88710f46089405f807d134d02fe05d886f1076219404080850afe1bac41540bb813e02c405d80bf010202145268581146902fe042808301dd02ee04f8085010620ec05d80bf01df19cc3c286ec817f220453b40bba59a02ec2cd81eb142102ee04280830ce652d437640b9800622f205bc0b10006020404280b711ce234c81a883b004a03bc45c40b7844a02c4040808500fe02dc52c89bd03ca3d1c2928a3e816f00940588081010a02dc3b3879b0f464b3481a9475123902de0588225010202144888229134d02c62c98206814b021403f8b9881470a2c83388ab0b0e0dd49ee867e813f027c38881ca813f3c6411289b90006238c03ec08100fe00460f081988007000c0e580030e220204042859914aa221c41d84130b462872001c2250b3e16640018a410b46158c4ff4003804a168c0018081010a08b448c4003800600442d285a3010a01fc0418711041223dc4ed875b082220741558fa1092e0bb441a8a16802326ac2d189a10a962692006cb2d007d001e03f80830469000e042807f0106000c2cc8007001a01f47d58dfd002252a415794bb268204c40178121058e0a72008c011000601f46fe807f010a020c7d58007013e3f0494c8a74813f021403e807f0006027c7ec8599000e00347ea8e770e7a29c414b882a813f000c03f808500fa001c6fe8ceb1f8216640c48f65001a3f542a2809e80231664003800300fa37f4006808500fe020c7d580db01b2222c017829d11e601fc04280db1bfa06247b28fd5166e3f0400884d901723f2a008c08500fe3f540088fd880fb00340038599000601fc03e80db01b240dc26a84d1072a02dc058818904a646e42c786790e121c8c05186ed082e029413e407d801a001c2cc800300fa073c05b80bb0e421694a548131079502ee0e7807f010633ac7d285a5010601fc0e781891ebe3eb493b8da30173152404f40b7801a001c157839100fe000c0418fb1001a0abc7d680070b3200447d240b1801a0abc00385990006020403f8f7d1efe00447ba407d800e16645dd85a5001a0abc0038599000601fc93b8481006201f40c493410146027c0d980a5813e01fc0088fd10a923da2051c07f1f863efc7b18549145228fc2d78a2480fb003415780070b32000c040807f1efa3dfc00883911ee9004639e809f14e216ac52c400d800e1664001808100fe020c00681d303b237f47b88bbb25a6172a006c599000e000c28292971bfa46e400887090b9a01fc04280831f56036c26d84d714263f647e5800d0dd9001e2d28599000602c40038721206e40f41e5828b00fa0d940e74007816202942cc8003000e16fc55184851b023a9a003c0030b3202c405b927700fe0294003807d090a168c26a91d9029e06c40518369064e1c8c376841704fa3654097802517e9028e03f80831f623eb439e8fa480fb01f4753828b0a0e073c26a80a2816f020403f8083179251541458f708163000c03f8599010a020c7d58dfd06ce0a2c0ba8fc1172602c48ec8f910b46053c05b84891fa902de040808500fe020c39e8fd9099e3f4c2ee8a41167e2992058c00300fe02146fe80831f560d9c7e081750516166403e85d101623f542d189b7029e06847d98f91073a269c2d789aa814b000c05281a51bf902c603f808501063eaca4985d11fb23f5439e8290814b166400180a5206e02c42438aa3034a51ac2d183a2816301f41458ec10652073a052c07d090a3a9c14581cf014705d47a0409f934a28fc1bb8980801b18947eb40038b32000c012800d0b460204041809f0146260c543891c814702040428c1f0825027e040808303f225f2006c003004a0204042800d1312291449294850fca168c41d8413140d003600180b7034e029411890530e4202040428083207a1d8c8604003816e069c04f80a3014a0a7c058800d000602ec03e8081010a020c05f8599207a430473c82b5056602e485c86452192182c37682270f561f4417d81a313da3c0c53240b980fa069c05b85990146027c05f8081010a020c05c8a45167e29da05cc07d0146027c05f85a3017102fe833828b065e0dbc1c6810281731c340408085010620aca4c92cd1422104c52640b7834e029405b85a30b3202e40a780bf128a0ac415440bf814a020404280830c3e0edc05f90c1056a435a158c081010a01fc1588a4118ee104c1f090be85631c34042807f056251dc4ff42b18102021403f90351072207424c83e112910aa60408a5b148a1e7c503414f8102021452c822d144502e62cc85a3017229c4511829703d502e62cc85a301720a5c0a789ff03d71c3c415414f927202040429035107a1f9c041835f0ac625f205cc081010a020c4d58a41186e31dc67d835e816f029414f80b1016e02e405d8081010a020c2cc896d052207ac15489ab13c6290461b835f029e1f943758f2e85530204042807f01060a5c40c87930552266a148ca71052227da0f5c1a70b3225b404f80a3014a256403e8081010607ac833844f0516)) (q (ReplayFast.packedGroup 6 0xe637287850e5a1bf430c85cf01e6494439a90d7047e09a4012802300d200e4044813f006203fc2d085a30ab615b404c8c67170a024c588408980d21cb437e88090dca1e14a0486df0112435c39a82690046048c2d081128247008c0348796807301a439686fd10121864a0486df0f0a022439a90d704d21b9401180390952044e4f99099034100e603486e50f0a1cb437e86190b9e03cc928940921ae08fc39a826911fe009439480230c161b243b5813f006203fc2d18595150a00e207fc4050b4a050a034c72d0dfa2024a0486df0f0a022486b823f0e6a23fc01280f3265a0a3477d892301fe05ec089814300d251ca089c72d0e021bfc091931f154903fe079839102264af2079c45b02c203cc2fc80c081e71864060955700be128c34c40e7800e38641878239295a0a02020c0410c4e18948c440c1a972344438280c1227617ec118892d1471030604a8007154617dc04a870512f627aa04ac0e729721c1437e913b019a02543a8838d139626dc37280fb296d0256011809481371b7c3a78f870e9902569c985cc8113555c04d40879ff608ac3744015802a2e9a03bcff1123e27cc0b1405f8bf255641458151158e4362029ca8f05ed011e07984b9024d00ee17c84308053033406e8a990dbe0b743a7400983a60dca001c5a1012a0094011803b032a002402f8d592a7251742418003003200a40658201283e021a001c0030012017c88f85a10dbe16543729227208a202ca9c81950076008c2d181fd15325314a2e9041208a447c1fb94131246053c0c29109008e4e2c12e8001219e2b7465d80770812014a02fc59500121b942d08023247a040436f86ad00be186c2fe88ec80bf008c00486e50b420f3c91e8101018a030436f86a50d0a000ca2e8195012a00eca09835b12ae0224384861707ba017a044c9f9131d0026001802328ba033400494c507ee447c8208afd00ff1b6c3a7874d03b25362004c5950b4600242d080230006033402e86dd0d4a1a1404a819500be038407f94b280bf433c03f8cba801316542d080230006033402e86dd0d4a065404a945d090610a40cf8199219e32ec043868500fe02542d0945d00060334241802300ba38dc86786dd1602017c21f818504ce00243f486210bfa202c38c821c810f021c2ca90cf0111067e0118003019a00ec0cf85a312fd066601d819502ed03363558ff3049d022604481b101990656001872c829f370c38c8a98819f111421b8f20807307f4629837f1dce44ac45f80de80071c943908095219e32ec37e9045094e517430c861b08ae0f4c2ca8b7f00061b7c36e8265029d000e39287210e8e008c8678cbb0d0a01fc35586c90072137408787b3193a000c6ba8e031786412432d4003a19e01fc00185531c81000e20a85f518e2094424a8a6b0a4a27942ba85b7239a480c001911680ff314c6ad85f500fd00ee2ca803a80b7186c01182670476002201dc05b0046062401d8095032a0fdc1fe802321124f9418b874713e62dbc1d9405b8b2a06641c28199071200ec1fe8095004606240ca83f7019e016c18d86e5020214fc0d0d31d07f5016e06e8a9900b61b720ccc03b07ee008c1fe8751079e4f920cac08918125532067c1950182033c2ca8ef91c21065679d86df0dca1ab484c417f870a159201dc59521121aac2d1817f27f600ec77c93e50202188430c87030a824b9c02390f6807716840bf80230ea242242d193e50db600ec1e7417f8dfa186204ac09529a62be40bf933107fa165410d4095804a05fc04a8f0f00d2050a04ad4d315f21a7ca6985f92aae3c3c30c86dd032a0254a759013093a132474c885703aa044a0cac61924d61b720c4c0d701b60e1c35693e082c7247c5b794ce829f096436d803e80731b941338265087d000e0018038824f000c9aa41219b1e2dd413c8cce823313a45e54103975e427461b40178b8a005a077c12b0316303c5ea40bf9546174a05ec2650e5d02ee0e881d3295102e628a8da52a0102de6b3942c81630c8408c40a58d5a0c0c36f403b9ab2294401d8255014a3be42d383b3208a1bf470840a59ab229447f894cf123e08c46608163048900ee68d803a81431c04744886d0e4a0e14360875327264f8204fcc9f2812027a007c22f0bf24cc409383f5001d027e8678c9c810b385c14940838e224492024c003009102065ee8ac101262d3a03ecbb317ba2b046038bbf210e2d3a023c2690686240c023807d0c3209ec2fb938a80ff346469e8d5b068e351203ec3430a7e050a023c3430179000e4a7855d000500462c18026800f008c05040038006089449c4003800e000c4754007804a242c05c81e1000e020403f812b032a1e743d092c70ff60cec4ac8047246d001e00880b900fe020c0f0812b000e0ab44b6802312bd0046012890a8007000c45e80b112a60894008808100fe01f44d589a50b5614940f1940c80fb01f4008809f0102021403f80b7014a28a205bc081010a1d9c0f2879b0f424b343fd898d0af900462cd8081010a00443cd92cd016e104c2bf852513f502de0588952802300940088003044a020403f88c312223b944d040118006020403f801111961544467407d80fa000c4738225137a02c452c8081010a01fc51f80a58a4a048203ec0b70162020404280a5148201f43cd92cd0b0228a203ec0b7014a02e4112807d1355) (q (ReplayFast.packedGroup 6 0x4768678bb68233433c5f74113a19e2e02088d0cf195104368678d9281ff433c6ea40fda19e333a07bd0cf16d103d68678c3c81e7433c66940f1a19e30b2077d0cf16c903ae8678aee81cb433c57140e3a19e2b0206fd0cf162d03568678adc81a3433c58740cf8c9a004a05ed34f16a102a61e280128143006c5c885af18d5027e0f0812b01e902662ca801a8127154c00940918122024c2ba81108127033c79440919e3a10dc792408ba29e0a9c7e340178b26171c00b40898b32006a029c39100a6259c0f388db0b56462a042cab11911020e86f90a30aea437203ccbfd162e119466b404980920fa2038c69f0e99019632880128037006c032406f90aa10b200dc59f219e0094037801b175901be0378c9d0026325c642828d0aa231d200dcad10256006c0418b5c8037327400d806500de004c7c18b1f0f0a2c6c0b58b190c92167457d83130b362c1a00dc025175a006c0b58c9680371cb40958d27084630d410f8955003604ac3c2809f151a2c9c9278865063e32645488c9a80df01942cd856718e9019663e8c9480af0f844f4403591e200d2028c629138d0136324819c808f18e48ea8033085500de65a868b1961004e00987851161004e62d801311fe22c200ac27706ea059a009c4cd0e221d7c388803700260144311887b115a011c62f8d5329a20dd47a7801504ee0cfc0098c5c802b005402880130c46354c62f836b0e0a52e462c8135253a388c36a4047808e00dc009801500a2188c18794a113d61a1426792bf278a1b1c7a7814b095a37c2023c01318ba004c02886231162005402386bd18be009401b86910b4a015c62c94b90e0a167c026815d00c901362898711009a3a52032c0370d221c6c028875f25da20ac45690911e9d015e3868158808f0c3ca5089eb0b3e133c92293c527de1452009c013006f01446314013899a004c01b81350e1a317c345871b253a2a345f88a5f25da305c110885b10f6071416886d500ca0b4c0239303049500de00a905318b1004e03788b100723164386871b002a0144012835d29420c3c4f582370d0a1a84351805705163a9c32c808b095a03ec01b816d002628ca037c8b100723164386871b002a01441ae89eb1fd61a1402bcf4f25d9005602b860b00a2009400a405780a2318c5aa8c59099a188c4588bf10536088c02b88ad00de1a1434886250c4e1b7c62e82ed054a09dc33e867f0dfa441c39780bd04be44ca037c71b0e7e108c037847b18ad01be01280598b36167c02a4057826a0a6a028d4091161013608c8bae80970c3c826890080771c84867803b0aa2324201dc7211c25007e2f785f51ca5006e37e870128760a2c4548ec11e81006639088a6801b2f8402c4005870a385c00c859303ea07dc0068d5f0e9e145c002400d803207d497490cf0b2600341c281f71ace009438092b712ee060c00d80310152121c2cd8cd100c2007c0428e3f0266102c22a8c70803f433c025855100dd006600c85a31ace07ec08293e52552003400c8595070a02847084019a5d2229a006c00d28e2003439286af0e9e0ea41c28a4f1e7603540688173261e01c42d481dd219e009400c81f3003e2ebc5ee816f09ce3a342f0401f803e335c2f98b1680331c943578a4f01aa0244759400d80321664006801903ea0ea401d8bd103da04740444019807600341d48bd1003207c408e85e50ea5006601d800d06a6433c1d683a917a2077401281fb2552359c0e681c727aa1d4c6d686ff176e00647fd87550b2200fc2ab8b1719ae11946f0403f986e2cac00792c91c2900ee0068353219e00945db800d075a041498780f703e607dc1a990cf1976009400c8e3f29de087c01d8557162e381c6fa812b13f900ee722800f13fa38d200cc019003f155c6544019962e01bc077400f81e22eba006d27f003217e4a5c8f0f001a099caa89531001e3cb42aa400d804a49fc867801906b62e549988cbb04aa09cc18a8795001a1ad409b81ed03e20524409875d028d003600690568033433c93f8cbb00320c2c9d087bd070e0e2447480fd198204747548257007e2cb403c4019a19e49fc65d82550cce00941cd8093003254c48e2801f007609cc02680511f7a092422f80e5040a46ac7bb81528077087c8e2825d041e1e9c78a948d235603ac7bb8153169e2e6c5d1820d286d007e8e2827504da451c02687a71f7a38b48d54019812649fc867801900ea451a00cc093004a007c12c80571f7a00ec0158019049100ee1d58305062a433c93f8cbb007649fc86791eb007e1ad453e811d0b6647e40f690850a9201ba049c25524fe07bc93f8043a19e15da020c041008502263a7875327c20864094407989ae0432034c3850faa50b405b8d1680bb0d646904039804a502401c802300ba50446098fc912b9017602e803903ae074c0658023051a248c2e58599028651ec396405d807203643c28023031e00e40aa827f0046145402e935880a70fc46458053112500e601c846721ad00e637286df099e03cc01186c921ae1e1447f872d0e6a502413486fd0c3249442e7803900f24b6c18092450d8e10f498e8201058601a491e85a10f2d01a6394860b08661ddc0af866510ba218440387d100d2022444c8f6102b63a7a044c0df1f1e0a647c840698cca21843e888bf00d23b6476d92c1235901a63e881b71132038c78482951e0d) (ReplayFast.packedGroup 6 0xfc07e80e501ee03cc1118242807f008c4a889c6801f012c011892704ae00740578417042e539c64682150056271c01681ef0bde00946088073001e149c85690950136006c03e851f0d0a03d419086fb10ce2fa432d8120802b4e2c054400f8046105c4938257042e539c01280150b2a006c025801d015e00cc243807d01aa005c0bb81fd098a06ec07a8465001e402200ac023124e095c10b804b003a02bc20b94e70066009400b8317211237243a38595003601f41d981dd01ea005401f404b8b42249c0118257005a00ec015809b042e0854017804b0a064cb413088d7027a165c1c9404b8076005c03d402d80460d6c8454023805a008a01ed1391f320a8c89f402da95e0bb473d8375004a2a4c0ac87112a9e49940a940238d4a1b7a00bd409002e16740a34017802e166c01d9409004607bc2c9801b191a17c42398167007a1d342d48579106e214c01680131a5a464482e89c6805b164c00d9409191a11cc2cd8167007600f43a685a90af220dc42988c5004607bc012804b049a4eec01681188097142c2e38021211d00f6a048593003632342cd847302ce122c01181ef004a1a143528dd3138e21ac42992d51a5a004c2cf81df05aa03447c18cdd02e20182016c2231f06044a00bc69f0916164c2cd803b00e20c940c38016804f00b401385a10b4637e2013c02d1c52009403b802d004e0dd4003821f007a0e341c5801910623234060806f1176012a01ec02500ee00b4013837500ae00f4aab805e807b42ac4e381ef0bde087c01e816f032d00f685589c703de087c970803d0bde05b40cb403da156271c38d85ef043e448c0cb92ed249e00f43428d210f7e006c38280a280af001c1ba802700ee009410f8c8d018201bc2cc80790262015a03cc02d00f20dc2037c1ef25c201a4529806e80f3006c6468025018207bc2f88027043e4b8403b802d06ea0c7c18782bd011e01e400d816102b6061498b40578036323401280c103de17c403b8027043e00b41b8816902c2056c02b857b1e5603c202bc01b02c204dc02b815080f317c4086816f021101de01285a524fa00b403b8e1903dd01de009802d004e001c03c8c8d2156271c1ba864d0bde182c7a583df00ee31da03cc02706ea199c03c402d861e00b2037c06f18ed02461c68019005101e600380c10b4207bc60888a1258e4b5403b8baf18ee063c1ef866e80ef30442af806f98824b7c068406982f64b7409a402d804a0a2c64680c103de17c46088277191a531c9b44027861e009c2cf809d0b3a37c412086e4804f0c3c2c9801b004607bc2cd859d04b609dc1458c8d0dca1374285816b0dbe1a145f4886f103e2f0c0a3400d804604147d7940303fd001e01685930036167c013800d0026001c0f78ff10622247ca6794ed1be213fc288816b08060b9406e81f10766025c069847f010e2eec34e89c70c9a21f2016c027001a1532013c59b004e0034016806925ee507497b85a30b2a3fc4188891f299e09bc26794f501f6105c1099527119901a601385a30b2a00340e0802d01a60b8c13b801b0026001c0f78ff10622087c1088269046e247ca6789570b421a14a32924713e60e6418e8363051618bc6468db10be2047c336886b10a648941e98451012100b600685a10235009e2d18ff12a06009c6a38162804f540c00680d70b4201da00ac11d08ca0352006c025073e003464682e9004e105c00a92f70622247c2568fee802b08dc10f90fd00d2044400a859503be108c2b18118802b009c0068c8d051643f4284824700d2422433a826915b20a2417483110b4e005401687b900360fec0ee806f007e2eba037c55700f101a60068c8d1fe20c4401382851df643f415a821f051609dc2d181b90b7e0dd409281030ac6046423e80f2804f009c7f88311057a0ae403480d701b24cb47fd81b5035a06bc0dc9395038501a6013800d191a3fc4272818108963b1c33f86050b32169427e8480804f3fc418880c6802b0d14889400d86224cb4a67800d0cce247c7f8831109fa143c8469503002a0d24043828300d24f1200ac1b9035a345c15e400d800e07bc2f88ff106222a4c11e94cf265a1a1400a85a30b32006c0b0816714f2003200aca51299e1aa47f8891f09fa03743428311265a08f4549800703de17c43338df1010e09dc50d80970cda3f947a481c910de06ac013883b0e0e16440b0801b0292032400a855701bd005600381ef0be2175c00381ef0e1a005400d8595001a03fc0a8806f0eb503fe00381ef0e1a103442a842d01fe308434294ce802b001c0f7870d002a11cc0a340158316061455c8b73002a41b20a4c149228204a2078c01b191a0324078813f107220ec38e847310ce22cc3a18a830ce1063e867954280f3433c03c401fa19e007a01fd0cf007d003e867800e80fb433c03e4121a19e0482040d0cf010106168678b6682f7433c0df4075a19e01d2064d0cf01910516867814480c3433c0304171a19e05c20b9d0cf184d05be867830c82db433caa5413ba19e04ea01ed0cf007905ae867820a82cf433c4414161a19e0b320aed0cf15e5056e8678abc82b3433c4994155a19e25ca0a9d0cf137505468678da0829f433c703414ba19e32420a4d0cf1bd5051e8678c708287433c5ba413fa19e2f7209bd0cf1ae904d68678cf48253433c6bf4127a19e2c0a091d0cf1781)))) (q (q (ReplayFast.packedGroup 6 0x46008802300c61c442cd8ca709ba502447f8cc51892323c2d881e90bc1008e011926d06a643da011c59b0046009c01c80290aae3222014c0250b36008c1e980270072168c386855718862eac567819102561cdc10f81410109009e01c84dd00420f4c650870d019e13f428183f907da143c63480270b462b4a013cc450002244c9fb837503ce00d45af40238b36328c2ab8c8a8023166c011870d0c921684a0488ff1946311c6368cbd191616c400885a315ad008ea0486c90b36008c1fb8cad194232d401b8025098e1c446108c8880471b242cd80650a260ff4656401f938e033c0f7401d899201aa009c4450025006e2ad801280330e3c84c4017811a045a008c1e529d1003e09f8129024e04d40bd80f8801300241358734801349b4012803900021cb439a88ff07621654380826904c62a04425804f0ed650842d0859b0b46337427e802f0062045424086df0b9607f4004837506da469c56281e711de078c0c9400983fa00042e5800f001211e4265854720c5003e2e5801b0802003c008808b002e45448a98575216d005e0fe82a70c1a2ba47c7401183fa172c0bc80a12231002600486290a86151c84f400fa40e424c05f80c28013150c83740078a86151483540018002001a001c463086a004a000c00100065282002c1a90025000600180010dba008c35580048003000c36e86e500121d1c00780031dde005c39087010466008c1b587c1062e09ac000400f802e002400c87010dfe000c777823300463c042ca854103b61b7401986568013000c7778cf900120cb4a4580cd0dca003c135872f02aa009c3f4400f8006033436e8023000900260018eef001e522c06686e522760c6442b8011071a0022007c35b00061b9400b80031dde08cc0118319062e0f24007801d04c209ac3978001837606f40fe800100a243fa00ec13d08d246ea007c02b0022005c0018eef0466168436e8091001d00463a68751071a2a62007c033003a0dac07489d6800b1d740708012800700140018023002e105c01e8233002233e40cd801d00660cb40bf800f071a0b841b6400f8046066c015809b0db6033400e80a7005a1afc20b8017005213e47d78b6f0202004c02391bb001e042a008c003007a008c20b8701000a005c00c8233124e095c017802706e216540c140058006008c002870102fa1d5a002c0a50092000c011809b0db6105c35f82b88007008c00b802500060e3400288310182004468e85990b4605d418f870106620dbc3a782770d0a1cb464689c703de007c039816729aa2fa2008c00500060e3406c8017002200ec36d803f00fd00ee2d08017071a20c401280c1018a008c36f8ffb0d0a09dc02594a90075012e3428023004a1d14396803b938e3234608801f26d10046012801700060e34002883100220364065802300761d3c3a886db0b924e4c2d3932d095a12a4160842f046e28ca002c003071a032c00286db013600fe3a9870127250016001838d01ae53ac00280bb16a5009e1c680d716a6074c6994005800653ac1c680d716a6074c69980b701ae28c41404003802e000c06d86ad19f20e2c00c94d90ea5000e0118017007e3ebc27c8013000a012c0018095004e48f436f80fb0d0a0af41608277043e50244e38c8d03de193408f4027804625ac08783d1004e1d4a025d4eb120e041c7174005870a0014a16813312c5000ea04801700ae00fc7d780130046271c646804b020e016c001854c80b707bc326908314d9012e646803f09f2005c1198023138e3ebc0128a9901ba38bc6d284ed230e04cc3a683750032000c0254057802e08cc01f84f91f5e008c0128101153203747178da509da02e4099874d138e32341ba83850dfa00648c3805b00971654608801b08e601a2024c025012a22ea01fd40902a90046008849f137d003e57484cb054205e2003d409000e3234007803f00921bf41384049a9ce0b6400b804b009224aa025d4e7051e1a7c33d859700961d242c4951e8097005c03880498b2a006201fc00f000e323434f8287000e32349b38017007e0c5c0c482fd0b42006201fc007191a3bbc0078007191a127c036400f800e23d46464007800e03d400781ef007e0c845e380ee807f009408e400f81ea001c012811d0006008c4e385f5004a4b8401d80b101dd001e012866701ce30440f780070046271c2fa830f007e004c99686df0dca143c0078281043e1a1433380870b32168c39b8965032e1f8409d934f02d900fe00b81110aa6052a01ec023082e539c37e86070335003e012802d03de008c20b892704ae1afc10b94e7191a38a400782ed023a03bc11180b301e9003e0118417124e1afc0078e29009600b412b821729ce3234019801d004a30444e386df0dca372434290db11ae017c03081ef004a304401e822300ad00f62f7803d028602f401f87d6807b00f47cd8067009203f409d83e10b2a03ca02fc02d0046249c35f804b04ae1b7c20b8217001e38a434281ef29ce32340128c11138e017c0308425109e21947a280f480c31b7c3428c8d004a008c4e38173067d017e0128c1100af050c415803f90ca196c044400f8096008c4938257006600bc015801d082e003c1878e1b0575003e0128023082e00b40f7892704ae085ca73804b003a02bc00788c900ae00ec84a851f191a01cc01f405782e605b40408fa6807f) (ReplayFast.packedGroup 5 0x3447f94090b46166c04c80078aae079c0084003801a1cb437f85a10b36168c04c87010e46000437e8735121a098c0078fb5004a002c00383b10006508415f867b002d001e006872d0dfe16842cd85a301321c0439180010dfa1cd44868263001e3ed4012940909360fb4780801502d20064292801d000e004a00ed18b26ae1c346564019801a502424d8c8b0082462c6338c870b5e31ba00ac00d0e5a166c04c940909361c8c4eb8375002a322c020918b0bb2321a00ac00d0b4650242cd88ff0132155c008cbaf0e221cdc66f87fd15e20e84684400f801a502424d88ff01da508c0018fdf0f5a03145248e052a320db40294001801a1cd400086e5001e09ac002400f801a0004372873504d6003a004cae9031a2bc2000c00d0b4623fc2cd81fd0132502424d80090a7e0002004c00d004a1374008872d0e461c0439a94090132168c2cd85a111fe0ec41a58021098a005400e826b009e002436f9421191604540068c43007207f400c91a713ae0dd401181e11651008e24d80830046378c5c28223175d008e02e87af1bed00660068c4300720dc41c8896700320e5c57392dc802300342d1800b0e69003e006872d0e461b7423484d90eb9002e011800d11fe166c0fe853f01321684a04849b004e0006936800b0002057c8aa801102ca003a013c00d0e5a1c8c47f81fd004e00143ae802981b20682013c14d1c95008e00685a30b420094011834b00421cb439181390029008e39a800c80430034134872d0e46005200fc00d051a00e42894005801a1cb43918004803330dc5d78b1117da37b2006c00d1c55004e64585b910210046823904f0aea3ff2007cf3911aa3b52000c00d0f0a0002006c59b0296155c0884001802200042cd8023008607ba000c001001a004455c400d8022166c08880110b360034007801f07fa008c22d9403074e1ce42e7802107a6004c0a3801901dd004e00f835b28060e3c01289c70e22048c0409089062e39d426786c7247a004c3148b95020239b200cd403138e1c6c26e93f701d6422418b8685003202d4976400f80220f4c1fb8027001e271a013c01107ee07bc4e385ef009a166c1e985a3074e009c0cb821f0581009e176830f06160512006c011138e166c26e83d3004a00341fb81ef182201342f7800f004e4fd40cb808f043e168c1cd864702ba053c2d885e0804f16840a3400f83de17bc03a8196801b00941cd80110b36007c1fe80232806116c0068127027e050c095800e801b0044012801f07fa166c011940313e600841cd838f001a0e9c22d802907a6009a014c71101c602040f28e72804f137404980df27ee2d6a011c3f7112d)) (q (ReplayFast.packedGroup 4 0x78409587f718f630c46a88375001a1cb43808c251b51002e055800c8013006c63940078aa2321a002c8ff0019000e2ab812c8003003447f85a10b36168c04c87350e5a50243898723093607f4000800b0006137400f900f06fa248400280070012003c2dc85ab1a1214d40ab8b96801f44ac87c86cd2259002600688ff03fa00242ab8e46801316e47408f1b194d001e6218c8b191e001c3458df7171a35dc6f6870d0c920b3a003d12f21f61924101400595d202b4265817915e2001c38686490d160f0c6214003801a1cb42d188ff0b3607f43918003000a11ac3ae853f0051001e05684cb15e21a2c0044003801a16842d1872d0e6a000439186fd0e0202642cd8025121a098c0078003000e0044009870d0e222fda009c00d0b4623fc2cd94090e5a00043918c8b1886321c57386850e020264415875b25ba21541ba836d06d605a402286f107a637dc3078e0880230034342872d0b46000447f94090b36026439187010aae2ebc008871106ea328c415836b249e01146068ca107a613ac7234007801a50242cd85a3013223fc01281fd0936001c00688ff07220052001c00d0e5a168c47f80250b3607f404c940909361c04001931f0a52004a001c00d0b4623fc012859b03fa0264a04849b00060e44009c013002b259c2ed8c868027) (q (ReplayFast.packedGroup 2 0x400285510015001e0068009000e003c004859f0aa22d8c567809f16b5003e2cf8009001e16745678c6716721f6c8b18c88801f1544004c001001a31dc000859f001100362b180010aae31ca002c0051885002e0028c4080132b346398003001a50246418025175200340028009001631fc3c28c410e22) (ReplayFast.packedGroup 1 0x940008007000a01542cf8001025e000c6394007800e00045d78ba90a962eaa003c059000b00940008005175615445d44005800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33486 : (runProg 6 (evenMask 217) (s33486,get4 s33486 0) p33486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h44 h46 h54 h61 h64 h76 h84 h91 h107 h110 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s33486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,Z7068,(R u1 Z3 1)⟩,⟨(R Z809 u76 76),Z4560,Z7773,(R Z809 u76 76)⟩,⟨Z1758,Z5390,Z1758,Z1758⟩,⟨(R u121 Z2547 121),(R Z5811 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R Z7251 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,Z4692,Z1049,Z1049⟩,⟨Z1919,(R (R Z5471 u27 27) u91 91),Z1919,Z1919⟩,⟨(R (R Z2770 u118 118) u125 125),Z6337,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4236,(R Z7447 u28 28),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),Z5008,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2067,Z5630,Z2067,Z2067⟩,⟨(R u121 Z2957 121),Z6822,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,(R Z4387 u107 107),(R Z7603 u116 116),Z644⟩,⟨Z1581,Z5275,Z1581,Z1581⟩,⟨(R Z2321 u61 61),Z5737,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,Z6932,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3689,Z7112,(R u65 Z24 65)⟩,⟨Z873,Z4586,(R Z7815 u116 116),Z873⟩,⟨Z1790,Z5408,Z1790,Z1790⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z5831,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z289,Z3876,(R Z7292 u116 116),Z289⟩,⟨Z1077,Z4730,Z1077,Z1077⟩,⟨Z1954,(R (R Z5488 u27 27) u91 91),Z1954,Z1954⟩,⟨Z2854,Z6724,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z431 65),Z4286,(R Z7477 u116 116),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5034,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2086 57),Z5666,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3045 121),Z6860,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u110 Z682 110),Z4431,Z7637,(R u110 Z682 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5309,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R Z5759 u107 107),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3456,Z6965,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,Z7152,(R u1 Z40 1)⟩,⟨Z907,Z4623,(R Z7852 u116 116),Z907⟩,⟨(R u44 Z1826 44),(R (R Z5433 u27 27) u91 91),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2662 u116 116),Z5848,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4068,Z7337,(R u71 Z318 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z4950,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R (R Z5505 u27 27) u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2874,(R Z6754 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4323 u27 27) u91 91),Z7516,(R Z488 u76 76)⟩,⟨Z1322,Z5052,Z1322,Z1322⟩,⟨(R (R Z2186 u108 108) u122 122),Z5687,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6887,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4476,(R Z7687 u116 116),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5350,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2426,Z5778,Z2426,Z2426⟩,⟨Z3524,Z7003,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,Z7196,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),Z4656,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1857,(R (R Z5452 u27 27) u91 91),Z1857,Z1857⟩,⟨(R Z2690 u20 20),Z5867,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u7 Z335 7),Z4112,Z7411,(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),Z4975,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2036,Z5575,Z2036,Z2036⟩,⟨(R (R Z2928 u118 118) u128 128),Z6785,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4348 u27 27) u91 91),Z7571,(R u12 Z557 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5216 u27 27) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2254 44),Z5706,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3333,Z6906,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z770 12),Z4524,(R (R Z7739 u28 28) u116 116),(R u12 Z770 12)⟩,⟨Z1729,(R Z5373 u107 107),Z1729,Z1729⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5794 u107 107),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3570,Z7038,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R Z7072 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z4568,Z7781,(R u1 Z817 1)⟩,⟨Z1762,Z5396,Z1762,Z1762⟩,⟨Z2556,(R Z5815 u107 107),Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,Z7259,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,Z4700,Z1056,Z1056⟩,⟨Z1923,(R (R (R Z5475 u27 27) u91 91) u107 107),Z1923,Z1923⟩,⟨Z2827,Z6425,Z2827,Z2827⟩⟩,⟨⟨Z386,Z4248,Z7456,Z386⟩,⟨Z1217,Z5015,Z1217,Z1217⟩,⟨Z2072,Z5637,Z2072,Z2072⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6833,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z651,Z4399,Z7613,Z651⟩,⟨Z1589,(R Z5281 u107 107),Z1589,Z1589⟩,⟨Z2332,Z5742,Z2332,Z2332⟩,⟨Z3425,(R Z6936 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,(R Z7128 u28 28),(R u65 Z28 65)⟩,⟨(R Z888 u20 20),(R Z4595 u107 107),Z7822,(R Z888 u20 20)⟩,⟨(R Z1813 u107 107),Z5414,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2623,Z5835,Z2623,Z2623⟩⟩,⟨⟨Z295,Z3880,Z7296,Z295⟩,⟨(R (R Z1098 u30 30) u54 54),Z4926,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u110 Z1961 110),(R (R Z5492 u27 27) u91 91),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2858,Z6732,Z2858,Z2858⟩⟩,⟨⟨Z450,Z4295,Z7482,Z450⟩,⟨(R u121 Z1270 121),Z5039,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z5670,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6866,Z3071,Z3071⟩⟩,⟨⟨Z689,Z4440,(R Z7649 u28 28),Z689⟩,⟨Z1638,(R (R Z5317 u27 27) u91 91),Z1638,Z1638⟩,⟨Z2401,Z5764,Z2401,Z2401⟩,⟨Z3489,Z6975,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7162,(R u1 Z44 1)⟩,⟨Z915,Z4631,Z915,Z915⟩,⟨Z1830,(R (R Z5440 u27 27) u91 91),Z1830,Z1830⟩,⟨Z2667,Z5852,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z322 71),Z4080,Z7347,(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z4954 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),Z5509,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2878,(R Z6762 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4331 u27 27) u91 91),Z7533,(R Z492 u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5056,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2207,Z5693,Z2207,Z2207⟩,⟨Z3256,(R Z6891 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z736 71),Z4488,(R Z7703 u116 116),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5359,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2443,Z5782,Z2443,Z2443⟩,⟨Z3533,Z7010,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R Z7217 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),Z4664,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z5457 u27 27) u91 91),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2735,Z5871,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),Z4192,Z7425,(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),Z4985,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2047,Z5586,Z2047,Z2047⟩,⟨(R u57 Z2935 57),(R Z6791 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z599,(R (R Z4357 u27 27) u91 91),Z7582,Z599⟩,⟨Z1490,Z5233,Z1490,Z1490⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5712,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3352,Z6916,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z777 12),Z4535,(R Z7749 u28 28),(R u12 Z777 12)⟩,⟨Z1736,Z5377,Z1736,Z1736⟩,⟨(R u110 Z2495 110),(R Z5799 u107 107),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3608,(R Z7051 u116 116),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,Z7077,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4575,Z7788,(R u65 Z843 65)⟩,⟨Z1768,Z5400,Z1768,Z1768⟩,⟨(R Z2582 u54 54),Z5819,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨Z265,Z3861,Z7275,Z265⟩,⟨Z1064,Z4707,Z1064,Z1064⟩,⟨Z1931,(R (R (R Z5479 u27 27) u91 91) u107 107),Z1931,Z1931⟩,⟨Z2836,Z6653,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),Z4263,Z7462,(R u1 Z398 1)⟩,⟨Z1223,(R Z5022 u107 107),Z1223,Z1223⟩,⟨Z2076,Z5649,Z2076,Z2076⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6843 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z657,Z4408,(R Z7621 u116 116),Z657⟩,⟨(R Z1601 u91 91),Z5291,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2347 u125 125),Z5750,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3443,Z6940,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R Z7134 u28 28),(R u65 Z32 65)⟩,⟨Z897,(R Z4603 u107 107),Z7831,Z897⟩,⟨(R Z1817 u107 107),(R (R Z5421 u27 27) u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,Z5839,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z302 7),Z3884,Z7301,(R u7 Z302 7)⟩,⟨Z1103,Z4933,Z1103,Z1103⟩,⟨(R Z1973 u118 118),(R (R Z5496 u27 27) u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2863,Z6740,Z2863,Z2863⟩⟩,⟨⟨Z459,Z4307,(R Z7491 u28 28),Z459⟩,⟨Z1288,Z5043,Z1288,Z1288⟩,⟨(R Z2131 u107 107),(R Z5676 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z6871,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z699 u94 94),Z4451,Z7659,(R Z699 u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5321 u27 27) u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2407,Z5770,Z2407,Z2407⟩,⟨Z3501,Z6981,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,Z7171,(R u65 Z64 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z4640,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1834,(R (R Z5444 u27 27) u91 91),Z1834,Z1834⟩,⟨Z2672,Z5857,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z327 71),(R Z4088 u107 107),Z7364,(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R (R Z4958 u27 27) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z5547,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2897,Z6772,Z2897,Z2897⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z4336 u27 27) u91 91) u107 107),Z7546,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u84 Z1435 84),(R (R Z5208 u27 27) u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5697,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6895,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4496,Z7717,(R u71 Z745 71)⟩,⟨Z1706,Z5363,Z1706,Z1706⟩,⟨Z2451,Z5786,Z2451,Z2451⟩,⟨Z3547,Z7021,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3809,(R Z7225 u116 116),Z141⟩,⟨(R (R u84 Z1020 84) u116 116),Z4671,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1877,(R (R Z5462 u27 27) u91 91),Z1877,Z1877⟩,⟨(R (R Z2744 u54 54) u61 61),Z6029,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),Z4204,(R Z7432 u116 116),(R u7 Z343 7)⟩,⟨Z1196,Z4990,Z1196,Z1196⟩,⟨Z2053,Z5591,Z2053,Z2053⟩,⟨(R u57 Z2940 57),Z6806,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z623,(R (R Z4362 u27 27) u91 91),(R Z7591 u28 28),Z623⟩,⟨(R (R Z1498 u94 94) u125 125),Z5256,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5718 u107 107),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨Z794,Z4544,(R Z7756 u28 28),Z794⟩,⟨Z1746,Z5381,Z1746,Z1746⟩,⟨(R u57 Z2512 57),(R Z5803 u107 107),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,Z7056,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,Z7089,(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4580,Z7798,(R u65 Z854 65)⟩,⟨Z1777,Z5404,Z1777,Z1777⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z5823,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z270,Z3868,Z7280,Z270⟩,⟨Z1073,Z4722,Z1073,Z1073⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5483 u27 27) u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2850,Z6715,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z422 65),Z4275,Z7471,(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),Z5030,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2080,Z5661,Z2080,Z2080⟩,⟨(R u57 Z3021 57),Z6850,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4420,(R Z7630 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1605 u91 91),Z5299,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5755 u107 107),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3449,Z6952,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,Z7146,(R u1 Z36 1)⟩,⟨(R u84 Z903 84),(R Z4614 u107 107),(R Z7842 u116 116),(R u84 Z903 84)⟩,⟨Z1822,(R (R Z5426 u27 27) u91 91),Z1822,Z1822⟩,⟨Z2658,Z5843,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z308 7),Z4059,Z7314,(R u7 Z308 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4946,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1986 7),(R (R Z5500 u27 27) u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2868,Z6748,Z2868,Z2868⟩⟩,⟨⟨Z483,(R (R Z4319 u27 27) u91 91),Z7505,Z483⟩,⟨(R Z1312 u28 28),Z5047,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2161 u46 46),Z5680,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3211,(R Z6881 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z714 7),Z4463,Z7673,(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R (R Z5326 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2413,Z5774,Z2413,Z2413⟩,⟨Z3517,(R Z6995 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,Z7190,(R u65 Z68 65)⟩,⟨(R u84 Z997 84),Z4647,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1838 44),(R (R Z5448 u27 27) u91 91),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2680,Z5861,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z331 71),Z4100,Z7383,(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R (R Z4962 u27 27) u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z5562,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6781,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R (R Z4343 u27 27) u91 91),(R Z7555 u116 116),(R u44 (R u12 Z550 12) 44)⟩,⟨Z1461,(R (R Z5212 u27 27) u91 91),Z1461,Z1461⟩,⟨(R u44 Z2250 44),Z5702,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3321,Z6900,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z751 71),Z4508,Z7722,(R u71 Z751 71)⟩,⟨Z1718,Z5369,Z1718,Z1718⟩,⟨(R u44 Z2459 44),(R Z5790 u107 107),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3564,Z7026,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3824,Z7245,(R u84 Z186 84)⟩,⟨Z1032,Z4680,Z1032,Z1032⟩,⟨Z1903,(R (R Z5467 u27 27) u91 91),Z1903,Z1903⟩,⟨Z2764,Z6269,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z363 71),Z4216,Z7441,(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z5001,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2059,Z5611,Z2059,Z2059⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,Z4379,(R Z7596 u28 28),Z635⟩,⟨Z1563,Z5270,Z1563,Z1563⟩,⟨(R (R Z2316 u46 46) u61 61),Z5725,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3378,Z6925,Z3378,Z3378⟩⟩,⟨⟨(R Z805 u76 76),(R Z4554 u107 107),(R (R Z7766 u28 28) u116 116),(R Z805 u76 76)⟩,⟨Z1753,(R Z5386 u107 107),Z1753,Z1753⟩,⟨(R u121 Z2538 121),(R Z5807 u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3617,Z7061,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z7069,(R u1 Z4 1)⟩,⟨(R Z810 u76 76),Z4562,Z7776,(R Z810 u76 76)⟩,⟨Z1759,Z5391,Z1759,Z1759⟩,⟨(R u121 Z2548 121),(R Z5812 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3833,(R Z7254 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,Z4695,Z1051,Z1051⟩,⟨Z1920,(R (R Z5472 u27 27) u91 91),Z1920,Z1920⟩,⟨(R Z2771 u125 125),(R Z6341 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4240,(R Z7450 u28 28),(R u71 Z368 71)⟩,⟨Z1212,Z5010,Z1212,Z1212⟩,⟨Z2068,Z5632,Z2068,Z2068⟩,⟨(R u121 Z2961 121),Z6823,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z647,Z4391,Z7604,Z647⟩,⟨Z1582,Z5276,Z1582,Z1582⟩,⟨(R u110 Z2323 110),Z5738,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3386,Z6933,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7118 u28 28),(R u65 Z25 65)⟩,⟨Z882,Z4587,(R Z7817 u116 116),Z882⟩,⟨Z1792,Z5410,Z1792,Z1792⟩,⟨Z2613,Z5832,Z2613,Z2613⟩⟩,⟨⟨Z290,Z3877,Z7293,Z290⟩,⟨Z1079,Z4732,Z1079,Z1079⟩,⟨(R u110 Z1955 110),(R (R Z5489 u27 27) u91 91),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2855,Z6725,Z2855,Z2855⟩⟩,⟨⟨Z436,Z4288,Z7478,Z436⟩,⟨(R u57 Z1244 57),Z5036,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),Z5667,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6861 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,Z4432,(R Z7641 u116 116),Z683⟩,⟨(R (R Z1630 u30 30) u64 64),Z5310,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z5760 u107 107),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3458,Z6968,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,Z7158,(R u1 Z41 1)⟩,⟨Z908,Z4624,Z908,Z908⟩,⟨(R u44 Z1827 44),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2663 u116 116),Z5849,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4071,Z7338,(R u71 Z319 71)⟩,⟨Z1129,Z4951,Z1129,Z1129⟩,⟨(R u7 Z1995 7),(R (R Z5506 u27 27) u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2875,Z6755,Z2875,Z2875⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4324 u27 27) u91 91),(R Z7520 u116 116),(R Z489 u76 76)⟩,⟨Z1328,Z5053,Z1328,Z1328⟩,⟨(R u44 Z2194 44),Z5689,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6888,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4478 u107 107),(R Z7691 u28 28),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5352,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2427,Z5779,Z2427,Z2427⟩,⟨Z3528,Z7006,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,Z7199,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1004 84),Z4658,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5453 u27 27) u91 91),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R Z2691 u20 20),Z5868,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z336 7),Z4115,(R Z7413 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),Z4977,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2041,Z5576,Z2041,Z2041⟩,⟨(R (R Z2929 u116 116) u128 128),Z6786,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),(R (R Z4350 u27 27) u91 91),Z7572,(R u44 (R u12 Z559 12) 44)⟩,⟨Z1484,(R (R Z5217 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5709,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3335,Z6908,Z3335,Z3335⟩⟩,⟨⟨(R u12 Z771 12),Z4527,(R Z7742 u28 28),(R u12 Z771 12)⟩,⟨Z1730,Z5374,Z1730,Z1730⟩,⟨(R u110 Z2482 110),(R Z5796 u107 107),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3589,(R Z7043 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,Z7073,(R u1 Z11 1)⟩,⟨(R u1 Z823 1),Z4571,Z7782,(R u1 Z823 1)⟩,⟨Z1763,Z5397,Z1763,Z1763⟩,⟨Z2560,(R Z5816 u107 107),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,Z7262,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,Z4702,Z1058,Z1058⟩,⟨Z1924,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1924,Z1924⟩,⟨Z2830,(R Z6545 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z387,(R (R Z4255 u27 27) u91 91),Z7458,Z387⟩,⟨(R u84 Z1219 84),Z5017,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2073,Z5641,Z2073,Z2073⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z652,Z4400,Z7615,Z652⟩,⟨Z1594,(R Z5283 u107 107),Z1594,Z1594⟩,⟨Z2334,Z5744,Z2334,Z2334⟩,⟨Z3427,Z6937,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7130 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R Z4598 u107 107),(R Z7825 u116 116),(R u84 Z891 84)⟩,⟨Z1814,Z5415,Z1814,Z1814⟩,⟨Z2632,Z5836,Z2632,Z2632⟩⟩,⟨⟨Z296,Z3881,(R Z7297 u28 28),Z296⟩,⟨(R (R Z1100 u30 30) u54 54),Z4927,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,(R (R Z5493 u27 27) u91 91),Z1963,Z1963⟩,⟨Z2859,Z6733,Z2859,Z2859⟩⟩,⟨⟨(R u12 Z452 12),Z4296,(R Z7486 u116 116),(R u12 Z452 12)⟩,⟨(R u121 Z1271 121),Z5040,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z5671,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6867 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u110 Z691 110),Z4443,(R (R Z7650 u28 28) u116 116),(R u110 Z691 110)⟩,⟨Z1640,(R (R (R Z5318 u27 27) u91 91) u107 107),Z1640,Z1640⟩,⟨Z2402,Z5766,Z2402,Z2402⟩,⟨Z3491,Z6976,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7165 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z938 u20 20) u27 27),Z4632,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1831,(R (R Z5441 u27 27) u91 91),Z1831,Z1831⟩,⟨Z2668,Z5854,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),Z4083,(R Z7356 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1139 7),(R (R Z4955 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),Z5519,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2884,Z6764,Z2884,Z2884⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4332 u27 27) u91 91),Z7536,(R Z519 u27 27)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5198,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u44 Z2243 44),Z5694,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3257,Z6892,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z739 71),Z4490,Z7706,(R u71 Z739 71)⟩,⟨(R u65 Z1701 65),Z5360,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2448 u107 107),Z5783,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3534,Z7016,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,Z7220,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1013 84),Z4665,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5458 u27 27) u91 91),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5872,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4195 u27 27) u91 91),Z7427,(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),Z4986,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2050,Z5588,Z2050,Z2050⟩,⟨(R u57 Z2936 57),Z6793,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z609,(R (R Z4358 u27 27) u91 91),(R Z7588 u28 28),Z609⟩,⟨(R (R Z1495 u94 94) u125 125),Z5240,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u44 Z2259 44),Z5713,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3353,Z6917,Z3353,Z3353⟩⟩,⟨⟨Z782,Z4536,(R (R Z7752 u28 28) u116 116),Z782⟩,⟨Z1738,Z5378,Z1738,Z1738⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z5800 u107 107),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3609,Z7053,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R Z7080 u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4576,(R Z7789 u116 116),(R u65 Z849 65)⟩,⟨Z1770,Z5401,Z1770,Z1770⟩,⟨(R Z2585 u54 54),Z5820,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z267,Z3862,(R Z7276 u116 116),Z267⟩,⟨Z1067,Z4708,Z1067,Z1067⟩,⟨Z1937,(R (R (R Z5480 u27 27) u91 91) u107 107),Z1937,Z1937⟩,⟨Z2842,Z6661,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z415 65),Z4264,Z7465,(R u65 Z415 65)⟩,⟨Z1224,(R Z5023 u107 107),Z1224,Z1224⟩,⟨Z2077,Z5650,Z2077,Z2077⟩,⟨Z3018,(R Z6845 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z663,Z4412,Z7622,Z663⟩,⟨(R Z1602 u91 91),Z5293,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5752,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3445,Z6943,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3733,(R (R Z7135 u28 28) u116 116),(R u65 Z33 65)⟩,⟨Z899,(R Z4606 u107 107),(R Z7835 u116 116),Z899⟩,⟨Z1818,(R (R (R Z5422 u27 27) u91 91) u107 107),Z1818,Z1818⟩,⟨Z2655,Z5840,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z304 7),Z3885,Z7304,(R u7 Z304 7)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨Z1977,(R (R Z5497 u27 27) u91 91),Z1977,Z1977⟩,⟨Z2864,Z6741,Z2864,Z2864⟩⟩,⟨⟨Z472,Z4308,Z7494,Z472⟩,⟨Z1296,Z5044,Z1296,Z1296⟩,⟨Z2136,(R Z5677 u107 107),Z2136,Z2136⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),(R Z6872 u116 116),(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z705,Z4452,Z7661,Z705⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5323 u27 27) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2408,Z5771,Z2408,Z2408⟩,⟨Z3503,Z6986,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R Z7172 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),Z4642,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 Z1835 44),(R (R (R Z5445 u27 27) u91 91) u107 107),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2674,Z5858,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z328 71),Z4091,Z7371,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R (R Z4959 u27 27) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z5549,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6773,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4339 u27 27) u91 91),Z7549,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u84 Z1438 84),(R (R Z5209 u27 27) u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2247 44),Z5698,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6896,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4498,Z7718,(R u71 Z746 71)⟩,⟨Z1712,Z5366,Z1712,Z1712⟩,⟨(R Z2452 u107 107),Z5787,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3550,Z7022,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3818,Z7232,(R u12 Z152 12)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4675,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1879,(R (R (R Z5464 u27 27) u91 91) u107 107),Z1879,Z1879⟩,⟨(R Z2745 u61 61),Z6041,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z4206,Z7437,(R u7 Z344 7)⟩,⟨Z1197,Z4995,Z1197,Z1197⟩,⟨Z2055,Z5597,Z2055,Z2055⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,(R (R Z4364 u27 27) u91 91),(R Z7592 u28 28),Z625⟩,⟨(R Z1499 u125 125),Z5264,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2295,(R Z5721 u107 107),Z2295,Z2295⟩,⟨Z3373,(R Z6922 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z798,Z4546,(R (R Z7757 u28 28) u116 116),Z798⟩,⟨Z1749,(R Z5382 u107 107),Z1749,Z1749⟩,⟨(R u57 Z2515 57),(R Z5804 u107 107),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3614,Z7057,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R Z7097 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4582,(R Z7801 u116 116),(R u65 Z856 65)⟩,⟨Z1787,Z5405,Z1787,Z1787⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z5825,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z271,Z3873,(R Z7281 u116 116),Z271⟩,⟨Z1074,Z4724,Z1074,Z1074⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5484 u27 27) u91 91),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2851,Z6716,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z424 65),Z4276,(R Z7472 u116 116),(R u65 Z424 65)⟩,⟨Z1228,Z5031,Z1228,Z1228⟩,⟨Z2081,(R Z5663 u107 107),Z2081,Z2081⟩,⟨(R u57 Z3029 57),Z6856,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4427,Z7631,(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z5756 u107 107),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,⟨Z3451,Z6953,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,Z7147,(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R Z4615 u107 107),(R Z7846 u116 116),(R u84 Z904 84)⟩,⟨(R u44 Z1823 44),(R (R Z5428 u27 27) u91 91),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2659,Z5845,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z309 7),Z4060,(R Z7322 u28 28),(R u7 Z309 7)⟩,⟨(R Z1125 u118 118),Z4947,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1987 7),(R (R Z5501 u27 27) u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2869,Z6749,Z2869,Z2869⟩⟩,⟨⟨Z485,(R (R Z4320 u27 27) u91 91),Z7506,Z485⟩,⟨(R (R Z1314 u28 28) u30 30),Z5049,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u110 Z2169 110),Z5683,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3228,Z6884,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z716 7),Z4464,Z7675,(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5334,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2415,Z5775,Z2415,Z2415⟩,⟨Z3519,(R Z6996 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3784,Z7191,(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z4651,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1845,(R (R Z5449 u27 27) u91 91),Z1845,Z1845⟩,⟨Z2683,Z5862,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z332 71),Z4103,(R Z7386 u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R (R Z4963 u27 27) u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),Z5564,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2914,Z6782,Z2914,Z2914⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4344 u27 27) u91 91),Z7556,(R u12 Z551 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5213 u27 27) u91 91) u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5703,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3325,Z6901,Z3325,Z3325⟩⟩,⟨⟨Z754,Z4515,Z7724,Z754⟩,⟨Z1723,Z5370,Z1723,Z1723⟩,⟨(R u44 Z2461 44),(R Z5791 u107 107),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3566,Z7035,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3827,(R Z7246 u116 116),(R Z189 u76 76)⟩,⟨Z1044,Z4682,Z1044,Z1044⟩,⟨Z1909,(R (R Z5468 u27 27) u91 91),Z1909,Z1909⟩,⟨(R (R Z2766 u118 118) u125 125),Z6281,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4224,Z7443,(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),Z5004,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2061,Z5613,Z2061,Z2061⟩,⟨(R (R u57 Z2948 57) u61 61),Z6812,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z637,Z4380,Z7598,Z637⟩,⟨(R Z1574 u27 27),Z5271,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5730,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3380,Z6926,Z3380,Z3380⟩⟩,⟨⟨(R Z806 u76 76),(R Z4555 u107 107),(R Z7767 u28 28),(R Z806 u76 76)⟩,⟨Z1754,(R Z5387 u107 107),Z1754,Z1754⟩,⟨(R u121 Z2541 121),(R Z5808 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,Z7062,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7070,(R u1 Z5 1)⟩,⟨Z811,Z4564,Z7779,Z811⟩,⟨Z1760,Z5393,Z1760,Z1760⟩,⟨(R u121 Z2550 121),(R Z5813 u107 107),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R (R Z7255 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,Z4696,Z1053,Z1053⟩,⟨Z1921,(R (R (R Z5473 u27 27) u91 91) u107 107),Z1921,Z1921⟩,⟨Z2825,Z6377,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z369 71),Z4244,(R (R Z7451 u28 28) u116 116),(R u71 Z369 71)⟩,⟨(R u84 Z1213 84),Z5011,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2069,Z5635,Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z6830,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z649,Z4392,Z7606,Z649⟩,⟨Z1583,(R Z5278 u107 107),Z1583,Z1583⟩,⟨(R u110 Z2325 110),Z5740,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3388,Z6934,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3691,Z7119,(R u65 Z26 65)⟩,⟨(R Z885 u20 20),(R Z4591 u107 107),Z7818,(R Z885 u20 20)⟩,⟨Z1794,Z5412,Z1794,Z1794⟩,⟨Z2619,Z5833,Z2619,Z2619⟩⟩,⟨⟨Z293,Z3878,Z7294,Z293⟩,⟨Z1082,Z4921,Z1082,Z1082⟩,⟨Z1957,(R (R Z5490 u27 27) u91 91),Z1957,Z1957⟩,⟨Z2856,(R Z6729 u116 116),Z2856,Z2856⟩⟩,⟨⟨Z440,Z4291,Z7480,Z440⟩,⟨(R u57 Z1245 57),Z5037,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),Z5668,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3055 121),Z6863,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u110 Z685 110),(R Z4435 u107 107),(R Z7643 u28 28),(R u110 Z685 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5312,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5761,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3469,Z6973,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7160,(R u1 Z42 1)⟩,⟨Z909,Z4627,Z909,Z909⟩,⟨Z1828,(R (R Z5436 u27 27) u91 91),Z1828,Z1828⟩,⟨(R Z2664 u116 116),Z5850,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4072,Z7340,(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),(R (R Z4952 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),(R (R Z5507 u27 27) u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2876,Z6757,Z2876,Z2876⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4327 u27 27) u91 91),(R Z7525 u28 28),(R Z490 u76 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5054,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u44 Z2196 44),Z5691,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3254,Z6889,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z725 7),(R Z4480 u107 107),(R (R Z7695 u28 28) u116 116),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5353,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2435,Z5780,Z2435,Z2435⟩,⟨Z3530,(R Z7007 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3800,(R Z7200 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1007 84),Z4659,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1867 u116 116),(R (R Z5454 u27 27) u91 91),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2692 u20 20),Z5869,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z337 7),Z4116,Z7417,(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),Z4979,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2042,Z5582,Z2042,Z2042⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6787,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R (R Z4352 u27 27) u91 91),Z7577,(R u44 (R u12 Z561 12) 44)⟩,⟨Z1485,(R (R Z5220 u27 27) u91 91),Z1485,Z1485⟩,⟨(R u44 Z2256 44),Z5710,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3341,Z6911,Z3341,Z3341⟩⟩,⟨⟨Z774,Z4528,(R Z7743 u28 28),Z774⟩,⟨Z1734,Z5375,Z1734,Z1734⟩,⟨(R u110 Z2484 110),(R Z5797 u107 107),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3595,Z7044,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,Z7075,(R u1 Z13 1)⟩,⟨(R u1 Z828 1),Z4572,Z7784,(R u1 Z828 1)⟩,⟨Z1764,Z5398,Z1764,Z1764⟩,⟨Z2576,Z5817,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,Z7266,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,Z4703,Z1060,Z1060⟩,⟨Z1925,(R (R (R Z5477 u27 27) u91 91) u107 107),Z1925,Z1925⟩,⟨Z2831,(R Z6549 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4256 u27 27) u91 91),(R Z7459 u116 116),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),Z5018,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2074,Z5645,Z2074,Z2074⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z653,Z4403,Z7618,Z653⟩,⟨Z1595,(R Z5284 u107 107),Z1595,Z1595⟩,⟨Z2336,Z5745,Z2336,Z2336⟩,⟨Z3428,Z6938,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R Z7131 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z892 84),(R Z4599 u107 107),Z7826,(R u84 Z892 84)⟩,⟨(R Z1815 u107 107),Z5417,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2635,Z5837,Z2635,Z2635⟩⟩,⟨⟨Z297,Z3882,Z7298,Z297⟩,⟨(R (R Z1101 u30 30) u54 54),Z4930,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u110 Z1965 110),(R (R Z5494 u27 27) u91 91),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2860,(R Z6738 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R u12 Z453 12),Z4300,Z7487,(R u12 Z453 12)⟩,⟨(R u121 Z1279 121),Z5041,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z5672 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z6868,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u110 Z693 110),Z4447,Z7654,(R u110 Z693 110)⟩,⟨Z1649,(R (R Z5319 u27 27) u91 91),Z1649,Z1649⟩,⟨Z2403,Z5768,Z2403,Z2403⟩,⟨Z3498,Z6979,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7166,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4635,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z1832 44),(R (R Z5442 u27 27) u91 91),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2669,Z5855,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),Z4084,(R (R Z7360 u28 28) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1141 7),(R (R Z4956 u27 27) u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),Z5530,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2885,Z6766,Z2885,Z2885⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4334 u27 27) u91 91) u107 107),(R Z7537 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R u84 Z1431 84),Z5204,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2244 44),Z5695,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6893,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4491,Z7712,(R u71 Z740 71)⟩,⟨(R u65 Z1703 65),Z5361,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2449 u107 107),Z5784,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3545,Z7019,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,Z7221,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4666,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1871,(R (R Z5459 u27 27) u91 91),Z1871,Z1871⟩,⟨(R (R Z2741 u54 54) u61 61),Z5977,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4196 u27 27) u91 91),Z7428,(R u7 Z341 7)⟩,⟨Z1182,Z4988,Z1182,Z1182⟩,⟨Z2051,(R Z5589 u107 107),Z2051,Z2051⟩,⟨(R u57 Z2937 57),Z6799,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z620,(R (R Z4359 u27 27) u91 91),(R Z7589 u28 28),Z620⟩,⟨(R (R Z1496 u94 94) u125 125),Z5245,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5715,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3357,Z6918,Z3357,Z3357⟩⟩,⟨⟨Z787,Z4539,(R Z7753 u28 28),Z787⟩,⟨Z1740,Z5379,Z1740,Z1740⟩,⟨Z2507,(R Z5801 u107 107),Z2507,Z2507⟩,⟨Z3610,Z7054,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,Z7081,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4578,Z7795,(R u65 Z851 65)⟩,⟨Z1773,Z5402,Z1773,Z1773⟩,⟨(R Z2586 u54 54),Z5821,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z268,Z3864,Z7277,Z268⟩,⟨Z1070,Z4712,Z1070,Z1070⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5481 u27 27) u91 91),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2843,Z6685,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z418 65),Z4268,(R Z7466 u116 116),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R Z5025 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2078,Z5652,Z2078,Z2078⟩,⟨(R u57 Z3019 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z673 u30 30),Z4416,(R Z7625 u116 116),(R Z673 u30 30)⟩,⟨Z1603,Z5296,Z1603,Z1603⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z5753 u107 107),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3446,(R Z6944 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7139,(R u65 Z34 65)⟩,⟨(R u84 Z901 84),(R Z4607 u107 107),Z7836,(R u84 Z901 84)⟩,⟨(R u44 Z1820 44),(R (R Z5423 u27 27) u91 91),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2656,Z5841,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z306 7),Z3886,(R Z7305 u116 116),(R u7 Z306 7)⟩,⟨Z1108,(R (R Z4937 u27 27) u91 91),Z1108,Z1108⟩,⟨(R u7 Z1981 7),(R (R Z5498 u27 27) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2865,Z6742,Z2865,Z2865⟩⟩,⟨⟨Z473,(R (R Z4316 u27 27) u91 91),Z7495,Z473⟩,⟨(R (R Z1310 u28 28) u30 30),Z5045,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2140 44),(R Z5678 u107 107),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z6873,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4456,Z7667,(R u7 Z707 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5324 u27 27) u91 91),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2411,Z5772,Z2411,Z2411⟩,⟨Z3505,(R Z6990 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,Z7173,(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z4643,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u44 Z1836 44),(R (R Z5446 u27 27) u91 91),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2677,Z5859,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z329 71),Z4092,(R Z7375 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z4960 u27 27) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),(R Z5555 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6777 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4340 u27 27) u91 91),Z7552,(R u12 Z547 12)⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5210 u27 27) u91 91),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u44 Z2248 44),Z5699,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3318,Z6898,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z748 71),Z4502,Z7720,(R u71 Z748 71)⟩,⟨Z1713,Z5367,Z1713,Z1713⟩,⟨(R Z2453 u107 107),Z5788,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3551,Z7024,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,Z7241,(R Z164 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4676,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1893,(R (R Z5465 u27 27) u91 91),Z1893,Z1893⟩,⟨Z2758,Z6073,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z361 71),Z4214,Z7438,(R u71 Z361 71)⟩,⟨Z1198,Z4996,Z1198,Z1198⟩,⟨Z2056,Z5606,Z2056,Z2056⟩,⟨(R u57 Z2945 57),Z6809,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z628,(R (R Z4368 u27 27) u91 91),(R Z7594 u28 28),Z628⟩,⟨Z1553,Z5266,Z1553,Z1553⟩,⟨Z2310,(R Z5723 u107 107),Z2310,Z2310⟩,⟨Z3375,Z6923,Z3375,Z3375⟩⟩,⟨⟨Z800,Z4548,(R Z7758 u28 28),Z800⟩,⟨Z1750,(R Z5383 u107 107),Z1750,Z1750⟩,⟨(R u57 Z2518 57),(R Z5805 u107 107),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,(R Z7058 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7101,(R u65 Z22 65)⟩,⟨Z859,Z4583,(R Z7806 u116 116),Z859⟩,⟨Z1788,Z5406,Z1788,Z1788⟩,⟨(R (R Z2610 u116 116) u122 122),Z5826,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z285,Z3874,Z7282,Z285⟩,⟨Z1075,Z4727,Z1075,Z1075⟩,⟨Z1951,(R (R Z5486 u27 27) u91 91),Z1951,Z1951⟩,⟨Z2852,Z6718,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z427 65),Z4283,Z7474,(R u65 Z427 65)⟩,⟨Z1232,Z5032,Z1232,Z1232⟩,⟨Z2082,Z5664,Z2082,Z2082⟩,⟨(R u57 Z3030 57),Z6857,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4428,(R Z7632 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,Z5305,Z1614,Z1614⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z5757 u107 107),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3454,(R Z6957 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,Z7149,(R u1 Z38 1)⟩,⟨(R u84 Z905 84),(R Z4616 u107 107),Z7847,(R u84 Z905 84)⟩,⟨Z1824,(R (R Z5429 u27 27) u91 91),Z1824,Z1824⟩,⟨(R Z2660 u116 116),Z5846,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4063 u27 27) u91 91),Z7323,(R u7 Z316 7)⟩,⟨(R (R Z1126 u94 94) u118 118),Z4948,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1990 7),(R (R Z5502 u27 27) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2872,Z6751,Z2872,Z2872⟩⟩,⟨⟨Z486,(R (R Z4321 u27 27) u91 91),(R Z7510 u116 116),Z486⟩,⟨Z1316,Z5050,Z1316,Z1316⟩,⟨Z2171,Z5685,Z2171,Z2171⟩,⟨Z3231,Z6885,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z719 7),Z4467,(R Z7676 u116 116),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z5336,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2423,Z5776,Z2423,Z2423⟩,⟨Z3521,(R (R Z6999 u28 28) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R Z7192 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z4652,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1848,(R (R Z5450 u27 27) u91 91),Z1848,Z1848⟩,⟨(R Z2688 u20 20),Z5864,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u71 Z333 71),Z4104,Z7405,(R u71 Z333 71)⟩,⟨(R u71 Z1163 71),(R (R Z4964 u27 27) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z5572,Z2030,Z2030⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z6783 u28 28),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R (R Z4346 u27 27) u91 91),(R Z7566 u116 116),(R u44 (R u12 Z553 12) 44)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5214 u27 27) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5704,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3326,Z6902,Z3326,Z3326⟩⟩,⟨⟨Z758,Z4516,(R Z7730 u116 116),Z758⟩,⟨Z1724,Z5371,Z1724,Z1724⟩,⟨Z2463,(R Z5792 u107 107),Z2463,Z2463⟩,⟨Z3568,(R Z7036 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z194,Z3828,Z7247,Z194⟩,⟨Z1046,Z4686,Z1046,Z1046⟩,⟨Z1911,(R (R Z5469 u27 27) u91 91),Z1911,Z1911⟩,⟨(R (R Z2767 u118 118) u125 125),Z6313,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4228,(R Z7444 u28 28),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),Z5006,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2062,Z5615,Z2062,Z2062⟩,⟨(R u121 Z2955 121),Z6815,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z638,Z4383,Z7599,Z638⟩,⟨Z1577,Z5272,Z1577,Z1577⟩,⟨(R (R Z2319 u46 46) u61 61),Z5734,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,Z6929,Z3382,Z3382⟩⟩,⟨⟨(R Z807 u76 76),(R Z4556 u107 107),(R (R Z7768 u28 28) u116 116),(R Z807 u76 76)⟩,⟨Z1755,(R Z5388 u107 107),Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R Z5809 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z7066 u116 116),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,Z7071,(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4567,(R Z7780 u116 116),(R u1 Z814 1)⟩,⟨Z1761,Z5395,Z1761,Z1761⟩,⟨(R u121 Z2551 121),(R Z5814 u107 107),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,Z7258,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,Z4699,Z1054,Z1054⟩,⟨Z1922,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1922,Z1922⟩,⟨Z2826,(R Z6409 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z370 71),Z4246,Z7455,(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),Z5013,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2070,Z5636,Z2070,Z2070⟩,⟨(R u121 Z2963 121),Z6832,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z650,Z4396,Z7612,Z650⟩,⟨Z1588,(R Z5279 u107 107),Z1588,Z1588⟩,⟨(R u110 Z2330 110),Z5741,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3390,Z6935,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3694,Z7122,(R u65 Z27 65)⟩,⟨(R Z887 u20 20),(R Z4594 u107 107),(R Z7821 u116 116),(R Z887 u20 20)⟩,⟨Z1797,Z5413,Z1797,Z1797⟩,⟨Z2620,Z5834,Z2620,Z2620⟩⟩,⟨⟨Z294,Z3879,Z7295,Z294⟩,⟨Z1088,Z4924,Z1088,Z1088⟩,⟨(R u110 Z1959 110),(R (R Z5491 u27 27) u91 91),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2857,Z6731,Z2857,Z2857⟩⟩,⟨⟨Z446,Z4292,(R Z7481 u116 116),Z446⟩,⟨(R u121 Z1268 121),Z5038,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2115 121),Z5669,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6864,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u110 Z687 110),Z4439,(R Z7646 u28 28),(R u110 Z687 110)⟩,⟨Z1637,(R (R Z5315 u27 27) u91 91),Z1637,Z1637⟩,⟨(R u110 Z2396 110),Z5763,(R u110 Z2396 110),(R u110 Z2396 110)⟩,⟨Z3470,Z6974,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R Z7161 u116 116),(R u1 Z43 1)⟩,⟨Z910,Z4628,Z910,Z910⟩,⟨(R u44 Z1829 44),(R (R Z5438 u27 27) u91 91),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2665,Z5851,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),Z4076,(R Z7341 u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z4953 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),(R (R Z5508 u27 27) u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2877,Z6758,Z2877,Z2877⟩⟩,⟨⟨Z491,(R (R Z4328 u27 27) u91 91),(R (R Z7529 u28 28) u116 116),Z491⟩,⟨(R (R Z1337 u94 94) u122 122),Z5055,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u44 Z2198 44),Z5692,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3255,Z6890,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z733 71),Z4486,Z7699,(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5355,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2437,Z5781,Z2437,Z2437⟩,⟨Z3531,Z7009,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,Z7209,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1008 84),Z4660,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R (R Z5455 u27 27) u91 91) u107 107),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2719,Z5870,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z338 7),Z4119,(R Z7421 u116 116),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R Z4982 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2044,Z5583,Z2044,Z2044⟩,⟨(R u57 Z2933 57),Z6790,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),(R (R Z4356 u27 27) u91 91),(R Z7578 u28 28),(R u44 (R u12 Z564 12) 44)⟩,⟨Z1487,(R (R Z5221 u27 27) u91 91),Z1487,Z1487⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5711,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3351,Z6914,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z775 12),Z4532,(R Z7748 u28 28),(R u12 Z775 12)⟩,⟨Z1735,Z5376,Z1735,Z1735⟩,⟨Z2489,(R Z5798 u107 107),Z2489,Z2489⟩,⟨Z3596,Z7047,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,Z7076,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4573,(R Z7785 u116 116),(R u65 Z840 65)⟩,⟨Z1766,Z5399,Z1766,Z1766⟩,⟨(R Z2581 u54 54),Z5818,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z247,Z3860,Z7272,Z247⟩,⟨Z1062,Z4704,Z1062,Z1062⟩,⟨Z1928,(R (R (R Z5478 u27 27) u91 91) u107 107),Z1928,Z1928⟩,⟨Z2834,Z6597,Z2834,Z2834⟩⟩,⟨⟨(R u1 Z392 1),Z4260,Z7461,(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),Z5019,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2075,Z5648,Z2075,Z2075⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6842 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z654,Z4404,Z7620,Z654⟩,⟨(R Z1600 u91 91),Z5290,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2339,Z5748,Z2339,Z2339⟩,⟨Z3441,Z6939,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R Z7132 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z894 84),(R Z4600 u107 107),(R Z7830 u116 116),(R u84 Z894 84)⟩,⟨(R Z1816 u107 107),(R (R Z5419 u27 27) u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,Z5838,Z2651,Z2651⟩⟩,⟨⟨Z298,Z3883,Z7300,Z298⟩,⟨(R (R Z1102 u30 30) u54 54),Z4931,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u110 Z1968 110),(R (R Z5495 u27 27) u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2862,Z6739,Z2862,Z2862⟩⟩,⟨⟨(R u12 Z456 12),Z4304,(R Z7488 u116 116),(R u12 Z456 12)⟩,⟨(R u121 Z1280 121),Z5042,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R Z5673 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6869,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u110 Z696 110),Z4448,(R Z7658 u116 116),(R u110 Z696 110)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5320 u27 27) u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2404,Z5769,Z2404,Z2404⟩,⟨Z3500,(R Z6980 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R Z7170 u116 116),(R u65 Z63 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z4636,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u44 Z1833 44),(R (R Z5443 u27 27) u91 91),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2671,Z5856,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z326 71),(R Z4087 u107 107),Z7363,(R u71 Z326 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4957 u27 27) u91 91) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z5540,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2888,Z6771,Z2888,Z2888⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4335 u27 27) u91 91) u107 107),Z7539,(R (R Z541 u76 76) u107 107)⟩,⟨Z1433,Z5206,Z1433,Z1433⟩,⟨(R u44 Z2245 44),Z5696,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6894,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4494,Z7715,(R u71 Z742 71)⟩,⟨(R u65 Z1704 65),Z5362,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2450 u107 107),Z5785,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3546,(R Z7020 u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,Z7224,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4668,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1874,(R (R Z5460 u27 27) u91 91),Z1874,Z1874⟩,⟨(R (R Z2743 u54 54) u61 61),Z6005,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4200,Z7431,(R u7 Z342 7)⟩,⟨Z1191,Z4989,Z1191,Z1191⟩,⟨Z2052,Z5590,Z2052,Z2052⟩,⟨(R u57 Z2939 57),Z6800,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z621,(R (R Z4360 u27 27) u91 91),(R Z7590 u28 28),Z621⟩,⟨(R (R Z1497 u94 94) u125 125),Z5253,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u44 (R u12 Z2261 12) 44),Z5716,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3359,Z6919,Z3359,Z3359⟩⟩,⟨⟨Z788,Z4540,(R Z7754 u28 28),Z788⟩,⟨Z1741,Z5380,Z1741,Z1741⟩,⟨(R u57 Z2509 57),(R Z5802 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,Z7055,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R Z7085 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4579,(R Z7796 u116 116),(R u65 Z853 65)⟩,⟨Z1776,Z5403,Z1776,Z1776⟩,⟨Z2596,Z5822,Z2596,Z2596⟩⟩,⟨⟨Z269,Z3866,Z7278,Z269⟩,⟨Z1072,Z4716,Z1072,Z1072⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5482 u27 27) u91 91),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2848,Z6713,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z421 65),Z4272,Z7468,(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),(R Z5027 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2079,Z5653,Z2079,Z2079⟩,⟨(R u57 Z3020 57),Z6849,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4419,Z7626,(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1604 u91 91),Z5297,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5754 u107 107),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3447,Z6951,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z7145,Z35⟩,⟨(R u84 Z902 84),(R Z4612 u107 107),Z7841,(R u84 Z902 84)⟩,⟨Z1821,(R (R Z5424 u27 27) u91 91),Z1821,Z1821⟩,⟨Z2657,Z5842,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z307 7),Z4056,Z7313,(R u7 Z307 7)⟩,⟨Z1114,Z4941,Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R (R Z5499 u27 27) u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2866,(R Z6746 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z476,(R (R Z4318 u27 27) u91 91),Z7503,Z476⟩,⟨(R (R Z1311 u28 28) u30 30),Z5046,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u44 Z2151 44),(R Z5679 u107 107),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6876 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4462,Z7672,(R u7 Z713 7)⟩,⟨Z1659,(R (R Z5325 u27 27) u91 91),Z1659,Z1659⟩,⟨Z2412,Z5773,Z2412,Z2412⟩,⟨Z3506,(R Z6993 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,Z7182,(R u65 Z67 65)⟩,⟨(R Z969 u91 91),Z4644,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1837,(R (R Z5447 u27 27) u91 91),Z1837,Z1837⟩,⟨Z2678,Z5860,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z330 71),Z4096,Z7377,(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R (R Z4961 u27 27) u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z5557 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6780,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4342 u27 27) u91 91),Z7554,(R u12 Z548 12)⟩,⟨Z1447,(R (R Z5211 u27 27) u91 91),Z1447,Z1447⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5701,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3319,(R Z6899 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z749 71),Z4506,(R Z7721 u116 116),(R u71 Z749 71)⟩,⟨Z1717,Z5368,Z1717,Z1717⟩,⟨Z2454,(R Z5789 u107 107),Z2454,Z2454⟩,⟨Z3563,(R Z7025 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3823,Z7242,(R u84 Z183 84)⟩,⟨Z1023,Z4679,Z1023,Z1023⟩,⟨Z1894,(R (R Z5466 u27 27) u91 91),Z1894,Z1894⟩,⟨Z2761,Z6077,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z362 71),Z4215,Z7439,(R u71 Z362 71)⟩,⟨Z1202,Z5000,Z1202,Z1202⟩,⟨Z2057,(R Z5608 u107 107),Z2057,Z2057⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z631,Z4372,(R (R Z7595 u28 28) u116 116),Z631⟩,⟨Z1557,(R Z5268 u107 107),Z1557,Z1557⟩,⟨Z2313,(R Z5724 u107 107),Z2313,Z2313⟩,⟨Z3376,Z6924,Z3376,Z3376⟩⟩,⟨⟨Z804,Z4551,(R (R Z7761 u28 28) u116 116),Z804⟩,⟨Z1752,(R Z5384 u107 107),Z1752,Z1752⟩,⟨(R u121 Z2535 121),(R Z5806 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z7059,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R Z7108 u28 28),(R u65 Z23 65)⟩,⟨Z864,Z4584,(R Z7810 u116 116),Z864⟩,⟨Z1789,Z5407,Z1789,Z1789⟩,⟨(R (R Z2611 u118 118) u122 122),Z5827,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z287,Z3875,(R Z7290 u116 116),Z287⟩,⟨Z1076,Z4728,Z1076,Z1076⟩,⟨(R u110 Z1952 110),(R (R Z5487 u27 27) u91 91),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2853,Z6720,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z430 65),Z4284,Z7476,(R u65 Z430 65)⟩,⟨Z1235,Z5033,Z1235,Z1235⟩,⟨Z2083,Z5665,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6858,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,Z4430,Z7634,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5308,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5758 u107 107),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3455,(R Z6961 u28 28),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3752,(R Z7150 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z906 84),(R Z4619 u107 107),(R Z7848 u116 116),(R u84 Z906 84)⟩,⟨Z1825,(R (R Z5431 u27 27) u91 91),Z1825,Z1825⟩,⟨(R Z2661 u116 116),Z5847,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4064 u27 27) u91 91),Z7326,(R u7 Z317 7)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4949,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1992 7),(R (R Z5504 u27 27) u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2873,Z6753,Z2873,Z2873⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4322 u27 27) u91 91),Z7515,(R Z487 u76 76)⟩,⟨Z1317,Z5051,Z1317,Z1317⟩,⟨(R u110 Z2180 110),Z5686,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6886,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4474,Z7677,(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5338,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2425,Z5777,Z2425,Z2425⟩,⟨Z3522,Z7002,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,Z7193,(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),Z4655,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1851,(R (R Z5451 u27 27) u91 91),Z1851,Z1851⟩,⟨(R Z2689 u20 20),Z5866,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z334,Z4108,Z7408,Z334⟩,⟨(R u71 Z1165 71),(R (R Z4965 u27 27) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2033,Z5574,Z2033,Z2033⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6784,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R (R Z4347 u27 27) u91 91),(R Z7568 u28 28),(R u44 (R u12 Z555 12) 44)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5215 u27 27) u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2253 44),Z5705,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3331,Z6905,Z3331,Z3331⟩⟩,⟨⟨(R u12 Z764 12),Z4523,(R Z7735 u28 28),(R u12 Z764 12)⟩,⟨Z1726,Z5372,Z1726,Z1726⟩,⟨(R u44 Z2472 44),(R Z5793 u107 107),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3569,Z7037,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3829,(R Z7248 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,Z4688,Z1047,Z1047⟩,⟨Z1914,(R (R Z5470 u27 27) u91 91),Z1914,Z1914⟩,⟨(R (R Z2769 u118 118) u125 125),Z6325,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4235,(R Z7446 u28 28),(R u71 Z366 71)⟩,⟨(R Z1208 u20 20),Z5007,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2064,(R Z5623 u107 107),Z2064,Z2064⟩,⟨(R u121 Z2956 121),Z6817,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z641,Z4384,Z7602,Z641⟩,⟨(R Z1579 u27 27),Z5273,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5736,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z6931,Z3384,Z3384⟩⟩,⟨⟨Z808,Z4559,Z7770,Z808⟩,⟨Z1757,(R Z5389 u107 107),Z1757,Z1757⟩,⟨(R u121 Z2544 121),(R Z5810 u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3620,Z7067,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33486 ok33486)
