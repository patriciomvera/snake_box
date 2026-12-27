import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32727 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9328574488) (lf 792723701350400036) (lf 57349)) (node (lf 98967590576290) (lf 1144013269854847028) (lf 98967590576290) (lf 98967590576290)) (node (lf 44535120453641) (lf 137997836664840) (lf 44535120453641) (lf 44535120453641)) (node (lf 110621361578709332567638062) (lf 7010555456314998652936) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 81000834017446539126980612) (lf 128649974513675) (lf 7453367408067613327408) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 1053944574500143162) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714443) (lf 1130496975293464602) (lf 16040714443) (lf 16040714443)) (node (lf 2089211) (lf 7231817308207136849932) (lf 2089211) (lf 2089211))) (node (node (lf 83418980732527781374738436) (lf 1026906483658555416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103915996881045) (lf 139646433181760) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043093) (lf 138000521019440) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195163) (lf 7010483405318030360596) (lf 3195163) (lf 3195163))) (node (node (lf 88521223397525) (lf 1144000075715231772) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 1144031961552732246) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 7453151213295266594824) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244369) (lf 882787995705966614) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1335435) (lf 11543830572) (lf 6789167522324991524902) (lf 1335435)) (node (lf 3288653861) (lf 900822184887795766) (lf 3288653861) (lf 3288653861)) (node (lf 14497161352) (lf 1130496974353940492) (lf 14497161352) (lf 14497161352)) (node (lf 1144045712696983758) (lf 882780299124572168) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 647199) (lf 14227767307) (lf 909828286778523704) (lf 647199)) (node (lf 8707709974640019669132) (lf 12482986042) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 1130507970812559392) (lf 14430134467) (lf 14430134467)) (node (lf 8523604031) (lf 7010501415318493364236) (lf 8523604031) (lf 8523604031))) (node (node (lf 84022336846697872777953286) (lf 102258876825624) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737953558581) (lf 1144042956669141056) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510263619740) (lf 1130525565012131902) (lf 121510263619740) (lf 121510263619740)) (node (lf 3522857) (lf 828743702276407316) (lf 3522857) (lf 3522857))) (node (node (lf 8117414157133615939724) (lf 117658213859356) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362477601) (lf 1117018059967332442) (lf 4362477601) (lf 4362477601)) (node (lf 7047274569) (lf 5903651732698609958920) (lf 7047274569) (lf 7047274569)) (node (lf 3473755) (lf 7453223280784909303834) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 1105974) (lf 8191183122324250886182) (lf 188423)) (node (lf 7046897713) (lf 128649974513718) (lf 7046897713) (lf 7046897713)) (node (lf 1053955576194228362) (lf 1103472078591655956) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 974899) (lf 972852293282758664) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 131950724382810) (lf 122052099571782) (lf 5435957257)) (node (lf 7583703085) (lf 9371999934020294885434) (lf 7583703085) (lf 7583703085)) (node (lf 119311307415701) (lf 137999715713060) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227907) (lf 8781415867995595816972) (lf 3227907) (lf 3227907))) (node (node (lf 31337759285257) (lf 13690830872) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120705081) (lf 131954818023496) (lf 8120705081) (lf 8120705081)) (node (lf 7181492323) (lf 138002266128458) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 6493974572352735019030) (lf 3359031) (lf 3359031))) (node (node (lf 87045020344130017658339344) (lf 11543167020) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734143692805) (lf 131957099724906) (lf 46734143692805) (lf 46734143692805)) (node (lf 131407546245323) (lf 720650714149552136) (lf 131407546245323) (lf 131407546245323)) (node (lf 3408231) (lf 6125057710773940551712) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1138699) (lf 1080966172666970123) (lf 7453277332776530870314) (lf 1138699)) (node (lf 129204227498147) (lf 15301640246) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062962225558880396) (lf 1130496975025029142) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 8191020978444014092300) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 1080989262411497483) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1026932871938015296) (lf 12148170899) (lf 12148170899)) (node (lf 118761685926038) (lf 137999849930790) (lf 118761685926038) (lf 118761685926038)) (node (lf 3211535) (lf 5682272796012252938260) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 1035953265466703896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 9150611993433217990732) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603336999258325028) (lf 6272523563778688778248) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3195205) (lf 747680008495218710) (lf 3195205) (lf 3195205))) (node (node (lf 12013854883) (lf 9371909854331165917228) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276696404162) (lf 9372063014101892137072) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16175177901) (lf 7231871349203642138632) (lf 16175177901) (lf 16175177901)) (node (lf 3359091) (lf 972865487422292000) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 1105944) (lf 7231979450987862016036) (lf 155659)) (node (lf 125356406571173) (lf 112162266251316) (lf 125356406571173) (lf 125356406571173)) (node (lf 48933703852101) (lf 1130525561388253192) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203907735787) (lf 792708308187611144) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552868493) (lf 109960491647048) (lf 999895880608383024) (lf 112711552868493)) (node (lf 130303739125925) (lf 109963645616186) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396576851988690042896) (lf 1130511268944838682) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056413) (lf 8191048000041778364428) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283283) (lf 11543085080) (lf 117110136283283) (lf 117110136283283)) (node (lf 9002857885867424645268) (lf 16107044928) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374647496) (lf 1130534360165761072) (lf 119311374647496) (lf 119311374647496)) (node (lf 3440925) (lf 720657311219318804) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 10469507100) (lf 86322065875085) (lf 86322065875085)) (node (lf 96111964126363120197550110) (lf 131955757547606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15973802210) (lf 6051207670890045292552) (lf 15973802210) (lf 15973802210)) (node (lf 3391829) (lf 909809593470238742) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597603) (lf 1035922481624170540) (lf 765703203097755686) (lf 1597603)) (node (lf 3825606695) (lf 12482723894) (lf 3825606695) (lf 3825606695)) (node (lf 58829979623499) (lf 1103489670241091596) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584211025) (lf 74772159971336) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187975) (lf 14362402902) (lf 1071961172301365310) (lf 1187975)) (node (lf 4228259887) (lf 1080966172667232314) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 137999447359520) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204511707326) (lf 8781388846397831544844) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 117657878806662) (lf 1116994970222805016) (lf 117657878806662) (lf 117657878806662)) (node (lf 4362543159) (lf 112163608428616) (lf 4362543159) (lf 4362543159)) (node (lf 12913288357382577569822) (lf 1130525565414785092) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3375405) (lf 7453367392674450538516) (lf 3375405) (lf 3375405))) (node (node (lf 2214846487) (lf 128653330300956) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1080992560946430042) (lf 5033730115) (lf 5033730115)) (node (lf 8121032805) (lf 693629114103578632) (lf 8121032805) (lf 8121032805)) (node (lf 3244383) (lf 747682205236772890) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1237127) (lf 126453166161974) (lf 7453340380972290916390) (lf 1237127)) (node (lf 10920940896786177097736) (lf 13422362678) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535388921925) (lf 1103483073708097556) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056437) (lf 5682263784414951669772) (lf 2056437) (lf 2056437))) (node (node (lf 9731940489) (lf 15436144742) (lf 122052770775110) (lf 9731940489)) (node (lf 11879678096) (lf 963880277192015936) (lf 11879678096) (lf 11879678096)) (node (lf 9003002017000365523092) (lf 137999715794980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 7010591487311040937996) (lf 3514795) (lf 3514795))) (node (node (lf 48930482233353) (lf 14362001432) (lf 48930482233353) (lf 48930482233353)) (node (lf 2031801) (lf 8855473093253559795784) (lf 2031801) (lf 2031801)) (node (lf 15369789603) (lf 16845176912) (lf 15369789603) (lf 15369789603)) (node (lf 3391803) (lf 6272631657866327261206) (lf 3391803) (lf 3391803))) (node (node (lf 10805805200) (lf 102266124582956) (lf 10805805200) (lf 10805805200)) (node (lf 112713432342723) (lf 139654083887216) (lf 112713432342723) (lf 112713432342723)) (node (lf 129207851638955) (lf 6789140484234552836104) (lf 129207851638955) (lf 129207851638955)) (node (lf 3228009) (lf 6789149504627947126816) (lf 3228009) (lf 3228009)))) (node (node (node (lf 614411) (lf 1144016569262653498) (lf 7231979454286396899370) (lf 614411)) (node (lf 1053936882281627786) (lf 16643981366) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 1130507970141470742) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 5903633720499123699724) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403111059) (lf 1080990363735162982) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 116554273030208) (lf 1482805) (lf 1482805)) (node (lf 48934106603593) (lf 137999850209318) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 675621314945531924) (lf 3326223) (lf 3326223))) (node (node (lf 102814874558611) (lf 1117024657037197336) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224227824150619963546) (lf 9150548947436481200212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307497435301) (lf 7453115184498247565320) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211591) (lf 7453277321781414592534) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 131952938975276) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 1130488177992351752) (lf 56630687883331) (lf 56630687883331)) (node (lf 8855504637150434525356) (lf 7969741112153366380552) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506547) (lf 7010510435711887654948) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 131950724382744) (lf 882795691616272420) (lf 548883)) (node (lf 3691372583) (lf 125356405981236) (lf 3691372583) (lf 3691372583)) (node (lf 57730333810761) (lf 1103463281961631756) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203907735759) (lf 7231979435594699227144) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 918828891648401546) (lf 1035937874786959432) (lf 855785089639366712) (lf 918828891648401546)) (node (lf 130304007577765) (lf 8486421110491804434490) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1130525562596212762) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 6272613637970259607564) (lf 2007229) (lf 2007229))) (node (node (lf 116560313360530) (lf 12080021528) (lf 116560313360530) (lf 116560313360530)) (node (lf 34638307680295) (lf 1053967664244621376) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 134702523088952) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 7010510426915794632724) (lf 3244321) (lf 3244321))) (node (node (lf 88521223348365) (lf 7896107269240841109532) (lf 88521223348365) (lf 88521223348365)) (node (lf 17047216314) (lf 9150639020528540401750) (lf 17047216314) (lf 17047216314)) (node (lf 130857387704486) (lf 7010438362724686807048) (lf 130857387704486) (lf 130857387704486)) (node (lf 3539285) (lf 6051252716781923729434) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 12080701492) (lf 7453277330577507614758) (lf 2483101701)) (node (lf 7046897703) (lf 109955995140150) (lf 7046897703) (lf 7046897703)) (node (lf 99740291179273090748661770) (lf 134699570298892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7583965233) (lf 1071931485487415304) (lf 7583965233) (lf 7583965233))) (node (node (lf 113259362467974) (lf 1035945571099918422) (lf 972885277557702724) (lf 113259362467974)) (node (lf 7449468971) (lf 128655343566906) (lf 7449468971) (lf 7449468971)) (node (lf 12544182333624451366932) (lf 1130494776941264932) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1040497) (lf 7453232280287582666764) (lf 1040497) (lf 1040497))) (node (node (lf 13745439023113) (lf 524312) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639543) (lf 8855392028460266979400) (lf 8120639543) (lf 8120639543)) (node (lf 14967029966) (lf 16442327110) (lf 14967029966) (lf 14967029966)) (node (lf 3522861) (lf 909808493958610964) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 8634112140179386712092) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 128658162139236) (lf 15235326147) (lf 15235326147)) (node (lf 8121032777) (lf 6051252706886319079432) (lf 8121032777) (lf 8121032777)) (node (lf 3514795) (lf 7010528444612839030810) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1677860873) (lf 918836587893719098) (lf 882796793409601574) (lf 1677860873)) (node (lf 58827831877675) (lf 1144026463994478646) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495239061920104516) (lf 1130514567077117972) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056403) (lf 6272559594774731063308) (lf 2056403) (lf 2056403))) (node (node (lf 11879456905) (lf 16107233392) (lf 122052770775120) (lf 11879456905)) (node (lf 1466419) (lf 1035937872303685696) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 134701181108260) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227913) (lf 7453340366678639755276) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252200188107194376) (lf 737304) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638576050203) (lf 9150548943038434689100) (lf 34638576050203) (lf 34638576050203)) (node (lf 15772442819) (lf 1130534363252768862) (lf 15772442819) (lf 15772442819)) (node (lf 3277119) (lf 738672809240461334) (lf 3277119) (lf 3277119))) (node (node (lf 2617548835) (lf 11543248940) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 9371981942711529554020) (lf 125907840311491) (lf 125907840311491)) (node (lf 9224435015574619766954) (lf 738665111048454152) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3457387) (lf 792721502327144480) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1663115) (lf 6040322059) (lf 8781532978078582079530) (lf 1663115)) (node (lf 1417261) (lf 1144042956669141046) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 137998776270870) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 6493929530858903093260) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 1080992560946429963) (lf 14161240211) (lf 14161240211)) (node (lf 1387137825643986964) (lf 14362001472) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106505241) (lf 138000118366250) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211543) (lf 7010456383720266088468) (lf 3211543) (lf 3211543))) (node (node (lf 102264984453258) (lf 94568469331996) (lf 102264984453258) (lf 102264984453258)) (node (lf 12685107373) (lf 128657088397396) (lf 12685107373) (lf 12685107373)) (node (lf 9003074083391570215076) (lf 5682263782215928414216) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342663) (lf 7969822184643240591382) (lf 3342663) (lf 3342663))) (node (node (lf 6778363941) (lf 9150611975841031946284) (lf 6778363941) (lf 6778363941)) (node (lf 98531217821735768159698950) (lf 1130496974085505032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574823) (lf 6494019600652427411464) (lf 69826572574823) (lf 69826572574823)) (node (lf 3449251) (lf 8781397866791225835556) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 10470088732) (lf 90166933372964) (lf 1204359)) (node (lf 11208507526) (lf 136351522422836) (lf 11208507526) (lf 11208507526)) (node (lf 119310502109321) (lf 1103472078054785036) (lf 119310502109321) (lf 119310502109321)) (node (lf 1144046262788374758) (lf 855758702970912776) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 253963) (lf 1035940073810214988) (lf 7969876246530466807864) (lf 253963)) (node (lf 6936768500368374268044) (lf 116560715481146) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 1130494776672829472) (lf 5839151123) (lf 5839151123)) (node (lf 1126034063100707004) (lf 7453205258689818394636) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 30238247673875) (lf 4295409688) (lf 30238247673875) (lf 30238247673875)) (node (lf 93696104730989123407855638) (lf 1117019159478976576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1558295504352788506) (lf 1130511271360757822) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 7010591491709087449108) (lf 3260711) (lf 3260711))) (node (node (lf 121506572181645) (lf 8486403079600620503068) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356162593) (lf 15704342618) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274597) (lf 675614716265152520) (lf 7047274597) (lf 7047274597)) (node (lf 3490135) (lf 7231844337501482516506) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 1080962875944468532) (lf 828753595599355942) (lf 4630618117)) (node (lf 3825508361) (lf 6040322102) (lf 3825508361) (lf 3825508361)) (node (lf 129206375243971) (lf 134699570495500) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507124990128) (lf 972852292208951304) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3288473613) (lf 1144031961552699403) (lf 111056043720774) (lf 3288473613)) (node (lf 1450033) (lf 8634112156672061128762) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 1103486373316771876) (lf 119311307530437) (lf 119311307530437)) (node (lf 925761) (lf 765688907164893196) (lf 925761) (lf 925761))) (node (node (lf 31337759301641) (lf 131948912050200) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639449) (lf 1080973869248626760) (lf 3825639449) (lf 3825639449)) (node (lf 139652943757518) (lf 16845176902) (lf 139652943757518) (lf 139652943757518)) (node (lf 3424565) (lf 6125012669280108625942) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 9372026939125384740892) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021443) (lf 128658296356966) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630363545429098570) (lf 7231844327605877866504) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457381) (lf 8191210137324945391642) (lf 3457381) (lf 3457381)))) (node (node (node (lf 109960827576454) (lf 12483387450) (lf 91266445082662) (lf 109960827576454)) (node (lf 90068884478223274941366282) (lf 14362001462) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1130534358286712852) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 666609715362562060) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 16644137080) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 1144024264971190336) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 1130500274633703462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 7969903243938975268876) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 15704342552) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 128656551526476) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731139018789) (lf 5682227753418909384712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440961) (lf 7010510428015306260502) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 112161729380396) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 9150666050922397696102) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726093) (lf 6272640657369000624136) (lf 15906726093) (lf 15906726093)) (node (lf 3285391) (lf 882793492593016864) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42333143932933) (lf 524299) (lf 7969822198936891752496) (lf 42333143932933)) (node (lf 26941055082509) (lf 963872580610555962) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 1130491477735243802) (lf 6375989319) (lf 6375989319)) (node (lf 13872496543862660726840) (lf 6051225687487578062860) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 46731190542357) (lf 85766202163224) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 1144031961552699456) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526426865689) (lf 138000118644778) (lf 66526426865689) (lf 66526426865689)) (node (lf 3408153) (lf 6051252713483388846100) (lf 3408153) (lf 3408153))) (node (node (lf 15944730714125) (lf 8412526031313100505116) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 9150666041026793046100) (lf 12684992669) (lf 12684992669)) (node (lf 61029942616103) (lf 6493920521460625080328) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457357) (lf 8191210135125922136086) (lf 3457357) (lf 3457357))) (node (node (lf 99517413499043) (lf 102266661453876) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259987013) (lf 1130507969201946632) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826438291535) (lf 7453250292487068925960) (lf 69826438291535) (lf 69826438291535)) (node (lf 3219847) (lf 765702103586127908) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 102263909990424) (lf 7010591500505180471332) (lf 90117)) (node (lf 125355869642914) (lf 109963242962996) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745223) (lf 1130514566271811592) (lf 57730333745223) (lf 57730333745223)) (node (lf 110621361578709332299202606) (lf 7231916385199915925512) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 81000834017453136398098442) (lf 131948912050187) (lf 882802290967740464) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 1080966172667019322) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 1130500273828397082) (lf 16040845519) (lf 16040845519)) (node (lf 2056427) (lf 693631313126834188) (lf 2056427) (lf 2056427))) (node (node (lf 83418980840616371656237074) (lf 1035913683047514136) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9002857885867424759972) (lf 15301640256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 1130514568956166192) (lf 136903762043081) (lf 136903762043081)) (node (lf 3244315) (lf 7231844334202947633172) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397517) (lf 7527109337371195686940) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216705591) (lf 125358687682646) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798918) (lf 666607517010395144) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260753) (lf 8781532967083465801750) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597579) (lf 11543085067) (lf 7010528451209908797478) (lf 1597579)) (node (lf 3825524773) (lf 918836583665713206) (lf 3825524773) (lf 3825524773)) (node (lf 118760746287240) (lf 1130500272888872972) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974385) (lf 8191237149027105013768) (lf 1974385) (lf 1974385))) (node (node (lf 647215) (lf 14228217940) (lf 972878681561825336) (lf 647215)) (node (lf 8707709976289488437388) (lf 1026922976333479994) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1103489671583268896) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 738667309400621068) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517438318590189256710) (lf 102260621656088) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 1117024657037197376) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 138001460822078) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 7231979442191768993812) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 10469720092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11806208975238511067168) (lf 1053968763756265562) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 62129454227529) (lf 6125012661583527231496) (lf 62129454227529) (lf 62129454227529)) (node (lf 3490139) (lf 6272640667264605274138) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 442379) (lf 828753597881057318) (lf 319495)) (node (lf 7046832137) (lf 131948912050230) (lf 7046832137) (lf 7046832137)) (node (lf 1053954476615417994) (lf 1130494775867523092) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 811091) (lf 999873891047030792) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 139647037456474) (lf 6979977286) (lf 3288604689)) (node (lf 7583834161) (lf 9372026955618059157562) (lf 7583834161) (lf 7583834161)) (node (lf 121510330671253) (lf 1103492970386636836) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 7010555458514021908492) (lf 3318163) (lf 3318163))) (node (node (lf 48929945329673) (lf 1117004865827602456) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515700) (lf 136352864600136) (lf 1515700) (lf 1515700)) (node (lf 15504023779) (lf 1130534361910591562) (lf 15504023779) (lf 15504023779)) (node (lf 3408183) (lf 6789122477532624715798) (lf 3408183) (lf 3408183))) (node (node (lf 10625473221738958618640) (lf 1144008871808253996) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 55531042086981) (lf 136355146301546) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411962059) (lf 6125057697579801018376) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424615) (lf 6493992592248802672672) (lf 3424615) (lf 3424615)))) (node (node (node (lf 106507) (lf 1080966174479351866) (lf 792726999885283370) (lf 106507)) (node (lf 129205167038635) (lf 15435874358) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062970472097464460) (lf 1130500273559961622) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007221) (lf 666609717644263436) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 1080989264223535204) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1035940071326974016) (lf 12550824099) (lf 12550824099)) (node (lf 122060287959190) (lf 1130514568285077542) (lf 122060287959190) (lf 122060287959190)) (node (lf 3244303) (lf 6124994653782087483412) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 1117018059967332376) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816351084699) (lf 9150666036628746534988) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603338648727093284) (lf 6493884492663606050824) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227973) (lf 6494019608349008805910) (lf 3227973) (lf 3227973))) (node (node (lf 15235080355) (lf 11543461932) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839618) (lf 1130480481410842632) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676941) (lf 747672309632122888) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 999887085186564128) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 196619) (lf 855774093852000292) (lf 286731)) (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 134699302060040) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192090831) (lf 828737102924939272) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112711552966797) (lf 13422878792) (lf 96764003221552) (lf 112711552966797)) (node (lf 130303739125901) (lf 9371846811632964010042) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901283135817486237712) (lf 137999044624410) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056381) (lf 8781343810401557757964) (lf 2056381) (lf 2056381))) (node (node (lf 117110136348821) (lf 98959670804504) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930791) (lf 16643981376) (lf 34638441930791) (lf 34638441930791)) (node (lf 136354006221012) (lf 1130507972423172152) (lf 136354006221012) (lf 136354006221012)) (node (lf 3490077) (lf 7010501419716539875348) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230805) (lf 1035913683047809052) (lf 121506572230805) (lf 121506572230805)) (node (lf 96114251527134608856825886) (lf 136353804124246) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 130857387704486) (lf 6124994647185017716744) (lf 130857387704486) (lf 130857387704486)) (node (lf 3424597) (lf 82470352060438) (lf 3424597) (lf 3424597)))) (node (node (node (lf 873787397950750854) (lf 1053936877918584843) (lf 6789194543922755797030) (lf 873787397950750854)) (node (lf 3288653833) (lf 1035930175722176566) (lf 3288653833) (lf 3288653833)) (node (lf 58829979639883) (lf 137998105100300) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210993) (lf 972852292208869384) (lf 7584210993) (lf 7584210993))) (node (node (lf 1695889) (lf 14362001419) (lf 104460584615998) (lf 1695889)) (node (lf 7449485359) (lf 1144016568389943354) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 1130525562998865952) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204511576254) (lf 6272640659568023879692) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 14362534022) (lf 1144016568389681176) (lf 14362534022) (lf 14362534022)) (node (lf 35737953558553) (lf 8855355999663247949896) (lf 35737953558553) (lf 35737953558553)) (node (lf 12913288357382309134366) (lf 134703328591940) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3440941) (lf 882786896194338836) (lf 3440941) (lf 3440941))) (node (node (lf 4228128799) (lf 131951865233436) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 1144042956669141082) (lf 5033746499) (lf 5033746499)) (node (lf 7047258185) (lf 7453178234893030866952) (lf 7047258185) (lf 7047258185)) (node (lf 3277151) (lf 7453232287984164061210) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 131950724382774) (lf 8191210143922015158310) (lf 1368199)) (node (lf 10920940896786848202760) (lf 1144024264971190326) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 44535388921869) (lf 1130507970007253012) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 5903624713299868942348) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 15435874315) (lf 1071978764487606342) (lf 10805715085)) (node (lf 16107577516) (lf 109957203165248) (lf 16107577516) (lf 16107577516)) (node (lf 9003002018649834291348) (lf 1103500666968145956) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 7969822179145682452492) (lf 3547567) (lf 3547567))) (node (node (lf 48932092911641) (lf 1026938369496236056) (lf 48932092911641) (lf 48932092911641)) (node (lf 16644513972) (lf 9150666034429723279432) (lf 16644513972) (lf 16644513972)) (node (lf 15772475619) (lf 138004682096720) (lf 15772475619) (lf 15772475619)) (node (lf 3473723) (lf 6493992586751244533782) (lf 3473723) (lf 3473723))) (node (node (lf 1319068) (lf 918828887084367916) (lf 1319068) (lf 1319068)) (node (lf 117111478853827) (lf 139654620758136) (lf 117111478853827) (lf 117111478853827)) (node (lf 9224444023324234498250) (lf 7231862342004387381256) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3359083) (lf 8191102054232423186464) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1155211) (lf 112155286831115) (lf 855777392386883626) (lf 1155211)) (node (lf 1053944578930204810) (lf 17046683702) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 5436465227) (lf 1130511268676403222) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 6051207673089068548108) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013723795) (lf 1117019160754192486) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 14227767360) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 66526426882133) (lf 1130534359494672422) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 6051225691885624573972) (lf 3195157) (lf 3195157))) (node (node (lf 85772310036618) (lf 6641602571436743295004) (lf 85772310036618) (lf 85772310036618)) (node (lf 9224218816401005428890) (lf 14227816532) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1099008066820260036) (lf 630578719991365640) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227975) (lf 792716004769005590) (lf 3227975) (lf 3227975))) (node (node (lf 6778298403) (lf 136350985551916) (lf 6778298403) (lf 6778298403)) (node (lf 98530627489893313900199942) (lf 1130491476527284232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 8191102041038283653128) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 7453232293481722200100) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548899) (lf 85771235541020) (lf 7453367401470543560740) (lf 548899)) (node (lf 6912598055) (lf 126455917625396) (lf 6912598055) (lf 6912598055)) (node (lf 48933703852041) (lf 1130484879725854732) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773485287) (lf 855758700689211400) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7527046286980976582794) (lf 1080973871060746312) (lf 7969849224932702535736) (lf 7527046286980976582794)) (node (lf 130304007577741) (lf 8633995063081749282874) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 137999044902938) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 7010483400919983849484) (lf 1941725) (lf 1941725))) (node (node (lf 954862087519248530) (lf 1053941275965161496) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638307581975) (lf 1080989262411497536) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1103500668310323256) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 747678908983590932) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682645) (lf 900805693421453340) (lf 121506840682645) (lf 121506840682645)) (node (lf 17047216314) (lf 9150666042126304673878) (lf 17047216314) (lf 17047216314)) (node (lf 62129454243941) (lf 7231799291609604079624) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359063) (lf 6125039693076896153626) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 12080021515) (lf 792724800862027814) (lf 4630585349)) (node (lf 7046750217) (lf 112155286831158) (lf 7046750217) (lf 7046750217)) (node (lf 99740291233317385855918090) (lf 137998105182220) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192107185) (lf 909801896888844296) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1187857) (lf 1035945568885194763) (lf 107759119417412) (lf 1187857)) (node (lf 4228243495) (lf 131953878499386) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 1103475378200330276) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040449) (lf 747674510937079820) (lf 1040449) (lf 1040449))) (node (node (lf 18143619768329) (lf 125351036977176) (lf 18143619768329) (lf 18143619768329)) (node (lf 66524279136281) (lf 9150539933640156676168) (lf 66524279136281) (lf 66524279136281)) (node (lf 17047478486) (lf 16844980294) (lf 17047478486) (lf 17047478486)) (node (lf 3309873) (lf 81370840432660) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 8855473069064303984668) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 131956697071716) (lf 14161633475) (lf 14161633475)) (node (lf 108807751488355205487820872) (lf 6125039683181291503624) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375461) (lf 7453250302382673575962) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4899151881) (lf 963872580610506763) (lf 91264834388006) (lf 4899151881)) (node (lf 58827831894059) (lf 14227767350) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920104460) (lf 134700107169812) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056371) (lf 6493920523659648335884) (lf 2056371) (lf 2056371))) (node (node (lf 11879587985) (lf 16107044875) (lf 999917871512141912) (lf 11879587985)) (node (lf 3691421747) (lf 1053952271081603136) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1103512761596231716) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260681) (lf 855760901994168332) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 136347495645208) (lf 1269787) (lf 1269787)) (node (lf 1414164371814629418) (lf 13690945612) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772442787) (lf 138004682096744) (lf 15772442787) (lf 15772442787)) (node (lf 3309887) (lf 6272640665065582018582) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 1026915279751872556) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 9150639028225121796196) (lf 125908377182403) (lf 125908377182403)) (node (lf 9224444022773874507946) (lf 8191093033839028895752) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3506539) (lf 828750299346173984) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1155085) (lf 9328869440) (lf 7969903260431649685546) (lf 1155085)) (node (lf 26941055131685) (lf 1117024657037197366) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1130525562327777302) (lf 5302214727) (lf 5302214727)) (node (lf 2039929) (lf 7231799293808627335180) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 1117024658312331376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1387139475112755220) (lf 1026938369496236096) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 66526426882073) (lf 1130514568553513002) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227927) (lf 7231817312605183361044) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 131955623329876) (lf 12685107357) (lf 12685107357)) (node (lf 1099008066820014244) (lf 5903624711100845686792) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 8191183113528157863958) (lf 3195211) (lf 3195211))) (node (node (lf 6778429477) (lf 98960341909556) (lf 6778429477) (lf 6778429477)) (node (lf 1646665) (lf 1130500272620437512) (lf 1646665) (lf 1646665)) (node (lf 62129856897071) (lf 7010528434717234380808) (lf 62129856897071) (lf 62129856897071)) (node (lf 3473785) (lf 6494019616045590200356) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335431) (lf 10469212171) (lf 90166933454884) (lf 1335431)) (node (lf 126455045701766) (lf 139650057355316) (lf 126455045701766) (lf 126455045701766)) (node (lf 14497161412) (lf 1130493675819008012) (lf 14497161412) (lf 14497161412)) (node (lf 1080995317913796814) (lf 8781505937789120135176) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 385035) (lf 1053954470104891403) (lf 972878680487936056) (lf 385035)) (node (lf 8707709976289488486564) (lf 963872580879171642) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430150867) (lf 1130496975696117792) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 720652911562194956) (lf 2089087) (lf 2089087))) (node (node (lf 30238650343447) (lf 442392) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104703966975552176150) (lf 1144040757645852736) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832804045) (lf 138001460543550) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 828743699994705940) (lf 3309863) (lf 3309863))) (node (node (lf 6936696433977169445004) (lf 8633977032190565351452) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362592305) (lf 16107044954) (lf 4362592305) (lf 4362592305)) (node (lf 7584161895) (lf 8191029983444245594120) (lf 7584161895) (lf 7584161895)) (node (lf 3227993) (lf 720660607472500762) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 1116991672963498036) (lf 7453313359374526644262) (lf 4630683653)) (node (lf 7046897701) (lf 524342) (lf 7046897701) (lf 7046897701)) (node (lf 129206509461699) (lf 1103512759985618956) (lf 129206509461699) (lf 129206509461699)) (node (lf 16175186096) (lf 999873890375827464) (lf 16175186096) (lf 16175186096))) (node (node (lf 5435957261) (lf 1106010) (lf 999910174259494982) (lf 5435957261)) (node (lf 4362477615) (lf 8855473085556978401338) (lf 4362477615) (lf 4362477615)) (node (lf 119311307530389) (lf 1130507971080994852) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162371) (lf 7453250294686092181516) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846103) (lf 136347495432216) (lf 48932092846103) (lf 48932092846103)) (node (lf 8120639541) (lf 125357748158536) (lf 8120639541) (lf 8120639541)) (node (lf 1859683) (lf 138004682096710) (lf 1859683) (lf 1859683)) (node (lf 3473717) (lf 7010456384819777716246) (lf 3473717) (lf 3473717))) (node (node (lf 1318945) (lf 98967589650476) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 131956831289446) (lf 46734412161093) (lf 46734412161093)) (node (lf 1630363545429098538) (lf 720650711867850760) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506533) (lf 909811792090808346) (lf 3506533) (lf 3506533)))) (node (node (node (lf 109960827576454) (lf 1026922978950807610) (lf 972868785957175334) (lf 109960827576454)) (node (lf 90068884532267570048622602) (lf 1144031961552699446) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793800333) (lf 1130488178931875862) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126034062429536434) (lf 7453151215494289850380) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3422724115) (lf 17046757502) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 954875276826345536) (lf 3691405331) (lf 3691405331)) (node (lf 103367511405016791359471638) (lf 1103483074916057126) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244301) (lf 8191264172823892541452) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 16107044888) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559979) (lf 131955086458956) (lf 105016045559979) (lf 105016045559979)) (node (lf 1603338648727339076) (lf 5903588682303826657288) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3522881) (lf 7453232285785140805654) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 116559775957036) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 9372026979807314968678) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726061) (lf 6494001586253917896712) (lf 15906726061) (lf 15906726061)) (node (lf 3309935) (lf 87966299504672) (lf 3309935) (lf 3309935)))) (node (node (node (lf 42334217805837) (lf 1138752) (lf 828759095439196208) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 102260621705274) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731143) (lf 1103472078994309146) (lf 7449731143) (lf 7449731143)) (node (lf 16712106200) (lf 6125012663782550487052) (lf 16712106200) (lf 16712106200))) (node (node (lf 46732801155093) (lf 900805692213133336) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916265447589) (lf 737344) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426767385) (lf 1130534359763107882) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490073) (lf 6125039689778361270292) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 900805692213346332) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 14362034262) (lf 1564735) (lf 1564735)) (node (lf 57731273252903) (lf 6789068426640514777096) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 855766399552307222) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565667) (lf 12080119860) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 1103489669972656136) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291503) (lf 8191120055436793167880) (lf 69826438291503) (lf 69826438291503)) (node (lf 3416479) (lf 6789194542823244169252) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 112155286503435) (lf 7453313358275015016484) (lf 155653)) (node (lf 125356406513826) (lf 8412616116499787612212) (lf 125356406513826) (lf 125356406513826)) (node (lf 48933166964745) (lf 134699301863432) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361574202983892762670) (lf 792708305905909768) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 95118293082253) (lf 131950724382784) (lf 96764003139632) (lf 95118293082253)) (node (lf 97318390292621) (lf 1144016568389730362) (lf 97318390292621) (lf 97318390292621)) (node (lf 130856783569098) (lf 1130504671874973722) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056379) (lf 7453178237092054122508) (lf 2056379) (lf 2056379))) (node (node (lf 99516339626131) (lf 1053928081825431576) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 15435874368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 136903762026697) (lf 138000521101360) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277083) (lf 720657308937617428) (lf 3277083) (lf 3277083))) (node (node (lf 103914654638235) (lf 102265050841116) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823216705583) (lf 126458199326806) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 8191020976244990836744) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 999881586957139990) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 11543863340) (lf 7453250308979743342630) (lf 1335443)) (node (lf 2617548809) (lf 963872580610506806) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 1103483073171226636) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 882780300735184904) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81605370723245044590002182) (lf 1035944471588290644) (lf 882809987549134910) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 1035930175722438714) (lf 3288719403) (lf 3288719403)) (node (lf 963886882651390098) (lf 1130514567882424352) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140203773386943) (lf 7453223273088327909388) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517546408279781031942) (lf 12482723864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772813337) (lf 1144046255204073536) (lf 31339772813337) (lf 31339772813337)) (node (lf 69825364451415) (lf 1130534361105285182) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 8191210134026410508308) (lf 3195179) (lf 3195179))) (node (node (lf 8117414157133615890572) (lf 125354795368476) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1597507) (lf 1080990361923141722) (lf 1597507) (lf 1597507)) (node (lf 7584161893) (lf 6272586614173472079880) (lf 7584161893) (lf 7584161893)) (node (lf 3162463) (lf 6789149501329412243482) (lf 3162463) (lf 3162463)))) (node (node (node (lf 581639) (lf 125353654517814) (lf 8781478932684030279718) (lf 581639)) (node (lf 7046897673) (lf 136347495432246) (lf 7046897673) (lf 7046897673)) (node (lf 1053955576127045770) (lf 1130496974890811412) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 811059) (lf 1071931485487693832) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 15301927012) (lf 999917870841004102) (lf 5436088337)) (node (lf 91882494649641645491191824) (lf 918844280247222336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 1130514568150859812) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 7453277316283856453644) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846101) (lf 14227767320) (lf 48932092846101) (lf 48932092846101)) (node (lf 16644513972) (lf 139651399532616) (lf 16644513972) (lf 16644513972)) (node (lf 15772459235) (lf 138003608223824) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 720658410730946582) (lf 3522871) (lf 3522871))) (node (node (lf 10625612834976808763408) (lf 7896044227642150830124) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926090784102505085681668) (lf 139653681234026) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962027) (lf 6272631650169745866760) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457383) (lf 738678306798600224) (lf 3457383) (lf 3457383)))) (node (node (node (lf 221195) (lf 1116994971498381370) (lf 7453313361573549899818) (lf 221195)) (node (lf 129205167022243) (lf 15704342582) (lf 129205167022243) (lf 129205167022243)) (node (lf 8707854107422429315212) (lf 1103483073842315286) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 1117018061242564708) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 1117004865827602496) (lf 12550824083) (lf 12550824083)) (node (lf 122060220809366) (lf 137999850012710) (lf 122060220809366) (lf 122060220809366)) (node (lf 3260687) (lf 6493929535256949604372) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957988797898440714) (lf 1117019159478976536) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 9224227824150620029098) (lf 9372026965513663807564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 130307497681093) (lf 7010393326728413020168) (lf 130307497681093) (lf 130307497681093)) (node (lf 3342661) (lf 7453250300183650320406) (lf 3342661) (lf 3342661))) (node (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964864197) (lf 1130484879457419272) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15906676909) (lf 7453232278088559411208) (lf 15906676909) (lf 15906676909)) (node (lf 3424627) (lf 6494001601647080685604) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 126453166161944) (lf 855774094523088932) (lf 548875)) (node (lf 3691307043) (lf 117659824472116) (lf 3691307043) (lf 3691307043)) (node (lf 44535120437257) (lf 137997836943368) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203907735783) (lf 7969822176946659196936) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 774704907479523466) (lf 13422362635) (lf 7231979461982978293816) (lf 774704907479523466)) (node (lf 103915728511141) (lf 918836584605384762) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716465226540220432) (lf 1130514567479771162) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007277) (lf 6051252709085342334988) (lf 2007277) (lf 2007277))) (node (node (lf 98966516703378) (lf 98960341893144) (lf 98966516703378) (lf 98966516703378)) (node (lf 34638441930775) (lf 17046683712) (lf 34638441930775) (lf 34638441930775)) (node (lf 136354006204616) (lf 1103489673193881656) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178785) (lf 6494001592850987663380) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186381) (lf 1144000075715313692) (lf 103914386186381) (lf 103914386186381)) (node (lf 96114251522628260181950494) (lf 139652339056726) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15503999142) (lf 6272568599774962565128) (lf 15503999142) (lf 15503999142)) (node (lf 3473749) (lf 972859989864153110) (lf 3473749) (lf 3473749)))) (node (node (node (lf 872488965) (lf 1080958476085461003) (lf 7010555472807673069606) (lf 872488965)) (node (lf 7046832167) (lf 1053944574500094006) (lf 7046832167) (lf 7046832167)) (node (lf 58829979607107) (lf 1103492968776024076) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 999873890375745544) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695883) (lf 14362435670) (lf 972881980096708670) (lf 1695883)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (node (lf 1531272257522516036) (lf 1130534359092019232) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1148555359906676926) (lf 6494001588452941152268) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 117657878806662) (lf 109955995140120) (lf 117657878806662) (lf 117657878806662)) (node (lf 66524816023607) (lf 116561655005256) (lf 66524816023607) (lf 66524816023607)) (node (lf 105785658223678075989245982) (lf 1130534361507938372) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457325) (lf 81369229738004) (lf 3457325) (lf 3457325))) (node (node (lf 6375612447) (lf 136349911810076) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 1144046255204073562) (lf 13624713411) (lf 13624713411)) (node (lf 8121098345) (lf 693629114774667272) (lf 8121098345) (lf 8121098345)) (node (lf 3318163) (lf 8191102050933888303130) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 136348770959414) (lf 855775195645329446) (lf 1122313)) (node (lf 10920940896786848186376) (lf 13690830902) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 42336231399437) (lf 1103489670777962516) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 15704580202) (lf 999910174259544138) (lf 11879456909)) (node (lf 131953275011216) (lf 13422362688) (lf 131953275011216) (lf 131953275011216)) (node (lf 1761367) (lf 1103503965503078436) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 828739304229896204) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252200188107210772) (lf 1035945568885194776) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 116561923440716) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 1130525566756962392) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 7010501420816051503126) (lf 3506491) (lf 3506491))) (node (node (lf 1319056) (lf 954857684640202796) (lf 1319056) (lf 1319056)) (node (lf 125907571876035) (lf 8855473108646722584676) (lf 125907571876035) (lf 125907571876035)) (node (lf 9224444023324234498218) (lf 738665110377365512) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3391851) (lf 747685506053357600) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1269899) (lf 116553870213131) (lf 7453340383171314171946) (lf 1269899)) (node (lf 8633913990596238000266) (lf 1144040757645852726) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5436465223) (lf 137998776188950) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 6124994649384040972300) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1144040757645852683) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 1053958868151468096) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 48934106603545) (lf 1130500274902138922) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227925) (lf 6125012668180596998164) (lf 3227925) (lf 3227925))) (node (node (lf 102265051635850) (lf 7527046286976412385308) (lf 102265051635850) (lf 102265051635850)) (node (lf 9224227823600260169882) (lf 125358553464916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008066820260004) (lf 8190984947447971807240) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3260743) (lf 7010591492808599076886) (lf 3260743) (lf 3260743))) (node (node (lf 55528894275619) (lf 139649520484396) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1130493675550572552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929895) (lf 747672311913824264) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 747687703466000420) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755301926486044) (lf 882795693897973796) (lf 77978150488493595035746308)) (node (lf 6912663591) (lf 128654940913716) (lf 6912663591) (lf 6912663591)) (node (lf 57729796874249) (lf 1130488178260787212) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773485263) (lf 7453340364479616499720) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 918828892453707914) (lf 112159514902604) (lf 8191210153817619808312) (lf 918828892453707914)) (node (lf 103915460010125) (lf 8855355991966666555450) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107603027) (lf 1130534358689366042) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 7231844329804901122060) (lf 1941693) (lf 1941693))) (node (node (lf 116560313417877) (lf 1116991671687872536) (lf 116560313417877) (lf 116560313417877)) (node (lf 93694038668630720082395158) (lf 1053968763756265536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1558297154224275482) (lf 1103503966845255736) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326241) (lf 7453250299084138692628) (lf 3326241) (lf 3326241))) (node (node (lf 103914654638221) (lf 109961632350236) (lf 103914654638221) (lf 103914654638221)) (node (lf 2080959) (lf 15301640282) (lf 2080959) (lf 2080959)) (node (lf 66527500755045) (lf 675614715594063880) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408215) (lf 6272613645666841002010) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 12080734260) (lf 7010591501604692099110) (lf 1409392645)) (node (lf 3288637449) (lf 116553870213174) (lf 3288637449) (lf 3288637449)) (node (lf 99740291233317385788735498) (lf 1103503963892465676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175186156) (lf 8191264170624869285896) (lf 16175186156) (lf 16175186156))) (node (node (lf 1140957193) (lf 1035945571368353878) (lf 107759119499332) (lf 1140957193)) (node (lf 7449468967) (lf 136351925076026) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 1130500274499485732) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 991345) (lf 6789167508031340363788) (lf 991345) (lf 991345))) (node (node (lf 31338296188951) (lf 126450682822680) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362543157) (lf 117661166649416) (lf 4362543157) (lf 4362543157)) (node (lf 17047478478) (lf 138003608223814) (lf 17047478478) (lf 17047478478)) (node (lf 3375413) (lf 999880488116797460) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 9371981903129110954012) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 136354743648356) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 6493974564656153624584) (lf 1925227) (lf 1925227)) (node (lf 3391845) (lf 7453277323980437848090) (lf 3391845) (lf 3391845)))) (node (node (node (lf 79791760533807327459983364) (lf 102263910252602) (lf 91266445000742) (lf 79791760533807327459983364)) (node (lf 58827831861283) (lf 1117009263874179126) (lf 58827831861283) (lf 58827831861283)) (node (lf 1495237412451287052) (lf 137998642053140) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859795) (lf 7010429357724455305228) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 16644104312) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 1080973869248479296) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470535) (lf 1130534359360454692) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326217) (lf 8781532961585907662860) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 15301640216) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629402) (lf 125358016593996) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8634112179769926238370) (lf 5460866824533992112136) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3350935) (lf 6494001593950499291158) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 1035922479140831276) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 9150666049822886068324) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175177963) (lf 738665112659066888) (lf 16175177963) (lf 16175177963)) (node (lf 3539307) (lf 8191210140623480274976) (lf 3539307) (lf 3539307)))) (node (node (node (lf 42333143965709) (lf 524295) (lf 909820590197129258) (lf 42333143965709)) (node (lf 26941055131661) (lf 900822184887844922) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 137998776467478) (lf 6375989323) (lf 6375989323)) (node (lf 8121032793) (lf 7453160222693544607756) (lf 8121032793) (lf 8121032793))) (node (node (lf 1220629) (lf 1144046255204073483) (lf 1220629) (lf 1220629)) (node (lf 103916265447603) (lf 1035945568885194816) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426865737) (lf 138000118448170) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277079) (lf 693635711173345300) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 9371720694350722990108) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 136353669906516) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 6051198663690790535176) (lf 1892455) (lf 1892455)) (node (lf 3244363) (lf 828744801788035094) (lf 3244363) (lf 3244363))) (node (node (lf 6778298373) (lf 900818886352879668) (lf 6778298373) (lf 6778298373)) (node (lf 44535120453701) (lf 1103483072902791176) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826438324327) (lf 7231889363602151653384) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 7010528450110397169700) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597575) (lf 94562295316491) (lf 972867686445547556) (lf 1597575)) (node (lf 15436406918) (lf 9150611980239078457396) (lf 15436406918) (lf 15436406918)) (node (lf 118760746287240) (lf 1103473177566429196) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144046262788374734) (lf 882780298453483528) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 385031) (lf 1080976068271767563) (lf 1071957873766481976) (lf 385031)) (node (lf 8707655931444491223180) (lf 117660227125306) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 1130500274231050272) (lf 14295916739) (lf 14295916739)) (node (lf 8523735135) (lf 6125057699778824273932) (lf 8523735135) (lf 8523735135))) (node (node (lf 47830836387863) (lf 136347495350296) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104730989123407757334) (lf 1080992560946430016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832803997) (lf 1130514569895690302) (lf 14832803997) (lf 14832803997)) (node (lf 3408169) (lf 828743700665794580) (lf 3408169) (lf 3408169))) (node (node (lf 8117288054694580748428) (lf 9150485866255372320796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 4362592289) (lf 16643981402) (lf 4362592289) (lf 4362592289)) (node (lf 66527500755017) (lf 675614717875765256) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359067) (lf 7453205266386399789082) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 102263909990454) (lf 828753596270444582) (lf 4630814725)) (node (lf 7046733833) (lf 125351036977206) (lf 7046733833) (lf 7046733833)) (node (lf 927853687049044106) (lf 1130534357749841932) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175169712) (lf 74773770665992) (lf 16175169712) (lf 16175169712))) (node (node (lf 2214731785) (lf 737291) (lf 1071967769371164742) (lf 2214731785)) (node (lf 7583703087) (lf 9371981919621785370682) (lf 7583703087) (lf 7583703087)) (node (lf 121510599237829) (lf 1103489671851704356) (lf 121510599237829) (lf 121510599237829)) (node (lf 3187075) (lf 8191120057635816423436) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 139646432968728) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279119897) (lf 126457259802696) (lf 66524279119897) (lf 66524279119897)) (node (lf 6913040483) (lf 138002265931850) (lf 6913040483) (lf 6913040483)) (node (lf 3506485) (lf 8191048005539336503318) (lf 3506485) (lf 3506485))) (node (node (lf 35736342749213) (lf 9150395803058917769260) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530505183301) (lf 136354877866086) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545428901930) (lf 720650712538939400) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539301) (lf 909811794104107034) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13422895238) (lf 1035930177937129530) (lf 1071947978162110502) (lf 13422895238)) (node (lf 90068884532267569981440010) (lf 737334) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1062970472097464516) (lf 1130493676490096662) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2040053) (lf 666609716033650700) (lf 2040053) (lf 2040053))) (node (node (lf 5570207763) (lf 17046683659) (lf 5570207763) (lf 5570207763)) (node (lf 12550840499) (lf 963882476215304256) (lf 12550840499) (lf 12550840499)) (node (lf 122610110881943) (lf 1130504672680280102) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326221) (lf 909804097522712588) (lf 3326221) (lf 3326221))) (node (node (lf 50031738707987) (lf 16643981336) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276715) (lf 136353133035596) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603338648727339044) (lf 6051162634893771505672) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3547567) (lf 747680006884605974) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 117659287601196) (lf 15235063971) (lf 15235063971)) (node (lf 954875284611965122) (lf 9372026982006338224234) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16175177957) (lf 6789149491433807593480) (lf 16175177957) (lf 16175177957)) (node (lf 3342703) (lf 87967910117408) (lf 3342703) (lf 3342703)))) (node (node (node (lf 80999653353768227677749252) (lf 125353654517824) (lf 7231979457584931782704) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 12482773050) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 1130493676758532122) (lf 7449862223) (lf 7449862223)) (node (lf 16712106168) (lf 6272586616372495335436) (lf 16712106168) (lf 16712106168))) (node (node (lf 46732801187861) (lf 963856087935844376) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447573) (lf 126450683035712) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691900403601495359512) (lf 1103483075587145776) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3522841) (lf 6272613642368306118676) (lf 3522841) (lf 3522841))) (node (node (lf 1279039888305635348) (lf 10469425180) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356244535) (lf 1035945568885227606) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029808365639) (lf 7231790284410349322248) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178833) (lf 882787995034877974) (lf 3178833) (lf 3178833))) (node (node (lf 125906229436579) (lf 1053941275965259828) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 1130511267736879112) (lf 48933703852103) (lf 48933703852103)) (node (lf 110621361578709332567834702) (lf 765686710423339016) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3383707) (lf 7010555471708161441828) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 6039994379) (lf 828752498369429540) (lf 548869)) (node (lf 1026919682631049378) (lf 9150485879449511854132) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 137997836746760) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507192090855) (lf 7453277314084833198088) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112710479126669) (lf 136348770959424) (lf 909823888732012592) (lf 112710479126669)) (node (lf 95119232770189) (lf 900822186095870010) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843418185) (lf 1130507970409906202) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056429) (lf 693631313797922828) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670547) (lf 1144000075715018776) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857884217955877012) (lf 15704342592) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117012018962530504) (lf 1130525564072607792) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326235) (lf 720657309608706068) (lf 3326235) (lf 3326235))) (node (node (lf 121506840682651) (lf 900805692213428252) (lf 121506840682651) (lf 121506840682651)) (node (lf 69823216705567) (lf 128657222615126) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407143526567) (lf 666607518621007880) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 82470351978518) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597587) (lf 1026915279751708683) (lf 8191120071929467584550) (lf 1597587)) (node (lf 7046750245) (lf 102260621656118) (lf 7046750245) (lf 7046750245)) (node (lf 50032947060803) (lf 1130507969470382092) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 8781532959386884407304) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1187979) (lf 117657073041494) (lf 104460584534078) (lf 1187979)) (node (lf 3288719399) (lf 1053944574500356154) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 134700912476192) (lf 1744981) (lf 1744981)) (node (lf 140204511707358) (lf 738667311682322444) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10134634630) (lf 1053944574500093976) (lf 10134634630) (lf 10134634630)) (node (lf 66524279136309) (lf 1144050653250650176) (lf 66524279136309) (lf 66524279136309)) (node (lf 12913148743045081579550) (lf 134703328395332) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 855765300040679444) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 126454307012636) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1144040757645852762) (lf 4765294659) (lf 4765294659)) (node (lf 66527500738633) (lf 7010456377123196321800) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211615) (lf 7010510430214329516058) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122439) (lf 126452897726518) (lf 855775193363628070) (lf 1122439)) (node (lf 10920940896786848202788) (lf 139646432968758) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 1679437) (lf 1130500273425743892) (lf 1679437) (lf 1679437)) (node (lf 1666396739890462770) (lf 5534689831825006821388) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5436219409) (lf 15301640203) (lf 118754235842630) (lf 5436219409)) (node (lf 132503030833297) (lf 954873077803057216) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406036) (lf 134701180911652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3449251) (lf 792710507210866700) (lf 3449251) (lf 3449251))) (node (node (lf 31338296188937) (lf 1117009263874179096) (lf 31338296188937) (lf 31338296188937)) (node (lf 16644513972) (lf 8855464086054305038408) (lf 16644513972) (lf 16644513972)) (node (lf 15369789635) (lf 16442523728) (lf 15369789635) (lf 15369789635)) (node (lf 3359035) (lf 6125057705276382412822) (lf 3359035) (lf 3359035))) (node (node (lf 10805805200) (lf 837764094731173932) (lf 10805805200) (lf 10805805200)) (node (lf 97926681079912863791333380) (lf 136355548954736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407411765419) (lf 6493992579054663139336) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539303) (lf 6494001599448057430048) (lf 3539303) (lf 3539303)))) (node (node (node (lf 352267) (lf 1144016568994218042) (lf 828755796904312874) (lf 352267)) (node (lf 837764100167843978) (lf 16107044918) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062970472097415308) (lf 1130504671606538262) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523800679) (lf 5682272791614206427148) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161191059) (lf 1053968765970890854) (lf 14161191059) (lf 14161191059)) (node (lf 837768498751226002) (lf 963886874261880896) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1777753) (lf 1130525563401519142) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 675621313334919188) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 1117021358502264856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9224227824150620029082) (lf 117661971955796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 125909316706469) (lf 7231754255613330292744) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 765694407004733462) (lf 3162439) (lf 3162439))) (node (node (lf 15235113123) (lf 128654404042796) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 1130485978969063432) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906480301) (lf 747672310303211528) (lf 15906480301) (lf 15906480301)) (node (lf 3473779) (lf 6789149506826970382372) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 286739) (lf 128649974185995) (lf 855774096133701668) (lf 286739)) (node (lf 6912532515) (lf 12080332852) (lf 6912532515) (lf 6912532515)) (node (lf 57729259970569) (lf 1130534357481406472) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192058063) (lf 828737105206640648) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918820095555379338) (lf 13422911560) (lf 855785088968278072) (lf 918820095555379338)) (node (lf 97318390243469) (lf 112162668904506) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540187664) (lf 137999044706330) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2007261) (lf 6125039685380314759180) (lf 2007261) (lf 2007261))) (node (node (lf 116558702747794) (lf 900818886352863256) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339772698647) (lf 1035953265466703936) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232909905947) (lf 1130514569493037112) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211553) (lf 6789149498030877360148) (lf 3211553) (lf 3211553))) (node (node (lf 121506572230797) (lf 7527172387765978988572) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564858) (lf 9371981935014948159574) (lf 1564858) (lf 1564858)) (node (lf 15973802150) (lf 6493929528659879837704) (lf 15973802150) (lf 15973802150)) (node (lf 3490133) (lf 999881587628425238) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 1116987274916986924) (lf 792724798580326438) (lf 1409359877)) (node (lf 3825524745) (lf 1116994970222805046) (lf 3825524745) (lf 3825524745)) (node (lf 99739700883462732043010058) (lf 1130514566540247052) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 74773770584072) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1695879) (lf 1026938372113596502) (lf 107757508804676) (lf 1695879)) (node (lf 4228243499) (lf 126456320278586) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522515988) (lf 1103473179177041956) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1040505) (lf 6789149493632830849036) (lf 1040505) (lf 1040505))) (node (node (lf 18143619768341) (lf 116553870213144) (lf 18143619768341) (lf 18143619768341)) (node (lf 3825655833) (lf 8412670170690432434248) (lf 3825655833) (lf 3825655833)) (node (lf 140202699579599) (lf 138002265882694) (lf 140202699579599) (lf 140202699579599)) (node (lf 3506477) (lf 81370840350740) (lf 3506477) (lf 3506477))) (node (node (lf 2080595991) (lf 139648446742556) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 126459138850916) (lf 14161584323) (lf 14161584323)) (node (lf 7584161865) (lf 8191047997842755108872) (lf 7584161865) (lf 7584161865)) (node (lf 3342687) (lf 6494019610548032061466) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1677795333) (lf 102263910039610) (lf 882796791127900198) (lf 1677795333)) (node (lf 1400875) (lf 1117004865827602486) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 137998641971220) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 6124985642184786214924) (lf 2056419) (lf 2056419))) (node (node (lf 10805715081) (lf 15704342539) (lf 118754235842640) (lf 10805715081)) (node (lf 16107577488) (lf 1026930672914726976) (lf 16107577488) (lf 16107577488)) (node (lf 52232775721031) (lf 1130525563267301412) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211529) (lf 7231979437793722482700) (lf 3211529) (lf 3211529))) (node (node (lf 84628054252196339615170568) (lf 1117010363385823256) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638576115739) (lf 117661435084876) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007331) (lf 138003608305758) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 7453223278585886048278) (lf 3522875) (lf 3522875))) (node (node (lf 1335331) (lf 94564040310828) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 9150621013826612281444) (lf 117111747289283) (lf 117111747289283)) (node (lf 9224444023324234301610) (lf 7453223270889304653832) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3441003) (lf 7453250305681208459296) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1400971) (lf 117653516058635) (lf 855777393057972266) (lf 1400971)) (node (lf 1053944578863022218) (lf 1117021358502264886) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6376005711) (lf 1130514567211335702) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 1144040758518464614) (lf 12013756563) (lf 12013756563)) (node (lf 11363446580124630417428) (lf 1144030862041055296) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 66526426882121) (lf 1130507971483648042) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162391) (lf 6272586620770541846548) (lf 3162391) (lf 3162391))) (node (node (lf 837755303000948874) (lf 7822194192156302082076) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12685107381) (lf 126458065109076) (lf 12685107381) (lf 12685107381)) (node (lf 1099004218327990436) (lf 630578721601978376) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293511) (lf 7453313350578433622038) (lf 3293511) (lf 3293511))) (node (node (lf 3557138469) (lf 8855464070661142249516) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821735768226848774) (lf 1130494775062216712) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574827) (lf 8781397851398063046664) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408249) (lf 747687705076613156) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138823) (lf 85771235622940) (lf 8781532974780047196196) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 131953475846196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 1103469879031496716) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203773452495) (lf 8191210127429340741640) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 139275) (lf 13691314252) (lf 855785091249979448) (lf 139275)) (node (lf 130303739076749) (lf 9371864826031473524794) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107619411) (lf 1103472079396962336) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 720652910891106316) (lf 1810621) (lf 1810621))) (node (node (lf 1237015) (lf 102258474139672) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 1080990361923141696) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1558297154224209946) (lf 134702523285560) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 792714905257377812) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682637) (lf 8412616103305648078876) (lf 121506840682637) (lf 121506840682637)) (node (lf 17047216314) (lf 15435874394) (lf 17047216314) (lf 17047216314)) (node (lf 57731273498697) (lf 7453160220494521352200) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424599) (lf 7010483408616565243930) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 1026919680415924276) (lf 7231952430489609371686) (lf 2483134469)) (node (lf 7046832165) (lf 117653516058678) (lf 7046832165) (lf 7046832165)) (node (lf 129206509478091) (lf 1130525561656688652) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507124990128) (lf 909801898499457032) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 2214731789) (lf 1080981567642140758) (lf 972885278631592004) (lf 2214731789)) (node (lf 7449600047) (lf 139650460008506) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237843) (lf 1103483074781839396) (lf 121510599237843) (lf 121510599237843)) (node (lf 991297) (lf 7010528436916257636364) (lf 991297) (lf 991297))) (node (node (lf 48930482233367) (lf 128649974513688) (lf 48930482233367) (lf 48930482233367)) (node (lf 35737953542169) (lf 13422510152) (lf 35737953542169) (lf 35737953542169)) (node (lf 139652943757518) (lf 16442523718) (lf 139652943757518) (lf 139652943757518)) (node (lf 3391797) (lf 5903651740395191353366) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 9371999917527620468764) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 139653278580836) (lf 1613893) (lf 1613893)) (node (lf 61030076604459) (lf 7010483398720960593928) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 792718203792261146) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9664798854) (lf 12482723847) (lf 909818391173873702) (lf 9664798854)) (node (lf 90067113590792198824411146) (lf 117653784674358) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 1130525562193559572) (lf 121509793849541) (lf 121509793849541)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 16643981323) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 1117002666804314176) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 1130496976098770982) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 909804095509413900) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 15435874328) (lf 50029725442067) (lf 50029725442067)) (node (lf 1414164371814563866) (lf 126457528238156) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1876069) (lf 5534653800828964536328) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 6789149499130388987926) (lf 3375425) (lf 3375425))) (node (node (lf 11208532131) (lf 109962706092076) (lf 11208532131) (lf 11208532131)) (node (lf 125907840344261) (lf 8855491124144743727206) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726117) (lf 8781388844198808289288) (lf 15906726117) (lf 15906726117)) (node (lf 3244399) (lf 855771897110446112) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42334217707533) (lf 1105984) (lf 7010591507102250238000) (lf 42334217707533)) (node (lf 24741897609229) (lf 954865381221597242) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731147) (lf 1130534358420930582) (lf 7449731147) (lf 7449731147)) (node (lf 8120901689) (lf 675616915288408076) (lf 8120901689) (lf 8120901689))) (node (node (lf 29139004497941) (lf 85765531074584) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 1117010363385823296) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972287513) (lf 1130525563669954602) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326231) (lf 693635711844433940) (lf 3326231) (lf 3326231))) (node (node (lf 18143888236557) (lf 98966515908636) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 139652204838996) (lf 12685058205) (lf 12685058205)) (node (lf 61029942616135) (lf 6124985639985762959368) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 7231979443291280621590) (lf 3342667) (lf 3342667))) (node (node (lf 55528894341157) (lf 837768491032854580) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 1130504670667014152) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833839) (lf 765686708141637640) (lf 61030076833839) (lf 61030076833839)) (node (lf 3187075) (lf 7453250307880231714852) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 918828887084204043) (lf 1071946878650482724) (lf 1204363)) (node (lf 126455045701766) (lf 9372062981116543303732) (lf 126455045701766) (lf 126455045701766)) (node (lf 13490487432) (lf 1130494775330652172) (lf 13490487432) (lf 13490487432)) (node (lf 1144046262788341966) (lf 7453367386077380771848) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 385055) (lf 14228185172) (lf 7969903268128231079992) (lf 385055)) (node (lf 8707709976289488486540) (lf 9371909862027747311674) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 1103483074513403936) (lf 14295916691) (lf 14295916691)) (node (lf 8523735103) (lf 6272631652368769122316) (lf 8523735103) (lf 8523735103))) (node (node (lf 47832447000599) (lf 139646432886808) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 1117021358502264896) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 138001460625470) (lf 14832738461) (lf 14832738461)) (node (lf 3457321) (lf 8191183112428646236180) (lf 3457321) (lf 3457321))) (node (node (lf 8117414157133615939732) (lf 116558702215196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953509409) (lf 17046683738) (lf 35737953509409) (lf 35737953509409)) (node (lf 8121032807) (lf 8781325793804024987656) (lf 8121032807) (lf 8121032807)) (node (lf 3440987) (lf 720660608143589402) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 9328869430) (lf 7969822193439333613606) (lf 73735)) (node (lf 3825606665) (lf 126450682822710) (lf 3825606665) (lf 3825606665)) (node (lf 8634004080183119200394) (lf 1130491477332590612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 974931) (lf 8191327221019652587528) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 126452897726554) (lf 118753162035270) (lf 3288473609)) (node (lf 4362477613) (lf 8855491099955487916090) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237781) (lf 134701180829732) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195139) (lf 765688909446594572) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233365) (lf 13422362648) (lf 48930482233365) (lf 48930482233365)) (node (lf 4362543129) (lf 128656283091016) (lf 4362543129) (lf 4362543129)) (node (lf 7181475939) (lf 1130525565817438282) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 6125039690877872898070) (lf 3522869) (lf 3522869))) (node (node (lf 35736342732825) (lf 963864884029079596) (lf 35736342732825) (lf 35736342732825)) (node (lf 55531042054213) (lf 139653412798566) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630361895557480490) (lf 8191075019440519381000) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359079) (lf 972862188887408666) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13422952585) (lf 1053944574500093959) (lf 7010555475006696325162) (lf 13422952585)) (node (lf 102815948431523) (lf 139646433181750) (lf 102815948431523) (lf 102815948431523)) (node (lf 990904631520952460) (lf 1130494776001740822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007269) (lf 7969660049559096819724) (lf 2007269) (lf 2007269))) (node (node (lf 1812127763) (lf 1035953267949748324) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 13690830912) (lf 12148170915) (lf 12148170915)) (node (lf 122060287959250) (lf 1130507971215212582) (lf 122060287959250) (lf 122060287959250)) (node (lf 3162383) (lf 8781559983183671934988) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 17046683672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 139651667968076) (lf 105015911276699) (lf 105015911276699)) (node (lf 13134550210374361710628) (lf 6124949611188743929864) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178821) (lf 8191102048734865047574) (lf 3178821) (lf 3178821))) (node (node (lf 11476983971) (lf 8486466138791496826924) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649893058) (lf 9372063010803357253738) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16175177933) (lf 7010510420318724866056) (lf 16175177933) (lf 16175177933)) (node (lf 3482023) (lf 87967910199328) (lf 3482023) (lf 3482023)))) (node (node (node (lf 81000833945388945089052676) (lf 126453166161984) (lf 855780693203468336) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 1035930175722225722) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972619) (lf 1130494776270176282) (lf 14966972619) (lf 14966972619)) (node (lf 136905573990584) (lf 7010456379322219577356) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 83417800140907063963435012) (lf 10469212184) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716973625493) (lf 136347495645248) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441764553) (lf 1130507971886301232) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162395) (lf 6493974571253223391252) (lf 3162395) (lf 3162395))) (node (node (lf 1279038238836817932) (lf 1116978477548355612) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 69823350956091) (lf 1053959967663145046) (lf 69823350956091) (lf 69823350956091)) (node (lf 65428391780423) (lf 666607516339306504) (lf 65428391780423) (lf 65428391780423)) (node (lf 3211601) (lf 7453367393773962166294) (lf 3211601) (lf 3211601))) (node (node (lf 125906229502117) (lf 1116991671687970868) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874311) (lf 134699301781512) (lf 57729796874311) (lf 57729796874311)) (node (lf 110620845065368920025317422) (lf 6789194527430081380360) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 85771235328024) (lf 7453277329477995986980) (lf 85771235328024) (lf 85771235328024)))))))
set_option maxRecDepth 524288 in
private def p32727 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48ce676835119fd48c603791a8a45f0334164522d879a43c2915c6830d0a01bc141826ca45303840935227807e02d403e8055244b1b4436d522386a2095a910c06704ad487e307873282db01b434586890d0a0b24066816d243b458c07181a4a43700948b147498ff61d2290bc7850eaa1b72906cc7d22e7033414782c8a2a301ac066828f011932ee06981cc9227244c538920c990b31cc3518c768e3f1f7c38f49fd8802249e052917300a9244e341868513fa28b4493891322be0d0c68549278d061a144fe8a2d124e32141948a80924f1a14340892705fe0e4490e49278d061a144fe915f2422312c90b892693fb1a0c90d8a4124361a04341868505b232ec0f48391243e0c7c910915113f9488690f92110d060bfc6259217126d487e3418d0b065e24da65dc68b0c92194c65d921f060d4876329868b0c924874183521f8d021a141c8921da35e321a65dd21b0c92193c34086870d061a141c889fd197607cc2b68b1092271a0c19783231225321634586490ca632148d78304a4371a0434192198d662f1290bc12f0262328490ad10917f1484e37380a4a423321c8ba8c688f131fec3c4520b85aa0bb287fc2d506a929c6341868514e2482c87f520d8d061a14906520f8c5a2afa906ca8114e31a043418a7106fa0e0c5904a718d021a0c538837f1481482e1c08a2ca4130b54175520780da1a0c342826a97bf1adc5ef520380da1a14901520580da1a14016802f184e312c901c0e3031205ba61fc133026230fc8d28c128dd71bac3fc86cea40332042db8c8ca1e743cc5f451ff8d021a1c34184830e3147f62418534a3f70eac00a4cb1846a32c28fcc0c923a146be07191628e3318f430e41278092049a2fcd1af00861b9438c80a50bf2085a391c7f70e4547de3f68716a3eb31846228bf123e704c409051f1817e02e45f151ef844208ac5f651ed8e221b463f686d0a3d716dc67151e9808202948db8124a3cf1a0426684d70a72339a8f2c0c701494546175915106a91d1e3fe874697af15dc5eb51e3818602fc5f551e1963e1abc59051df99c6160469751dd8ff21b628edcc7f0b02322a8c1c55d0c8e460c3d951d98be217b45d551d78ff21c928eac1a702ee029403f91d38dbe1fdc36b51d180d602328e7c6850d061a0455e85ef157126ce3428ba5157605644d951cd809201628e5c47708f634ba362c771014a1b1437451c98dc602928e3c0a507da1b8c8e2c7ed0ed5470e021804519c147060e7826ea37f0eac26b83f0a37b009413751bba34a32728bac06d22e90b16063847105891b0e3618471180d46e62668532a36b46d40524b1d8fda1bca58bc6830d022c9458e85f5162d46de37987ed0dc546d637291afa2360482399c64f0b111b0e15591af180e0b16052862d0dce0b143618732a367193c2c4821aa36301940338c80a35f031c05f8c068ddf1fdc37751ad8096015a8b9d1730d9946ae02582188e0b1f6438251a98d0a1a0c0ef826ea34f137c09451a5830646328d1c7f90e01467e037919ea3430a8c8cfc1d904dd46763178d52a337111c34084591a7634b46a583f5232e463c6a851998fee1d9a8cbc46d008a06cc35ec0a50dbe1af48cac77d0911464e38091918ff21b828c7c47f0a694636342918b80da05b28c4c0c900ad461e37a87d90e311c3e0e080ff0e1e46163fc86eaa3071ff43f051818d0a1a0c8bfc06f04d545f60628d4a8e371b0c38d47cd8ff61f328bac68522e945ee3408534a2f3106402e517780da45d60748170a2e71fdc36f517188f234ea8b7c04b22db075c10c405d808e01728b5c4c1022145a602581d70435459e0148200a2cb033c02b51638d0a45860368170a2bf1a1434083928d53183435447458cc20f5428d84c48d971b2c3a25151a2a21d1a0f1c1e103c6196a8aec65d0a0a19ea8adc08708cd45660ac817c8e6f1fec39b5157a22a00aa8aac2151f8d27be16189eea2a7197424d85010216131a3a0c7fd0e8145463fe8734a29f1254257514d823e0c623f2c7e50c8d1c26384878b8fe21e2a37dc6810d5119f632e867c8d931b2437d514b8f461ec43a651498f0e1e763fe879ca28f034c16451458cba19ea363c7970a261b1c3cf51438a2a4506323879f0fe21f9289fc7870f271ff43c9513da272196a89dc7090e731fc439c5139804a009c2aa513783ce09a289ac11f09b144ce3358381062d44c624984aca25f009c1ee41db83b60764891512da24644ae03781d904d144a602380d100ad38e68948e3907fe38aa894d1211c7a100c7145127821a4496012820486d71a141b8836aa2471a141b5512188220ff4717511f89c214c2000c007000a000423683fd09a60fac091911d8eda446e3ec86f4a2330dbc16e8302a22f02b4057802aa22b076c0ee865aa2270bfc08651118c6a443e24180b0a21b039c252510b819e0722884c0cf220f011c02b5105819e440e023841900b11e963fb87a4a2030384087467f8cba19fa87fc6810d061a1456050fd808e034402d50fb81a60b3a87cc48921ef1d9c87ac7f70ef943ce6018511181143c60fe802aa1df147c1bc8698a1db147c34c50eb83be099a874c4290b79439e3f787b58ff61ed2872c4290a31438e078816aa1c3195410c858ca1bf127424f802aa1bb0b641be8352a1b7077c10f50d9892e144a86bc2150652091a86ac48716b9) (ReplayFast.packedGroup 6 0xd3e9188cf5080245c403281b3007e492405286e70f5a1f6c36f87f70efa33ec35186810d0e1a0c1a78d290aea15f42bf86470fce1f7c3e8919b0c7233b431685bf17b9466e02580710d06086c0148443088e0b3c311848a9a5318a430149b7817e02d40608cf51a0a48ec619439b82ba0dec929868304b6193c2c8807122e206cc032803f0d021a1c34280a50dbe1fdc36b839b0d4634a4135826f04e200a40ec8443088e26dc0ac8ac1157a17b45618639247643dc4dcc02d010126de2238271007e029436f87f70dae193c2c886810d0e1a0c04190f72476022c31c89b5937226dc2f689b4a1ef307c1128c1a9a531a8c0ae917100ca06cc1bd9253007e029437387ad0fb633c466b85810c0618a467a439b80e20194341868519f609ac1378271005207642218cd5088e466c01880811879096e2888d3d018205746a191710366019401f825b1a5233cc15880a50dca1f643a8839a90cf18b4561439b8d021a1494982b103661a0434283510d46494443488670716329405880d30736340a694c6830d0a4a1a12dc48502bb1a0c8fd815d00e2120422084451a6a111c1d283ad1a520fec6a2846d01821a04341861d0c42188c2ba848b21ee4a8a0aed1fb1a8a1a04342815d04b633dc95481b125294aa68fd8d3f254a4a9e8af8d20999f11ac01f83ab199d4a9634086830c4215d423580c100ca00fc15780a50dc21b8c3fc87ed0e021c943b5925f1a6a4a8e01f8ccf88020fb212dc68323f61a140378cce82bb47ec69f8d450d021a1494a91fb1a6a10041d580ab015a11ac060815d00ca00fc340868303624a7467b82af014a1b7c37086e30fee1fe43f6877d0e4a1dac1f685750c32188c24584470852112c12d8c3704e2024294ec6830d0a333e8d4826f19ce07641128ccea51f02fc05a8c22a32f11042239196a4cf1df424551fb8d121a043438683253a18748fd80710882499c22251fb8d0247ec947529da3f614442409296a5330e4c67751fb8d121a04343868323f601c42408441088a1874933c01d075a4a6405851fba3f60abc94e851103660574032803f0d021a0c9348d3d01be030423780a50dbe1b8437187f70ff21fb43be87010e4a1dac0af92a31a7a11bc06080ad015e02ac6978401248e499c12b51fb8a221a0c94491fb00e2120400e8444a53b01240ae86890d021a1c34191fb055e4a74038848108821114058861d075a4a6694c8466a53b14440d98065007e1a043418d3d018211bc05286df0fee1df494e92a38c3a188c69792a188de030494fc401091d4a7603285111a7a03040d9803f08de029437187ed0ed61b843fc87250e021b7c3fb877d009202b40558d2f0802491c12b926702be0354008929b87d64a2e2668128a48f00fc0e7801303aa0fb49238ce2a4cf05cc138808d1a7a11bc617807b091147ee288928925224a2c678415d82b6057493386810d0a47ec94ac3931a414a3e2889294a4cf1a1c341926700e212042208689088a0eb4233801d2535499e9338511252d499e28886830d0a0d44947801b002e0074057826f24cd47ee03286830d0a0d4467b806f23524a441378ce71a7e073c0ec82b3199e00c46a2803f018211ac05286e10ff21afc8fd8d34a5371a0430e80b12533033431e52978d024a563429293872e3472947c51106a24a3c6788d2f25231a14037868304de00a42408444a51f0d44945c5110d121a1c3418685251201c42408441088a111c01483ad08ce4a2c8cb928d84de33d28cbc065018210048cb528b8d061a1415480b104de033467652898d061a14679928780de46a41378ce303b24a161128cc4a507354426b8c76a4bb1a04342925ca5031a8c29446e98dd20292930c3510d021a0c3429260a4d331cc2888c6ea497492c9188cf0a47b492467782b11a4934662229269075a3462642d1b10d021a1491e8aab02ce037c642523da47a0d446308cf70d46135c296527f8982142293ec4c10a1949ee2238440a4f3326c0ba8c44a4ef10040988054a4eb04c40915273807e04cc0915271807e029437187ed0ed61b843fc872507f60e9c1f685750436073c937d24304ad49b64899201192949ae2db8434a4930abc92452698dc61fb43b583a5005200fc1fd924707d9499e2228cf2a4cb46c46408c8f055e43d2931c6d10f0149862db869f1581497e15783510022004c0b3842d04b9497626b86a3153d496e26b91e8a397472c69d84731a85496636f80a4a4af49341548ceea4ab0d445505253a4a60ad415b8cdea4a733ac1598d24a4a31a8c1a8839d07151fee34186810c42193c2c647e38ff61f8c3234b0183aa0d44138825694bf1a043428a5f06fa0e045554a398d021a1451c8b01070629ea927ccfb24563352906d20d190522ae328806719e2135c27288aaa49b0abc1528cfea4970abc68d5203805a00bc60f92031885492615b8cfaa48f15d410d52458c460b3a8b8c47d22e1297e340868514be0dfc513524384e20b22920c4750149467e67f831318c529c65388a80a323005405291910d7d32d63418685196a467c676523da47a3252915c1d9245548fe02484dd025148f61a88cfa8ec71fb43b147718eaa1dc291dc06b0d061a14142826aa3a7474c0525239850e48de0ec8200a46b1b84052519386a202948c9815ea1eb029424790f50dbd1bae017803f017a05d402a86eb01fd)) (q (ReplayFast.packedGroup 6 0xe360ae847f0719109e69e8d4b0b6e109a95bcc33247633d21c6c38d018202d405f815d253e34f46828c332476498467a44278c9e1a0c342842719c90e360ae8681231e0e32561c40d09110e360ae868115860e3295ac39915014abe3408ac388d214d21c6c38d15864abc9308d2ea55f2b0c95752b38d021a0c699861d0c46123c20a8d38a55f057434092470a69096e0d8806504b54aae189883ca48f120c69d4ac382ba1a0429a838d055e01940d8803f014a1b843fc872525564984957804b0bd61b8c3f6876b06a21a0434386851a7a1004923825704e24ac468186390c5a1a7c56152b181560b22957d2ab071a498467182331a814aae0ae8681255647f46a152ab871a0abc03281b1007e029437187ed0ed61b843fc87250e02057492f850f0d0214d494fc4831a95143e01f868125550e360ae838d0d02463a1c6c15d071a472c28782b703620574032803f014a1b8c3f6876b253e48c46798cf1255b48c401f8681075633d4955c401255346e41f5529f8a1e0adc0d891a902ae4a7c953cce10456340294fc2b703624a5694a8ce30456340a94ac0651836336403786830d0a09bc0ec8cb0983700fc05286e30fda1dac2c08ccf071708ac682415780de019401f80a50d061a14915923b04d609bc13881cf02ae34bc37087f90d7e1b7c3fb86d700ca00fc6608c2b00620e2a0abc065007e029437087f90d7e1b7c3fb86d7183600c41128ce3183e0eac0ab4c1b8dc21fe435f86df0fee1b5c032803f198a306c1d5802d02af055c03e51a9856e01940d8803f014a1b8c3f6876b19e6335c6788581199e33d2287c15d071a33ec03791a919d6143c927ccfb00de46a46758225249d47ee8fd8d2f250f11ac69951fb88e611b469e475185520acc66c47198d021a1c3418718871b1a048fe425b81be0c4c8f4415d82ba096c1c691fb254e15fe3a8806503620d442bf4751818235122bfc57f0ea2341a42ec6810d0e1a0c342862d0c722b0c2fa8abe8ea3090c6a7457f8ea2354469a847b056200fc05286e30fda1dac38b885d009635142bf9287254515fe0388683074a1114055857e90bb35441588d3508f600fc327868519ce16440ea8581042e21741f78313099a04ac63951fb84b60e348fd8cf68ea31d4469a51fb80e24a723a8c4011a890e360ae825b1aa2193c34186851a7e0e3405f80b51a0e30dc8af8d21247633dc2db83511a6a16246a785771571109e2c8839b8b022ae21c6c25b1a7e4a9c0ae825b1aa20e34918926119ed0e360ae825b1aa211dc03281b1007e0adc05286e10ff21c94673838d19ee16dc1a881d504b90e3612d8ce702ba354423b8065036200fc15b80a5071a08ac683438d80de1b843fc86bf0dbe1fdc36b825b00ca00fc3418685247609ac1378c3704e2073c016838b937201f4213815782ae005212dc15d04b60e6c1c6838b23f61d424d9c9b30c5a45b4300475182ba45c41cd825b071a0e2c3a88d24a2db10044338bdd8bda123a433c40100e21a0c433475180ca06cc15886810d0a465c5ee803f014a1b7c3fb877d080218a4247438b836601941a8838b0182352c35186810d0a0144495438b855e093c8b8803f014a1b7c37186e50fee1fb43ec877d0ed61d448b6929f0d460e2c95486810d0e1a1431c92951a094aa634086830d0a2b0403891710d0e18e456185ed0c5a3404200886790ce4a8a94fd171055e00fc05286e50fb21d4437187ed0ed61b7c3fb877d0d021a1c3428d3b1a12352c4d9863907164a561618ac2a2db45c401f80a50dce1eb43ed804b252a1a8c943804b0d161a1c3018623059e03348b682a105954a568b8804b1a76352c92892878aea0872928c03f014a1b8c3f6876b0dbe1fdc3be80710d064a8c95083a50c461114694c0ab059d33a62bb8ce8871b0e3469491fb8182466a694c15d22e201940d9839b071a3494158803f014a1b8c3f6876b0dbe1fdc3be825b2336494403281b3056200fc0528d2923f549463408685136626da694cd2917b947ee34086850726337a694c6e70f5a1f6c15885811a51466e3408685232f0e5c68f4bdd8d021a144dbc3931a350e360ae825b0c9e16441cd81b300ca1a043428351055e26dc3518abd071a03048cb438d8d4645c401f80a50dbe1b943fb87d90efa1d445ee838ca1ef0eb4066846697bb1a8c34086850c9e164455e917121ee16045ee8ce4a1ef08546704bdd8d021a0c3428ac10bda4a7a4dbc9b70182352a4dbcceb055e193c2c89171007e029436f86e30dca1fdc3f687d90efa1dac3a88d3b22e226dc6a589b3807e10044d949b78d021a1455e8215071926ce03886830a4a26c61f5886789120e94223844287371a04342839b10ce48c494c486797ba05741cd8d2504b61a0434289b710ce0e4c92948678d0601c4342826f0052110c22381d904d609c4327859122e206cc032803f0d0e029436f87f70dae1df44dc90f708b248ec045863910ce26c44d9848d232f33942c08d3293631a0c2f785f1239e05644d84d25a2be34925eec39b136b457c67748678d121a0434386830d0a119c31c808b10ce05645608abd0bda2b0a433c6810d0626d23f3cceb0a1f08ac684439b84b605744db839b246233c4918924900e2143c288868319ea0d3c0559196869f48c467a8cfb0d461a043438685069e15fc31c886719d915fe3438635059d) (ReplayFast.packedGroup 6 0x1c042918485080202ac05683e90096055c34086830d0a0d3c1a88aab24e22a1c0b181670d4634b40b980d501b20eb462c844307aa043a1a7c6e50fb21eac21283e902ae493c94984d5069d04b60258219043a00942ba812d099a0fba57ec3e92462055c3408685090646a457e91c19a3633c48ec8d34a35306c40d98d2095fb12041f4923102ae019401f8afd014a33a634086830d0a2a845cf8b9904a60e146774afd88021a0434189b18dbe1fdc3be838d118715d430c8623091d0e3637187ed0ed61b843fc8701199e4a8c1c68d1c87d31a04342839307d122fe234846d22f64a721f4c3e91a3e055c34088bf08d214d423489b122e2354423d88c2936311a43fd48bf917e0fa48bd81570c9e1a043428483253e34cc67285910b022a945d3837f15f922fe1f48ce513621fec0ab864f0d021a0c342859111864a142c088bf17462a945d383510d4617bc67b9299174926c68d492531362055c32786810b2247046738ceb0d4633a45d351c18362019401f80a50dc61fb438b80ad02ae1a043418685250a16045528ba706a20e0c3518cf72382085a942c1570d021a146a8924f23b30d443508aaaa35306c41f48065007e120469e8ce51a660eac15980a50dc61fb43b5843307da101c6a444338af635221f4c3e9255e10cc66f83e90d0214d40ab8065090611fc68d8d251a3a16041d58ccf252a33063b48c858ff21dca219c43308d211b423887fb1a7510ce1f48681086614d2615c06f01612c06038844090bb00fc2008c84886706c41f48065007e120c23f9253014a1b8c3f6876b0866338442e8ce2886701940d8803f014a1b843fc87730e4a1b7c3fb86d708fe02b40ab86830d0a330420092471a5e2c04219842f0b6e001c6154cc180ca06c401f80a50dc21fe43b987250e02120c327859108fe02bc0ab91a91a5e2c04660842ea35301940d8803f014a1b8c3f6876b0dc21fe438081570d0a46a41a88167154a035400880df0b020fac9458c76a35301940d8803f014a1b8c3f6876b249e46a42c0922b199e4a121f4c3e923b2346a94ec46f1a6947668ec83e902ae1fec4614bab81a602c2461c64f0d021a0c3428d351a7616443518ba715562eac46185ed06a22eb467892998d061a14037826b252f0b1c05851d987d2476468d5295a4d610bc677844b2476309a8ecc3e902ae00fc8ec89b0a5271a8c29649b182ae1a043428d3519c234ec3518aab06a226c28ecc1b108d202b403286830d0a12046978ce10566029436f86e10fee1fe436b87010e4a1dcc580842f000e497c615ccf1247609ac615827101012c0615980ab015a0194223844b185648ec6788b01012133060d8806524be26c66788225245633021f4c15700ca00fc32786810d0611b420089b10ff6494c2c883e91a42337c69281b325250fa64d887fb24a611b4032803f03620fa40524bdd8af6354a1f4c03f08da10043fd86e30fda1dac64286e10ff21dcc36f87f70efa193c2c881570d021a0c92a83e900e211042228447074a122c8ec92a287d31004236815700ca0fa495191df17ba10d292ac1570d0a495492743e982ae0fa45cb4c8587d60fbc1d283ab157e477c6a149b1880211b40ab8065007e193c34086831362348466f81b3190a34949298591252716040528ba717461b7c2f791978fee353e3be848e990b11b40ab8065007e120468e83ab18ba333c2bd8d2298bb1da43b587f90fda1dcc371842f014a112c1568c27247633ba4d8c46d00ca00fc0d88d4f24a6121405286e10ff21c044d884cd18ba4a240578157232d317603281b1007e029437287d90f561b843fc8701015a055c0a98c85253a48ac26b8c5d044a317a4d8c6e30fda1dac36f87f70efa02b4200846d007e1a0c4d84d4f9a9e4a2605581cc9a9f12040d8846d02ae019401f86890d0e353c05282af05664a2466b923b08c6307c2258b529a9f1204057840108da055c01f86e10dc61fe43f687010ed60e341f592a3099a465c63acc750af6339c26b8c5e98eb353c26b8c74a4f302bc8cbc129036202b403286830d0a009406a80e104de059c0b0835124f10e360d8815700ca00441d5816706a24a220abc6810d0a0e340ab80c1232d057605291b70245055e0ae868102ae14d28e7c3a507562afc69e4ac18d021a140d3839719412afe34189b780e211120abc6810d0a0e344db86810d0a0e340ab9196936b1b8c3f6876b10bb100401f885c82af0e340ae847f252e26d41c6815d090634940ab86810d0e1a0c34285b715821ccc55c85f10c6a2afa4dac15d08fe0e343408685252611a4032838d02ba120c6928157056200fc0ad80a50dc61fb43b5840110bb1a041d592a882af0e344da815d09061a1c0ab8639071a349423f84690c9e16445488a9302b62aec2c0885d19b12aee34291cf15752a4e5499294952f08ac6714a9385560ad466c4a9199da08ac66b4157871a055c4dad2311369055e1c6815d0906349423f864f0b22055c94b8a91152648ec4da4a93871a457c6134a918d121a1c039844b08c61a04341868515262a5c2fa8a9082af0e340ae846900ca1a04342815b02b24aec287815724764a620abc38d02ba120c692847f08d230840ab8c1ea5770e340ae84831a4a11fc2348cf319c6055e15a81568a1f00b41d5844b00fe1b6c3f6876b0a1d0e360ae8681071a14d295cc04b0161))) (q (q (ReplayFast.packedGroup 6 0x2aa604686830d0a322c52f8cf0954f0234341868518fe297c66b4a93811a1a0c3428c8d19e6297e8de8170947302344898429124526d60da81b918e645d4648492380d2100401f86810d06217405285750dbe18643fb862324cd217601f80690d8a333a046d15f0119055e66f8d250c9e1a0c2c88d1b0b022e8a0aad1a30ed1023604680c1016a02fc6828d1f256e0d4404681570d0a0144491412d873229ea046c12d011a45c40aa92af1a8904b6046812d08d21c62046d15f01190fa62db8d2e811b055468f83e9011a0554096815706a21a043428aab0d062a9c3438639136a352a3f3ca5f14710fa642e923102aa33d2046c15507d2019401f87e7025a21749189257014a1b843fc87250e022a4c68f8155025a055c032868506a221540b38163001e05cc12b827104ea30cc38c80ab01192a4e9188cf4952347ac675485d8fce05541158ce48fcf04b46828155917e05521c6c3510626289a0aad15f10ba05541c68d1b246204b434387e70c7205540ab86851a7633c4316835115512306340862d0d462eb242ec12d02aa34023f3c6810d0a0e5c0aa812d02ae1a04342838d24621c6424191c08aff1f8c3e0438d82aa0e341158ce0871b04b46804155a2be0554340838d0afe1f9c918923d02ae04b43438639152205542008065007e1a0c05286df0dc21fdc3fc877d0ee621746928cef0c5a2bf4460848b24f6347242ec57f0fce48c491e8065007e029437087f90e4a1c040ab812d0d0e18e4548815510ba0d44549485d8d0233ec3168bad0d4614d467b47e7825a1a1c2bf863902aa055c032803f0c9e494c2c8885d014a06c469287e719fd217632785910d0e18e434086e30fda1dac42e84cd0a722dfc3f3928300922e923f3c62d0fcd2e96266812b25052dfe32785910d0233fc66c8d091a0e1a8c2c08ba68aff04b40aa8718871b14d48d44155825a055c343868302aa48c41c6915f0c722a442bf81b123523494677847f0c5a34742db8ba88aff055c096815524620e348af86870c722a4491e840100ca00fc05286df0dc21b8c3fb87f90fda1df438087250ed615fc54983511a4a2a96316848e9527055c032868502ce2aa400782c104ad2a4634086830d0a48cc6848aa7155626d62f78aa88aff1a1c31c86810d0633bc6768cfb0c5a2eb45d486a30bea33dc667847f19e50e363408685090615fc340868507260e324d8cd0709ae318a1c6c481025a019401f86810d0e1a0c4d8924d071926c62408155246204b4032803f0d021a1c3418cef19da0aa41c6c0a5071a15d41e4c63d0c31055609681570c9e1a1c0aa86390b220f240d88d250fce18b48af8cfe8fcf1a043418bad175217d45d243c9a2be04b40aa89b10fce093c032803f014a193c2c886870c72055c1e48a910456339c66f8ceb08fe0d444da91df15752a4632785910d0a33649198d090b022a921e4c12d02ae2a441158cdf079233aa548ccff079234224d8d15f24a51f9e0968683015a1a140aa8a9104de00a4032803f014a1b7c3fb877d13621f9c549822b19d51f9e20086830886111c245862d0fcd26c666c8225196905563408685090605542bfc39323510556342868107261204096815519be13561158cfe82ab10040968065007e1a04341875113620292096c12d117e34cc45f846908f21a0429a8d44825b04b40aa83e98362466a0aac155025a34ca1e4c6810d0a0d443518aaa82ab457c09683e92462019401f815509aa48f40528d1f1a32019401f83e9246204b40aa84d5247a02940ab86810d0a0f241a88aab0d46352a26ac03f0d021a0c3108cf50aea347c8e78d49055e101c8e34155825a0fa49188065007e0554560923d014a347c37087f90ee604b456083e92462055c03284d50afe11fc94f8afd1a792b062418d4482ab04b41f4923102ae05521e4c6e50fb21eac0ab9281249d055634086851a3e476467a412d87d2012c0ab80650d0a04b41e481b11582457c06991a9016201ac03888551a36309c68e81550a1d0f268af812d07922dfc8bd8d3496ff019401f83e90792492c05286df0fee1df45bf8ce91a352dfe09692b2879304b41f4923100ca00fc3408b7f079248f40528d190a6a348268cc6e10ff21dcc1f492310d0214d42bfc15700ca354467b857f15fa34fa1e4c40107d248c48bd8d2102ae0134341868519ee4a941a883c91a7d2dfe09683e92462012c0ab8065007e1a0c5bf923d014a1b843fc877319d233bc6928afd1a3a01c468c4ce98dca1f643d58157250249525bfc401025a0fa4918815700ca00fc34086830c3a188c543489588962252543cce921e90f2642a8a87088211141e4841e825b1a04342839302592bf61d5926a869f1a14550412d825a346c1f4923115fa04b40ab86810d0e1a0c3428d3b19e20d445538aab0bde18d4554412d95fa0fa40ab8065007e10041a781b1035e46a46928c6908fe34741d592950eea1fb43b5812c869f0fa49188afd247a055c032803f014a0d3c37087f90ee62dfc6908d2508fe34741d5929496ff0fa49188afd247a019401f80a50dc21fe43928701069e02ac0ab84d506a2059c007926e89ab48c467b847f0dc61fb43b59231255a33ca1a7c40115fa0fa40ab8065007e029437187ed0ed60d3c692812d0a461a04341865109ca31a426b8b7f07de17d45c0434f80ca00fc05286e10ff2) (ReplayFast.packedGroup 6 0x2a6e34586890d0a2ea21f4c08d24d90ade15b83e9015e05b45498685015a05c401291b29527023464743e9856e2a441f48d32952302b404689130d061a1494f847f191e34f40b885b7004a4a321f4c16d0c9e164415b808d0d0219446a58c8f19ca35142c091750d4631c427284d7171d0ade05780ad0d0a0adc1f48ce907090fa604682b707d226d40b6925315210fa6056808d1226491c23f83e915512a460608469015a00fc3418685070a45d40b8802501aa038c1378cf119c231b46278067062604c48da4a3988d20234489803f0bf2019c05286e30fda1bcc51c85b719c631bc35e8c50947300fc63b8c590d7a33aa2fcc469015a00fc0268a9319ae31840348313014a46dc8fa4385811a322a15bc0af015a05b404689130d061a1415b917502e20094071826f249210cc10d8575070a11fc49184858802030423480ad007e21745498c6f18a2019c0178131124d0e160b682b7086602bc34280ad02e2009410d8575090a02344da86850d0602b415b8171004a09bc92480c108d200fc1c286850d0602b415b8171004a09bc92480c108d202344da865122ea1394242868119f633dc63086a309ae22e492844338d0a1a0c0568171004a09bc07180d522ea0234489843308fe17e4491c1b518ee31bc45fc5b718c117e692480c108d20234489803f0bf2219c03380a50dc61fb43798a91007e160463b8c590d7b0c4c8f945f98c9e16440608469015a00fc340885d1a86338c5498c6f18a2075403385f8886745d43428683015a05c4012826f01c6035401380c108d202344da84850886111c21986bc912b32b48d28c3c8d7b02344da864f0b22492401f86811aa233dc6738c7318ae019c2c081d50bf30c4c09885f914d910ce9248401018200fc219886700ce1af2433ccfb0b02335a219c64f0b224924060803f08660e16033838488671a0467d8cd718c21a8c1898a6c856f0304234808d122600fc64a82b7086648c48d8920108fe26d405286df0dc61fdc3f6877d0ed645b2219c08d192a244c63f8867240211fc2194867811a48ac1128c7c8867023464a8c7f0b02193c2c882b7018211a401f8681136a121464886a311da0e1605286df0dc61fdc3f6877d0ed6219a0b6c08d0d161a243428bad02da321c68f806d231a05c400c80e3147202349088c870d0a01b40b880e3189604c4902803f08d212042418d1d1a42346c1d58ba282db023434586890d0a0e1461983850866023444a88bf0ff61a0c340861d011a4ae464580d3058e05b245fc6830d02187423684010ff645ec45f48958d121a1c036806b00e230542318895191922fe04689b52462188c5d6803f2572034c163816d24c90e162198bad011a1a043428651015a11a42408483136a2e9445f8c8f158234f48ba817100d231c427280d509ae2e0454d838512452e960468483136a11a405780ad175a00fc3428aa91916019c157917502e2029463680d501c61b8c62787ed02621bcc0908d190626338245fc08d090626d42408469015a10cc5d686810d0a194445f8a93191a34fc03382af22ea05c463784e501aa135c5c08a9b12470e0c8f448bf917e48c40468483136a11a405780ad175a00fc342892322ea05c401280d501c6086c2ba8ccf10ba1db415787d919ee318462286f51557135c93a4923917e48c40468483136a11a45d682b919020abc491844b182a324c11e920c917f023424189b5090211a40568bad0d0a22fc6718a93191a34fc1598067155522fe0468483136a11a405686830d0a22fc8ba8171004a09bc5d282af18eb0acc66b4ba5875601a42008bad007e217405286e30fda1dac63a83ea917f023424189b508d22eb463f82b310ba15ec6494433975a023434586890d0a10cc6438d1f00da46340b8801901c628e40469211190e1a14036817101c6312c0989205122600fc2348481090634746908ba51a3510ce5d6808d0d161a243428433117e30ce6478ba980da46340b8801901c628e65d480b0917f2eb4219808d0d161a2434288bf1472322c036918d02e24ae40718ba894732eb421987fa917f1a0c3408bad0866187431188bf055e019c046803f08da10048bd89b5014a28e436f87f70efa4a842458c911a7e111c0368440975b023405e80b5018232a461991a5191d10ce0468483136a120423480af015a22fc1578067007e1a1405286e30fda1bcc2198d19175a323c560917502e231c406a80e318ab135c93a8c549a3302343428c8b19d305c465ac02504312eb6046803f0d0a28e46468d3f22ea05c463780d501c6135c93a8c50886722fc03382af011a120c4da8469007e029437087f90d7e12040568bad174e33942198d3c975b019c0468913007e1a146458ce11a5e05c40ea842d01aa038c00a802f189d2e9e0468483136a120423480ad0d0a28e46468d3f19c62aae8ba817118de0354553c31324b522fe046868b0d121a145558aa7246233d464088bf00da46340b880e3174e4ae45d4c0cd01a606925d3c08d190245d4630868500da05c40718c45026200bc489803f0902120c5498cf715522e962168ba38802135c02a83eb16ff46643664afd811a1a0c3428c8719de297e0368a5e954f1fec555808d015a12042418aa715522a4c4da82b308652aae05a80c1256d10ce0348469011a00fc05286e30fda1dac51c8c8f158210cc8ba91bf18e1)) (q (ReplayFast.packedGroup 6 0x109c6994485811a193c341868517de2fe46018c0f06a216dc2c8839b1801003e65d8219090a323c63c80c5001e1fea242c7fb056e0864241800f088211142198cab018a2b02222cd3d018a3292220cd1f018a3282219c5110d021a148ec438b811a2fac0628c06856f0adc0468bf10092459215bc2b72362326c6798cfb08ee335c0218219071602941f4c0c519e90e2e67d847719ae010c0468bf101a21b8c3f6876b19e20eac43383ed070f0fcc02f42b780921fec6798cf508d6335c021808d17e208648d88483070e029405d82b6870f33cc67883ab190233dc288846b011a2fc48d886e10ff21dcc217844b056f4624610421984320abc1568cde843331d4677400fa386120c23480ab2362029436f87f70efa08640078913190e323464787e708524914246400f88d2470c05286e10ff21c9438086df0fee1df424180ab059e0b243118271001e0d4468f8d1b1a460ffc247400f84ae003c0ea816719c6144467342198dca1f643d586e10ff21c042348cef19e6320467b85110a4e133493c416d89061fea046d15f011a0adc643868500da05c400c802502da086466f438588e6346a0b6c16d09aa0ade0b6808d0d020adc1c2804b246217e41c3838b231e26d21c5c68300e2023401f8685071634ec6808c8b19e202fc0b88067004e11142218469088e029469986df0c5a1fdc3be848c87171a0c038803f0d0a19441f4838b231a05c4242802701aa038c222844308d211fc22384e50866110435e80a500ce31844558cf68d7b00fc36f86e30fee1fb43be86f30a1e31c462a8d448a1f1004316848a888300fc67d8c7718b2352c033802f026227f2219c173011a244c3408d0718c626c46238ced1a123414351925d005e04c4033840104a2489c4f0808b18450e2e046803f0d02320c62d91b1192a02fc23d80a50dbe1b8c37387f70fda1eb43be876b0fb60e2c55f83a5075a32241fd83eb099a135c29c8c9087d3023401f9175190646c464a80bf08f6029436f86e30dce1fdc3f687ad0efa1dac3ed838b157e009c1d283ad19120fec94d438b811a325423d8c83017e1a1c23f8c8f0c7232444d988c0870f120438c438582da4a9c0b682b7070e1a0c03886810d0a19441c2917502e2009c222843308fe31c46728d4b1a8a139418986a309ae296a1c2c08d07090e1e0468481157e009c8b18385990608ac63f42b7870e34bc15b8385246205b4046891307160e1c046891324620fa42db8cf087d3090c6a94385870e0e148ba83e9036a31b21f4c16d070e0fa454b8d0087d30adc929816d070e0e141f4844108ee11ac6a54441a40e09c4034868500da05c407180d5231a05cc2429175007e029436f86e30fee1fb436b86f3088208ac901807d183e0a1c6584441807e318c62386bd19b10fa637a8a92870f0adc0b6808d12260e1c91883e922ea12141c5892307d21a14036817101c645d492491cb007e1a0442e844119e631bc6288067005e04c405286df0fee1b3402a8401152214d2220c6810a6a492401f8069014a1b7c3fb870d0d9a0234489917511661a14036817101c646340b98a910882143c2db8c3f112a0e640e0485d87d21a14036817101c603548ba91cb011a244c01f885d00d2029437187ed0de622cc45f85b7250649d462c48bf807e31145558cf6916722fc63b485d807e33cc6378c511a7e019c09884d702b90e2e6818ced0b6e34221c3c2b702da02349298387071626d442e843315210e2e0b682b724a60e1c342806d02e2038c06a802522ea121434088ed0a6a0adc929816d070e01b48ba84850d0a05c401280d501c623b48e5803f1166029437187ed0de60e2c15b816d24a60e1c8ba868500da05c406a8485239608ac49348b38ca21394327859100d2350c6378d3f23be135c45949279a06467c63189b100d247a2476c6830d0a09bc51c43878c9e16448e5808d0d021a1c64a8c83191a31fc2c088ed0c72323c55d862d070e2f6a476c069011a320c05f8c1a90bb023434085351369121605e80bf23764a3a1c5cc5f1886479c93a42b7856e05b438c42b782da1a1405680af056e05c4012838b1a0208ac10c8ce0871705b43428683015a0adc0b8802504de17e40719175011a120c4da80af0716086c2ba84848bf3493492b8cec890b12146a482431a0911065d6803f188a318467a802f24ed0e2e0b6844107163392220c16d0ea2023424189b5175a1a1434180ad056e05c4012826f22ea035407185f900ce2e9c3f342b7811a120c4da8bad08d200fc3408683190632346478c8b055201a442e8401014a15d436f86190fee188c6a7416d811a244c01f86830d0a05b415b8c87242234940368171240a009c0718c4b0262110403382b10b6e34742228d1b08d211fc5d68d1f1a4210040db892688832bf415bc16d0d121a1c34182b711da48c454d83e900e2110422290f7257123b647682b715360e12549cceb0466354a37ac68500da05c407180d522ea0234489803f00d211dc2db8cd7188a3184098831302421bd43ec86e5014a02f405a8c9b234a3082476c2b70d0214d40b6864f0b22494c15b808d007e1a0434189b5152601c42228027074a0eb48b18c89192a32448ed83fb08f61a8c1f688ed0ed61fb43718bad01492a4e15b8aa915362a4a554c16d011a26d492982b7153603048e5808d192a31fc646858110b9) (q (ReplayFast.packedGroup 6 0x23460186c3001d058e0b1800f08820fa4930917d19590fa691883e91935110600792312362058c22080d1036248f4025876706a2111437087f90e4a46cc0e7924324451d9e0689231247a48c467c8cfb08ee012c6788045075615dc3fd80a4888b1a0c34291cb014a011442f85b71a751106918808d181e49845f8416382c61a0434184830c3a18843118575088a34741c28d1f0882346c691804507560ffc1f691970ecd111600786810d06058c24186210aea48c48d881b110ae33cc69e84451a5e3504157804508da0ffc05286e30fda1dac8dc83ee90af06c400786810d06058c24186210aea48c48d886c310ad2176239928690af02345f8838b180e300460682af08d601141d5877387fe471a0b1c00f02c61bd604686c317f1058e007923102c61b0e06891ac82db1a140228cf106a2215a0b1c08d17e20d440b6400f82c6003c6418c7f045a324a0b1c1630d86023490a46c382c6003c68e8ca104d6349467f864f0d0e18dc2c58d230c4e0e8458b426ba3fe09aa02dc04700b509ae6508cff1a4214441d08afa82c702341358163071b4424601416380ca06c4007816304d61a1c31c87730dea0e343619109011a301c3168427011a301c34486810d0e1a145f1846308962a541bf8b648d874424361415b8d02056c1bf8a508deb003c0b1826b0dea1a1c31c8773221212123b9c08d2212303a361c06f011a1a0c3428bef00861b0c138826d03b247ba242c08d0d061a145f88c0706a216dc9074427819607321c6c08d17e6033c046910717e50b16341868514f62a0428885b71aa109ae00781630ea206c403282c519c6340c6a18ca507320e341358426871b340c65283991a861a0434386830d0a33cc1a88a81150a17bc31c8a82858b003c0b1838d090a109c162808d04ae2faa162c75107320b14675864f0d0e18e467285910ee50b161cc81b100ca2174135c04300de1a0c342826b04e20a1c16282211991217603786830d0a09ac143822119a9121624284268ff71b8c3f6876b00b60fcc1f6442780de1a2c34386830d0a4684135438d801e058c3a881b100ca193c34386f50c72470c2c887fb06a2109c15b86e10ff21c9442e81d507192176342825d0b6e32b41cc919d15051fee67d8c9b19ea0e643b9c62d162d1c3604686830d0a303c5f88beb0b6e0d4495a46f599da4984684416382c61a14341806f04de076400786f519c6340c1108cc48deb003c0b186870d161a0c037868504d609bc0ec82a30036023438684830162032437a8bf28e1b1b9c8c486f5811a47bc5f746e78d021a14683851115f62a841bf8b9e82c7003c04681631806442435eccf306a2340c65283990d0a29f2242c08d04ae2fca1a7c6e5014904b6046868517e22fcc5f590f306a204b20b1c34f2212058c66b8351001e3364340868519320e6453d851123fa339a0b1c34f2212058a15bc46b23c901661f9805884af011c8c44163801e0d3c3a88681056e47f40648043036201941cd835103aa194437087f90e021c9412b827123a212140b9816302be037c93446518ca234146548d4501864902328c46b014a031c0628c9c890b032403580470d161a24343865123a202440cf91cd08ba038420c91a6873733b464d8cf70732144457d42b78d16003c34486810d0e118c0d091fd0d0a0e6c1a882b70a222a821cdcced1842326c67a844b07322b7a1a7c08d17e20d4434091fd02d90ade3428c37195635140bb844b130505b6046868521e62a820adc6830d0a28b451384291445003e0ad808d001e2fa20adc15b011a2fe4007c00f00de1a1434182b704dd056e03281b102da472c8e18685001e1a0c037826f04d609c491d922b02b60ade06882b682db1a14007868300de09bc046834f015605b415b8be882db003c1a780ab0d0a1a0c037826f011a05b415b8bf8869f1a14341806f04de006c34092990c3905b6032816d0d06003c037868504d609c491d922b238647ec0ad87fb01561a14341806f056e09ba0adc08d02b6300a15bc01b00ad056e0468bef180e2fb45f182b3006e112c05d8157a3a60202007c64f0d061a14007816d24da06c468e8cdf19de34942db85911a36055c2c0815b157105b615b8c8702da26d215bc16d2351003e046800f043344a45fc400f8432193c2c882b724da003c3428351069e338c6378d4323be0c4c515434f856e0864936800f06a20d3c32785910d061a141cd8ceb0b6e29c21cdc6830d0a0c4c6368c7711660e6a1c6d26119d50d3e32785910d061a145168a2b0b6e33ac5ee8d3a856f08640078cef19ae31841898cfb0c9e1a04678859110ce1a7c5364219801e08646438c7f18b60c4c340865102da322c2728c9109ae1a8452d4219801e0adc10c91b10ca2470c3fd816d08d213941c6834f1a3a337c68d8d2118d2347c1d584d70a22295c10a83f116fa317430790fb08810d3e328816d09ca1fec3428351069e1f9c934848519c634bc69f831309ae2892293cc5f0616319a242c65109ca1a2434386830d0a49a42888ce71a6a0c4c5168a250852134c5118d4d220a11721a7c469069e49a424280df19c634bc69f8445154d1216342851124d2339c1898a28871b02343428bef17ce2fe4879838c856f33bc6798cd718c20c4c630865102da33c42728cf709ae144452b400f856e003c936848501a213560248056884f) (ReplayFast.packedGroup 6 0x1a421843eb808a0faa1f8c04507e10fbe02283ee842f010c10b412580820492091c041024510be034842e80ff018c03f408380c6020a12ec06704b910d6034843482cb01940b241218cba04823b0c7f10fc91d763f887c28eb71fc43cb47558fe21eda00ac7ed00291d4e3f687c88ea31fb43cd46ed8fda1bb23a7c7f724b11aa63fb86a88e7f1d743ad47318eba1d3a396c75d0e7d1c963ae87308e431d7439046fd8eba1bf238cc7b10f451c5e3d887988e271ec43c7470d8f621dea385c7b10e151c063ef87d08dff1f7c3e246f58fbe1de2379c7df0f711ab63fe86ac8dcf1ff43e546e58ffa1efa371c7550fb91b863aa87ae8dbf1d543c246d98eaa1d92361c7ad0fb51b063ec87aa8d7f1f6438946ab8ff21aaa35ec7f90ec1191e3f586468d771fa432346ad8fc2191a00ac6c100291aae35f80148d531aec00a4219834e0862353c51d22a519ee34086a88ca301bc89b443d80e210f204ac06b0129024603580908adb197c2b643078cc60c1a21fc071087d110e03884428b9b1a0c2e6421b8096086a10ec04b043909be037826e84cf01bc133426980de09a2324c06f21d509b6037826c8c4f1a0435643678d0a0d9a2fcc6810d4d174e34086aa898f198426345d18d061742095c0490255023e035808e812701ac0494129809204a22b5c65f0ad515ce32f85728adf197c2b745718cbe15c2265c6610995131633084c48993198426445cf8d06173a2e5c6830ba514e634185ca860b198c18243098cc60c22181c66306050db6342836c86d31a141b443658d0a0d92293c06d21c505ae036816a82df01b40b744858cc64462222c04b21b511060468c088867023460343e9811a30021c5c08d17f90e160468bf6858b02345fc42b7811a303214ac2950d3109ae0a481c2843f36040bc8d688433019406c817502bd07062a8802a833b176434c419b8fbe1cb20b8c5d50c79056e0ce869703350486281867a814b1eb43a9407d8eaa1dda02bc7f70dfd003e02b8121001e340c68782411a81003e00781531226015c036808d0d0a01a405291a5231a05c40b98181004a00640ad921117f233fc6138c4b0082033c05c8035038248c467785b704ea349403e83850db602c410f8d1b0fda120c2ba876b237e34820e0c15b19be04840ad8d0b00ae08a467f415b801e056c342806d02e2058e00c8cb482b7003c0a991750242244c05291a50d121a1c10c846304d50296007805702b602345fc8bf305520292090c057001e01b40468685024205c400c916518062fe4034918d030205cc8d29175011a2fcc5f391f117c62f941548041036a00d40b1807d0db21fe437082b7180d058e046827104ea481c5f84121801e0234162800f011a058c02b8121246217e4007815b014b45d40468bf323c62f9c5f581b5073246bc5f280d7025e02348ba8be7008201a4340918d02e6070438887130fda1f6437986e502460294266846908ea14e46044121801e023409082c582b62fe2090c00f011a04840b1c15b1805048600780570242056e8d780470d161a248c4838a82431f9c0a98913085601a43a8917502c602345f78bf323c62f9c5f58313036a029437191ef0fda1bcc0908be505fe0d0a090c0d7025e048202bc0570096003c036868519d1016601383e280af1a14007806d00b205c400c80d3011a056c02b8bf882b71a140368171003246940a9891322ea056a135c2c50fcd0866135852682b7034c02b87e7011a1a243438bef18062f9c189842908c6056a02cc059011a08621c6c6b903890e2e0d2918c80b3016400742c58852056a135c30d062633720adc15b14650166894805882c701040218c5e80b345d4036808d17de300c5f58be7056606ac1898069008602343418685180e0e2c23580a50dc61fb438b8059042e073c0ea826f17e101660468c0d0af63002007c059191a003c918926d19160eac2398c8719020abc0468be92362323c64983ff02c6442463c4163808a1a0434181ab018a029436f86e30fee1fb43be876b11860fb202cc163001e016404682c517f1058e02c800f00964594135835102c6003c918808d0d161a1c3428bf3071a0fa453d82bf138e45bc14d43e9811a47fc879438d811a2fcc6018687181e18e4242416380b2003c02580d302c609ac02b808d18064984607426b801e01640469231058a2fc20b1c059011a0e34007805902c6442413543c985420b221cdc02907c50b16025916484d70d4442e808d180209ac1d5808d1802301c60683ff008a0d4415780d3246246c4324864f0d021a1c3418685059245cc1388bed0ada074c91187270fda1dac1f685750c42120c8798599154509ae0468c0701a61a24343868517c6118c2258851151a43cc24192b882c7003c02c808d24622fc406991ac80b3003c918816300b23474677826b1a4a16dc6928cff0c9e1a1c34186371a46162468d862717ad05b65cf86b315f501660b1800f2462016435e412d83ae080a02cc00f02c604b4918805902da012c02b8681015614d20b6c39b08660d446838cab07320b1202cc00f02c604b40d892310bf246c434086870d061c640558483073605b437386510dc21b8c3fc87ed0e021c943b5925f079248c40b681b1009615d402c885d07da34d46998d390a22031c3178a86825b48c40468bf3025a47fc386416382c61bd4007416382c6))))) (q (q (q (ReplayFast.packedGroup 6 0x6400d83e3040a177c17b86350c12183425289b29a7f02bc0548047059e14c471d90890486434269ec04b008e34f469f8fed0466374269fc04b008e089c11e8de69a7b012c0238d3b9c7a4164112901a9a7308ac1128ffa9a6b17940ff8b7f060534ce2f285729a5f012c696c5430b1931563488c549a4b1b4c3b6840107d6001c02a4d2386e20d9a690c3a707ee0faa3bac7630ee9347e7e8822b1f99347605586a50c41346e22c8d19875a10f2687c1e32355342e1b990ec82cf14440b34d09835e037c0924d07894234161da865a88430f7c1f184c10841340e064805a9a0312bc3acc78b0eb133fe24085c3076a10fa67dc7010f4133e635a86b7161133d6025821b004202c2678c2d902b2450a677c60d0bf10bbe1df84b50f1a1e44379872d0ac219141774ced877e33ae29f855a99d30ef42d3855a99cf150c2b54b8f971e15aa5d4c53f175216e2672c2e102120c1a671c5ed0a8216e2670c3cd0055337e6ee903707f640e266cd021207616dc8224cd7866208548214cd58a7e33262ae8b8197021ef2662c06b00de33062f281ff054132d6306863499631e1c3c984d8995b03e462f4cab8a0619fa654cca91cee11247394ca9889611347c0430fa12a3de4187904a994b0eac8c84ca1804246aa428c5d510a132761e18c9b8d76326638984ac9927177434c4c598a3e118a61ec5d10b96175430f4c37987a30dc1a88c5899231bcc39d4c8f85a603dc1764c8985a60bb2643d05f04f23ada641cef902ee393263ecdd9047a40a263cc0a7220d3166035806d18b230da63bc27704e63b0a63acea104ea3ff2639c1f118e314fc2ae4c3d80de30f4638817702f23bf2638cc3d00d601bc72881751d2131be038868118db0e5c0074c698b4a1572633c5012289318e338914c98bf124c27684ae98bb0bb462dc72d0f21244e035801f00da244c0ad4c5998ae0c4c7708f3702f6399a62bc06b00da3e4c776817b1cf5315652b82a098a31c043a54c4f8de6156a625c1f117b930f6035806f00da39f47ca817b1ddd2146038806f10a130de035806d186e30f2623c44d096530de61b8f0102f23a4a622c7490e8530f661e8f96988700b402a92250ecd30fe0bd81751d0d30f6778817b1cfd30de0ba81771ca907960f281e70cb530ce32d81e72245309e23983ab07e2330421a4c238b020fba60fc0df02b9306e03484750e9d305612182292085303e0668285012130361b0816e97c30a0c11fc1d904cd08a61148e09045e40ca114c241045208fc6f64b27981a2c9c35886b316452c9e5f086b9164d303635a86af0d6e2c92604c04909c5301e29f8560980730ac058806d2245300622584491cad29463c587ce8c8329441f5431d8196397218ac3150c820c725fec02d089601fa5fcc511085d2fde0d780df02bd1efe01d87be97e703bc8b0415d808205725f8c1d304ee48825f7c089053d2fb623d857707d92fae074812897d30d841c74be786c2099a5f2c29317c703340484bdd8a7a1572372c6e50f652f6e29e918297af0f542654bad8baa1a625d4c55b174f1d543e74ba58bba18f20fdc54903f615b25d1c459171f0eb41ee4b818e5a0baa5bfc6570ae12df63d086f508a92d9616e9122962f1e243da855b0c8612b21abc37f06ad2bf60ff8306875f19542b583af07b92b0e24d84c695831b9c3944abb84c60daa55cc54900552aae2a4854700552aa61b88698954f042c1834aa381fa05fa54dc72504fd2a5e13185cc952b15142b64a9384c60d921acc2d506b11d36034806715211c663a6871915192a4629f85be951b125428c457f8afe1612543c2ff04092a1654381af15092a1e5438f3b036e3ee2543c1b5036206e479e4a85836606c47bc4a7ba3ba1da2538c04109ae1dec88e812494af198c32f82048713152c29c40a585520e6490980a5071129465bf805494733b7c2c08ed6945b03a40934a278bce1192511c6250aee17fa4fec20906ee082410182df0609271e05d8039089e02023efc5d70fbd07062a981c0937326e42378479217126e6866846d217526d61b783429367155432d49b18a3a1a624c1c067055e464a493c3770605248e14b83dc9227044428e81a091db1d843cf8512918718442fc48c188de1d3a45fc01f024d22ce016840d089e0154455d22500fd22562ec85d090cf18542fc485f8d4a14da42ec5450ad5215e2ea88518c12173a3fec04901611fee15891c88ff30d440d8815e8fef0de42f082a08fe3043c08a80e506051fb627f849b0e891fae1d383ea8fd3182c05847e78bbe1a623f2c0e102511f8614b83e08fb7120c3ed47df8a8a17423eed1ed03851f6e352861e8fb3113c03f47d1805208123e5c02907bd1f2688a82028f8b197434c47c38e62191a3dfc4ab02011ee60ed82008f6f146c34c47b18d5a1cd214ec3a707d90a6614e869505311ebe35283948f5b1c5c35d47ab869a0e3a1d8c6cb0c8d065e2ed829e832b06540cb8698852f0ec41d7865a852b0a5c14a47a383661d3a3cdc7410e69055e03181568f3302dc8ea450f818e143a3cbc0c115851e3e237848e8f0b148c455425b8566096a3bdc475237d1bae06c86ea8ef3018c9134777835249ca3b5c46d25451d9e03189b88ecb104c8904055807e01520afc06502bd0206031808084b3019c12c416180ca05820b3c06502cd0fb602283ec8863) (ReplayFast.packedGroup 6 0x150c2c44405880a38e2502c0d1059d265e891828322591d962028e3d0eca39024b9ca05165e03f44cb496f8192023a4b6c96d12e60f0c4b74f2f83b2080a796c54f00553c760ef82689e3703c48b0403d807a102c2ac83c69a6b17e41c9497986ea34d24b5c97912d607cc4b9497983de07c44bc4e67859217841674d3d84c60a6a0abc4ed09e62dd208ec3a708da113c01c89c702ae1b6c08e91c507d5206628f81a4870b01240238385103234f46cc83851e7934f602484011ccd105e24a84ac870b34f41c28047082e20240988ee11b79105e20b83849a7b0e1420b8819080234f2719c6070b1d38ae10085709c17018c0348eb09b430fec85a4d7f894a196a69fc1b709ae048a40ccee11031169e2d3840d081e430a40cc8191afe34fc7ed4d839b4221da6bfc819070a04f44044d7b82f635ea355c06703aa1aaa6bdc0b700fd35c628e8ac2903320641c24d6b8ad619542644819808e01246ca80a91ae2105e0978808870b0e1420b8047103235ac70e48198b3a20626b5ce29081638ba6a4c04b0b1916761ff8f80882f1674207840d082e430a462c2790101169e46290ae8b3b0e1420b804b209e08cc85944b18bba339a20bc38507f6100420390b4870b105c1f9801d0b3a0e141ee84c11f16011c1f9801d07ba13042584385870a105c1f9801d003235ac26085a707c2044417f856d0c9e35226b5cd6b0b3a3ccc0238d829ad71674023840107fe361a2cec0470b3a35fc796459d808e0fa420b83f30b39354e12890dc9813012432a84e48b3b13042ce44418f221cb41794385882e011c1c284c11af63c6c2008f1c870b011c1c2841707e630242208f1c981330241f98047080235ec02383850b3930260238385082e0fcc78d8441803a35241ee4417888210146a980470a4630240248e2b1ad63652202c405082d354e02384051aa535ae26888a89aa738e472080471c720ff471e4d4989823cdc2d3c4c10b4d32c6719844d1ad5231620a90b28b4f00741f085e307b9167600e8cb08883354c2d384411f0e0c4446a8047118a167440cce2507ea38f2220c5a708821016200840708091106220831111aa011c6a488a909de2062220c31111aa227c27a80470882206671c8e4088830c4446a889f09ea169c2208d5307e6007440c8cb187c20f742f18f369033101c1fd90b68b4f0c4446a80470b4e206444f84f5196238ac858840f218d32c61888cb090333e1c40c4da18d6e235240ccd530622011c7058809008e3b846dd8877069606fc08588188b4f0c4446a8d531e5e169c18888d5008e227c27a8da1118b0fcc93e45a789820f6c46285a7218e0c447c288d49e5f0fcc00e83dd09823cbc7c2c4ef1a9222a2797c3f3003a0f7426080471b4338ac20bc417082610548634417a17e105c8614d7f9b4235fa6a9cf851e5e0c4446a859d8b3a169c6a94f859f0a3e2e2008f33880e3cca7c3c05310113e1602384b18962360a7c0c3f91c413cee2a1856c9d0f3a1c6f64f37803204440878d4f8cc6353a3ccc0650f31101620290ce9d871cdc1794e979d863e6c0bc8e969d8705ec0ba8e829b4310547974d71839a36ea6adc5e70116119a69ecee11e6d32c61f9850c983f06bc60f4441815e011c34085350881211e0f992088e2f1c5c6b98d5502ee35c238bc7171ab605e46d0471782f605d46ac46bb8bbe175421f4311a28a34f440483110a06140444580a9039a3cec79b8f3d026a04bc25886bb008e382c1ff8e0e8d770064087865d0152012c023801d06860bfc35d82b71c5e37b46ea83f50442389470483dd1d860b3a35dc04b008e0ffc6e682271bc512c60238d8707fe35fa188cf8506223e040548809039a4514273804710821aec445813d0a0a107c44f83b7115219c42498cb109611aee02580491e8a08cc79f43119f0220248a284e7008e3e1444588a90a0a107c44f83b70926210402480471b3a36540258d8b0af602bc6cd85370ce2211c26c858d0b1e1c5c29d86a50d760c446c84f859012210408f88a89f0302a440481cd1a7a3cec4548f3d023e210279ec049008e36741ff8d949e77012420a84011f0e04cc7ee4f37808e37041ff8dba9e03014c2d083e71c5d3bf639c82ea9a7f10547ee48b1888e0f8a452c5dd0ad5046e29e855a8233046c08c9190908f211c45288b10926047c69f4ef188020ffc7214eef81f612d2749c7b105d52e065c08bdc9a93012424d84e09193210410a88c89a7b451469e8e931a91049610b918702493b9e6cc812f1b053a4e05785349a933a4c40480471dc2352471d4ec38bbe353a6a4cec302663522761c0491f1e3e14203888a9d27202469e8503015e14dc749839510823b0c02480471b360c4c70b4ec39d26012476182331f1d3b8605481cc9d8702a409981cd1a913a4e054804b0092011c6f58f5f026607347e54e878442382273bc73705d939ce099813d1dcd3606306858e9a7b34f46c04e67880e3e2a6c0c8090096011c44580531c5238f46c08de69ba308b46e34d818af616ac6a9c8c91a5e23126a8c36f0d31353e1bb90ec9a7b19f42828d3c9a9b36cc1168db49a9708cc1218fc69a93012c0238fcb1b7e08cc7f14d4585060b226a1cf171af208cc7864d4198b6482a69ec121008e34f420f4d3f89b244fc2564d3d8cba02a469e8d3f1a82177431e834303fe0b226a0c681003a)) (q (ReplayFast.packedGroup 6 0x109485a8a711f1631a454887d50e623fdc3588ab7173e0d644d74ff7956626ac5cd835982b20d626bdcff70b7b16f454d8d7b18a916f62de90b3152942d650b86b1143542ce6bd8a1f943e1ae435b8bc6943f2c2c35a8b088b7b093c50f90950b792f7e8f086b317bd16f664a85bd120f241c858c6b7215f1abc586490796161acc5e545bd86e21a1421287c508ae241c2de86b3173e26bc24a80fd228a139c257878d0e022a442df8d4b0a7615aa2decaf109262c344c48afb0b7a03f42578ba789ce4512483c11503962e9c2738503215e1acc4838b45135e257c0df8f031e0a0fd478350af961a2bec5118495095e16f63c687870e021e742de869d0a2542561b88685015e230c2e989b706ba0ecc1da83ad0cb6300c347808908cd287e84a8d3891e3287c35b88f0943f287c35989fea12b35ec844ca1920eb1adc4fd505f804a09ba827c027022102be00e80aea06319542c45029894200aa7ffc34b196d02be05789b69ff70ed44db4ff79f0a18d27f6c7130f7534d67c28d350c4d3e162408f849fc733ec28c4fcb876a3e5e1d6856a9f1709bc0f381d90ad93e161378029136d3c76074816a94a329442574ec59a0e26da754c52507ce432a20ed1070839241e07e80fb120d3a961d980271d47049c2724d7b8cba17e424089b707660ed46bd4e9f80560b9474ec4a30cb52e9e26f86590a4e0e5469147658a7e2e9c6764405880a1d92741c495151a45242564e0b8a4a2e12703d107083d35ee342865b06ba174a6adc4810c711d9e5598767155d352e58186b3176d2e9e5d385be9a7b1acc5bb4a959a7a1ae454a4d3d961a1ac45844d3994361acc4fd4d2594fa347e35c8ab299af27ec662c6b9142d325690c8b06991b2c1c35c8bc099170c846444c81864e322263fc3d7083d31de3b087ce98eb2adc637c6b314f931a65db86b1176531565ba86b715d5308e5a186b71599305635b8b0695372ddc3598aea952b2f243598b0894e32f143588bc0944703ec07e88fe94030794137498396ea1abc5bb48f591b61abc46a48f18d5e2802470c04d1829234e0d88982919f1a3462a48c781823492462cd4b1a3d22ce63b8c749143167c66b426b817a09aa44ec1b714e1226e23d8a228a1f11c428748618bb634f201bc037118920ce1178d388d57010c355459d880e16720b3c1b302cd20b623d8c228fb302ec3ec482b8bbe18f2413c0bb11651e3e062878e8f0b045c3c2477b808a1dea375c13d0dd51de6016877883c3078410d481f806a35ea3e9c51f1ab51d9e2c98bdc8e97177454a470d816a1d9a314c06500d232346458067190248c463f9291192a193c314465185ba3e12229c37519890cf62e2865084ff1a14637427d8bc2177c13e80ab012109f62ea85df1601066e0cd88330b6a0cf20cdc27d10660194034806300ce09fc19e882b08a63b6c75d8e85104e1c34416819b0e961cbc43083611da21a842e988f48e1b018c03380691d76207c2f2828911c23a943a687d30e1a11542ac8edc904f20ac229806300d217842ee8833104e082475248278bba1784413445384fa114c469488d875a1322229c88d1056018c033883304fa114c2ee8209104e3a7a446c83304fa114c4158f1d0bba207c223806304d200a40ec81e7087e12044138ea31d5218a474e482b906609f441588d3067a223403180670bba208c44d88c6911b207c349868d0d0e01a403180670bca178414a828b11c23fdc3a687d30e1a11542ac9074905720cc13e881f088e20ac0558b009057207c22384530121209e0f981ef104d1cbe032806706b109fe419827d08a6234c2ee872f04fe0824034806700c63aec40f844717ca019c0348ff700c63aec40f8453088e418441580c9046a37e2415c06300ce01a40488eba84ff1cbc13e845300d2018c78e827f04d2076441580cd1dba382c1138ea4905701a4031889d019220aa13fc83304fa114c78e872f11a61774446827f0412228213fc06300d23c7470586331dba3b7c134857903ce09fa450c06300d222767528e0b04423b12446c81f088e0242415c069105622346e7822b1ffd223611082251c0d20ae7f59031046a3792397c833103e111c395c47f160118ae7458e831cf618a62c0827f8b22232a0cdc06300ce066c0f7827e88a71784469427d906609f419ec81f0d2601a40318067119e176c2eb8823118e07dc13f872b0e521cbc39c879d0e1a11541db83bd0786228422984c5099218a407a88d710160cf4179445380ca01a42488519117909f6034806704fa16f467185bf0bd6232c29d858884fb207c13e84530f9e1d54463853f18d118a6463888d0786141445044538bca208a13ec06900c6019c22985bd0faa1f4c392870d1f1609f2229c06300ce114c315827c88a701a4031872f0e1a18a4229481f903e17742f1889d0d7221aa40fc8c700c6019c4158f97103e177c2ec88f1105a226e3a681f715361f5240fcf9700c6019c44e881f0baa07dc44d827f15821d327cbc5e10bce2272415cf971056176c2f38fcb11353e5e033806303ee09fc39486e70e9a1ae47cb482b903e17644158fcb8e9a14fc3e7875518d13e6e07d8c5e98d307cc6344f97910217644354f8b8c62114a7c3c4ff09893e161b78364989716646254f818f6a1c7279ec5450bae15b279bc2dd06de0d9a799c3c3180d38e620085a6965f) (ReplayFast.packedGroup 6 0x45928c3c4830a612bde34283730a3a3aa4649915b098a132407a8107141a439c1918c8d143e439c2e985f90a024574169837b02520bb439a874122f62bdc8b2517b9712318c4ad515b8d0a0dcc28e8c9305d2127424f849b191a287c506915d088604a4873916516120c848ad51658d7224c457d8adf159a2bc42148487023e3e228adc49f093604a45ad8b9b1712256c214811f06863dba873ca6721b31ae451d50cf868619fa63bc54118ed431e29884830df50cf61b2833d0cb5324e32f8c929efb197c34282e30a92196a754c51d06e6197c34286990bba2a525c2c5dd0f892aa625c914494e3054c8724a1b8ad645ec2b94a13893614042624a0d8cbe178c685488da3f2107a26fc3ad08850ed624d84de84fb1d6c3cf40af815e0ed458088c3192902be057827c8ebb1784554469d9f9610fa1dac27d015e2c0424083b50b071a4c31a43b584fa1d740578443004e2c041d984df076a04a4240858919020eb44618425098a141444685830a7e132407a8a0d21ce3aa43cf87cf0b72433c34e8b9721b22e12506cb5f177e2e345a2895f14d60f9c1de811f1ef922365db8b3b17062ebc5388b94815f02bc33085df0a36342c86389b70052009c1d9888c8b07286c5018a130b062832863caa9218d44fe35990cf1609137e28084dea1cf298c52c858314911d763ae90e694a34594585475da1121d7413e85df0cc2146c5548ea5084a2ed42ef8b0b13d629a40fb8a50a24314945c5475d8eba4222664c26922451d76873827d0a36177c3ae853f0cc2241c6778aa90d6e2c144e88a3b0b2a07dc169832719911d763ae90e79602230c483475d84fa19842ef851b15521d7285bc65706c91d767528ed48b0719a429f85f5219e0f9c2cb87cf0eba160a715d0e70cf12b0659e8cef16890d665e590cf177909f613e8b711582177c1ac8e2b216d436e7c08246a16f0d6413e90b719de2a6a85bc425216e17ac5b785410b721f3c3aa9016a16f17e454d435986b22b0280bcb6d1896276a640c5dd0c692b0658088c304fa2a6a528d1a5158125ae2f582b90c7109f613e896b1d4a0d6480b496b94a209f46778685216e197446189b716020ecc1da85df06b2342c32d82d1142a2ec4583896b0e762ee464089e69d270b4c74950b794a235ea64ccc9919d542561df8ced193332643dd50718bc218d2752c5dd1c55294652885dd04fa230c84a8e2a95ef12045804a5184fa33bc342842520e20d64528865d118617e44db85eb07660ed432d82d11d4a461c57b853f0b721f3c39c81f3216b43ac175496ba16a25ac8cd50b581fa0cd41764af794c22ebc5ca8b830ce2150424a919294a309f452888c31d4a26da528d08904fa41c41ac8cef015e109489089b70bf20eb42f590db216e26b407e90b514a22bdc58c50b7a16e42fa890c5df218d436e2ef83731a161934601851f22b50d662ef8358a0e309f480bc8c31601404635b84eb15e13fde5da8ed58d6e2c0a69cc6f50e023ccc89f845484fb09f464a4a098d861dba13ecd390bbe110c1da8b01090216242f0802904d2177410383ad04fa10947fb8a090d66352c58289d115be17d40fb83c3202d28268d687b3142226ec504912107863ccc83882771da93fde2ef8443076a2c0424085890bc200a42ee8207075a286c6a585df0bc227b40fb8b5f177e0f0c80890170aee405269cc9070cba34e486d8ff71a171a1468551ad8dce46b28a9c153049e448a84ac35916012c5e1e18b169a7332548d78d391c5738ac86389b69a7346bc69c80fd084a454c35990951a95454e8d78d39084a03f46a589ed22a62c328d7c35921b7436c58051ada19e284a8d4c0f71289469e72c84d71cc1469664890f6a34312042fc519f8d6e27428cec24f1521317662e84b4a0bf417c3dd4c818de6312a57bc2d301fa150433785b90f9e1ce43b08c8109262bda528ca45147e28dc2a0849309d629428c4c5412311466e87b897ca32f19bc16987b11915464e63b85b894a329442dc519185a6462633786aca30f33bc2fc85eb084a26ec5088a130a7e16e43e787551895460e199890c95732ae42b6517d85a60baa8bdc657225945c62849144a2db1acc4d7516594d243cc4f54ac18a7e301c1db84670c6a18f403985eb057216e45608280a12b27440fb890722ca14fc84a5165a1d60bca8a9c1f70a7e0cd41799095a12a1cea8a6cc5d1f3545263c886fd02a1450e08f87910dfa053289fc277152144de0df8910a243286c2fa8a12a2330c8c17550f785a60c8417550f385a60c840fb82eaa12b1c0484a50ed8e0217ac2dc50eb863e19f2871c0d10591425684a85b8a1bb0b4c19382ea9a0b0ecc68250db890218d2715c0291c55431e05590c6a19f15042fa85b8a19b124425750c78592356a715c3b5075a38aa85fc6b7131142e664882f0a16b03f45de8a690a820c8485a8c88a16f03f435b8a3b160a32042a090b58e761c04859c5b90bd617e284ac5eb0c69417e38984b49fef26bc35989889d531ce41918c889af730545e14bef878644c21acc359015e0dc431a807109024a5c5f780b095531a145544d358d02196a634c1bf12a929c62fa8ea8911b01c4015810d11191cc60b580ab0b7b009c4db435986b2147c1bc808b0b7a417c8b08111034516f62de851f06f21a1434c865d120d16f684a90b286b316f469a8d7b049e))) (q (q (ReplayFast.packedGroup 6 0x11fc298517b890234144db515399f616e289fc51f08be021c7034ceb80521292655c4a705ba19741b981210ac932562598fed19d530260fb917c97bf454c1ac4b278a7e0b741b98b270a3a042c183842703d2054c1ac916f0f6615841db83bd099219542cc858d15a12c9e2d58ac6939f14fc16e83730a3a042c183842703d2054c2ae83590f65260e21483c3082e3a0c3c681530e02467489148f58a3a042c26588cd852e0f7a3dcc34319551b9e0f889ce8acb1a146649123004a159233bc63d2252107a2b2c029094a07921acc79d0dce471a0d1c3c3082e3fb42b140a986e61a140548a0d0aca1ee40d18bdf05ba45ec466815302d22c9c47a86771812260c64a86af16ba0d645a14c9596be0d645a24c09973e1abc5ce48cda376287a3dcc565141a02a464a8a9b02da12548c18429119a1ee40a990e50f421c046048ba71d05302654a83b7236212c489f47b99812159454a85dd06e646e43dc4c09919a159450680a9181245c2466c565152a23348f0518395be1acc5af48cda3b219da2b2c3730aca068c16e8685143e324c8dd818b11770d24182489f96ba1adc56f45658aca02a457586b916e6283444f91cf23c115962b291e0912f2bc435c8b888acb159450680a906e60b748bd91bf239e46ec44b88bb119a054c8c151bf85ba32348f191e516820eec21491452386139c0a98e828acb19f42b28342a29b24c4697c6b912b5234646886b910ed159605481210aca4514506837305ba45ec66481531a5e473c44b88bb23062332697c37305ba33240a9917b09ce283464691e323ca10a48df8e830d260edc697914ca3cb2d6c35c8adea37f1254646837305ba33240a984e7141a46fc214879f1d061e2c1db84af01ea47940d281cd019e107a8f2c0910192107a8f1cafb0d722e6a2b2c0290ac92d0656686b91681317607d8c5c9937124c64d51e1868619f219ec685067913a62748b3509da24fa8efc0ab0a6d473e1b982dd237605a48bd86850cee473a8c1d1bf0f421c0421485dd228a139c74183b70ad614ec8c185b923b60c428ddc5dd2375476e2f585230bf135262508d348cef0dcc16e917b2306177433b88a50ada05a491644f58942196a1acc429077646fc74187a109ea13ac3808d4906b1474e8c287689a93150c32f8d490cb612848ed44e989d213dc4a44c0986e60b7405491c302d245ec60491d323b6476600d91d8a3b70f74878856ea3a712848e951d984d247561ca8650a3a7197c3428c090cb5473e32f8b850bba062c1d783070cb6151c87851cda0a245e46f6511985a607bc88c51cb8a460dec2e951c78852439428b86430de9470e8dc8cc9225a00a41ee856ea38333842b5514da30615aa8a0c5dd1902188405582c90c7943561ca8366a16703ec8a647b98f7215b2752c1d70b19286e23f843e8347068c84446f58a4642ca0d1c1a3064f2e7435b8afa8347283419381a314d20b4c4f588d511b202a41b98a1f22b619dc0a986f5238119de2ee91bb14360b8c1728ce08347068c33b86751af6283435b8a1f15be3a9421483452141068e6bd8a0d2282125435b8373143e28ec19d8adf0bba0b4c332842921aa0edc0d151898c2218d28a0c6b701522baa86aca1b0ad6054c29d914121c91c9e0e980150e4e488277ec5430add31de2ee8f3a88a317742b94327a112470c50680a9064e29a45ae8b43234a2e745e182d3077631dc2289117082d1bd63cf81ef1df911465ae84290f1a1e1c37a879d08a2144c86a8523178e33bc8c48bbc98ef2d742148bcb0cd61ac45e385dd18ee3cec1d78f7d040131de5de8c7706b10c9e35b8afb0d6e2b7c51d82d3064e27cc35b8d7b0852068c22ac3bb1599068e1b984171d061e343c881530dea1cb48dc845505da0bac03980f503d2068c349856ca38702a462a51c196ba46945ce90e51785067e0cf81a3019602428dfc49521c946f601483dca37746e4896856ca3632d7c1dd8b44a30715242a391b0a22f445c4ae49f389ea0d0627c893e865b0d04196918286830d044f9511789ee2d0a604c16900da15242a39117181246c28dcc6570a9233228d2cb9d092a2dd248ac4b316e924364508b04921720d4485890d065a24528d0c06b00e2118a2b2c025094a3df2277d19b06c913ae27784eb0ac913be5b38b7509de2cb2275c4eb09ea2cd28bdc06d0042332241ac33b22b515965a184e9171502a61b9851d01520f6c1e9856505ba042c8c9830703fa469477091b0906320d441891b0815314741b98a0d0152159628e868506e6324c2b28cd69d532c0457bc47f234102a616e810b0992464c183849d093e43c40548ee115ed302629a8c089a5f011c20f442786e6109a166c0cd05992bde04881a48acb2bdc1e9868506e614747548c930cbe45ec34c8565228a2aa432d84c10a023df41729193222e46c42988d2f0bf146de1b3836900de466a8d9c06d00de0da2697cd2f0c35244e05381cd122546c61b9919b005646be0b48cc8a35b02ac29851a586e6464c0d2819f012205a4054802aa3370b8c172802aa32701b403581a2a2f70dcc342851d1926287a213c19f084e068a8b2c2c31489456e534832116152bde34283730a3a324c57b832321cd2bde57b851d22b6131426480f506e63aa4083923f141a1a146498c8d143e439c280915d05a60bb439a8741218e0dec8bd853108fe) (ReplayFast.packedGroup 6 0x19d464a855b01ea1ecc183879d14e244b22b2c04f18a914660278bc30a7e2dd48d289eb14d2159450c81f714a20b4c39d87350d5a1bcc3378f33143e2ef428c8b5c8acb013c5e1853f16ea2e744f583730cc6287c18c889f08520f0c2b28153151a1e7c3d087551a71159616e91a51786448c896824f060e16fc07a87cf0f16245228cc5df196910b6534920714a10d663da878918e247cc25743198bbe342a140c349090909f63358671171908467f68f32809f08448ff804f01522c0c35c8bb30422048459d868506e647d45aa8b6d07760f945d88b950852352c75489e512aa0afc029908121c6387a108c04f0152352c58186b9176608448ae8b3b17061a141b991f516aa29844f28bb112aa47e408f82bf00a62e5475484291ed2438c6cb4211809e02a45c18b0314c22db41088a1106420b4c8598954842302a40278d4b06e648341bd868516061ae45d991f516aa2ec45ca84291d522e0c5b684930cba29844f282dd0aca25548fc8ba702a60cac08f82bf06b23da43ab8787059203441d184af027a365a028c60d0b11013e8f0804f06e60b7410886b300a21a9c13e8bc512be2a6c915812109ee2d1213ec0510d4e084402780a906e609f44f38b7116b225645cc812103e22cfc27b85ab034509f616e812107ca09f44f189d913b6242421689d684fb3aa4140827d14b90a061408945128224fc21485ab19da1d945ef87b285030c64140442d89ee260a18cc42903e20afc18c8b2d07863ccc80987b3225a054c1ac4319877a014c84091291c3d0a065a68b29092a10b213ec951142e2cdc19581f1057e301c2d580531f010146108805124022fac13e89e7170e2564532811f057e457459f85ab050109f61b982dd00a2042c18381e9009e02a4342865d0a3a1a642f4920102a60844359827d16be2e345cf89ed0a6610a424b85190f3e1d546038c4b077a4574560427d86e60b74028810b009e02a4342865d0a3a1a642f4830724022fac0a982110d6648348ae916f11ea139c323875b0e5209f45a78b3506322dea394c37305ba042c183916f22ba278c39489d88eb70dcc16e810b060e45bc8ae8a5d149a1ca690889ce8c8f250449f8951063316ac4e7427d8ce214fc08f8319092e09f4394852321ca10a42fc90ed0f410c6659b82bf24220a060298f6b22523672028c211009e014490c89e716e22d645c38959174e0f0c2498a65095a0cac338811f03e21e343c386f30e8248342b0837b0c8a0c62028c2110d660b74027837300a2257c5c68a9b09da48aa028c37305ba013c4ee864704221974754920d0aca47e41bd815305022e9c0288495130625045a78a4d0e5319c408f827d0a4633bc10e8b570b3208547b0427d84fa1452028cb7b16a6124c1e1805085032d344a28b6b16ce294c214835903e20ca415f811f0f661ca43ab8f6f05020e8c7a78f69180e113c17f91291ce63662323c2110d720b740278373191a47944ad889716e6489c8f1421185ba013c1b98b0715be08443538afb15d62e9c4c142119262013c56f8b0715e20844900815314762bec338811f092e4394593879f161a1d6c2928ba709b108460278b0705ba0dcc912404f86e61a1428f91ef191a439c0278cd704221ae44f481f721ee451439d86f3180e191c633850316e60efc5a046478d0a0dcc28f91ef009e084435c89e9191a14fc3d842118d0a0dcc28f91ef009e32344e88b090422319c91891e3092a191a108c68506e6147c8f7804f19ae27440fb90e7191a2bc41088aeb242a488a323c9310f7248b4566421185a614fc24986710c8e1cb485a404f8d0a0dcc28f91ef21ce013c35c89e912b608443538bd7112e47e45a0811f05960afc2d58f6a84231a141b9851f23de013c8f186b912b632345b98495042204845a0842d877e13dc8e7442b8f7a1c8486b4211809e1ae434283730a3e47bc5b991e3092a256c4f48a9505ba323444b84ed236245c489f83b700a307c42568fed180d013e34283730a3e47bc4e8804f15d61a9c8fc82cb241d013e34283730a3e47bc8f18931161221e443a89d105ba46bc8738c8d0a7e125491682c105962b340f885a5065e32ac2ae81530f661ef4093879d0e421464123824d085a10ac1068211009e014408c8f6aa4632bac5058a5303ee47ac2d18121165948b62d183bf09ee3262915cb9f16be260c5bb51af86e600948d749dd93c627644ee89daa44b489457549dd93ba2424913c4ed13054896578920309da24c250bcb53077a2cda3d8ca671736285c5c481f705a6125c33887b121ed488e29f8a3b15f62bc458489fb159a125c33881f705a6168c35687b318e1485628290cea42316642d58ac1167a1ebc2c74b27894e2bec56f89cf22ba2c9a907ca3b15e22c2449885a505824762906d0c70ba5481e338920585a61ec2901cafb13062b7a900c51d0216109a176c0fb05d91d8616986710ec147fe28e849b0a02131c08391fb824e1382561c501158547e65f58129004a0b9466451f58a3e47ba8f9c0f503d20c1a8f8c3b70ac147be2ef87c4a3db14fc2dd4c338d0a30cc66451eba1ee324463851e783ee33527c0cf810499476608f8f6aa39f16ac64c51c785863f428e1c7370df12f5e28f850502162f5a8dfc5410cde17b42c2c2150b0946ee37d91b98906174a8d8c65d236109f613e84d8a36345ec8cec5f92307)) (q (ReplayFast.packedGroup 6 0x4cc77450d383ca099a6ffc02d00a935e616c8354915322a46ff8d7896a3019c0328e7c949f250c5a8811f149d434601383de8db31b6436e50c98bca15aa862c0c5038542e64be8215134d40160ef91aa9ebf2c344d781bf12bd3b961fe84888bff15dc1f88a090bfd222e2eb888a9dc71a5431e4e7781f639da770c46b09151e6e3cd90f69b070dbc1834d21a29212d246dc47f0879078e0f1821a91ab11e469048d188da134c69048c988e60eac1f541e7a2fe099c0f3853884d706b413543f7874e0fdc25583c4915304f40998ee4911715142e648778c121732420c54b152d202689d817c8933035c24c84d886cf0dcc1b343858b8e10fa186c3d911490c2e186830b1ebd0c46098812f1b81012e0df8f3e809323446c188d5200a0e14445812111520c442918049008e210443b867d23c23b84404811f00962324677839511b60e047bd82331b21012e0258049008e362c7b08f3f047a04f47a382ff1dc542de16c837d062d42d63da87cd17ba47b40f4824f0535360e3398d82a103047c7b0505b8cc2196c25d830695270dc4549501d84c61942802d00510ed404e54b8263216d2a5e2ed8a96a00b0ca44204f978bba0f6467348c788da231a3bbc12f0eed307e2ea8c1e9043022c4104f858d02324a430c5c71f0902e61b88860806f02e401b41fb8bca07ea5c3c36f170d0476020811c8233010408c4461808246d2052c1ab0149117e230869308bd1dde0d48b528c8310340198054800b04cc463840122361ddc00880050c813e06897810e9edf06fc2574f698f6a158a7a7c5dd19693d0e07e920a9e670dd434c47098c2202c2257c49501f212bc38491589e5b188431a4ea38156187271fd0d3218a101c71f4e9380da01ac05387b09c8303240484e2b8a8e0f4c2b54b4f969e15ca6ffc13d025e363a48bc37f122d356e0d281a101c6044269cd121173933ee0158169236d33a680e8e41044a416a66bc26f054132ae128827a992b10a485047f58e5a1fd433c449d87a612742644c1f8c0e1732603c06d00de448a5bdc07116f52f7e05382c897af2e0c34c4b9f92560b225ccc5dd0ad91f6601c87d8972307641364b8785ba0c125c1d21d03412dee1d6802a96b308545b74b5381ae048a5a7c3dd0a8e15b24f1c0cd13c509662db8258964f2afc0074ac9876610f2537c37714dd2b0626b8c1e944f15142ee85d103b2289a538cd5b160129be87889e7020a0c12510c37f14412996017805490671774513826c906320c46e488331fcd29760f7920881db03b432d4a51a1923bc48684a4d8ada195c1814a2784ce1742512c56d0cae151c2a48307142f04140154a0d8a8a174491b856c93ff0d2418149e785be0b8401549cf86ee0f4c4e749e38c7224ae0558620906324ac41849dda0fe3864115904c86830d0459649cf821624ea4c1c3490611259e88b8b749277339418382df005524b6256841709262dea495c2350442377248ac10b0611242e707907b0456410a47ac08b18b1227e1bf83811449225e1be892a906b25442928948906340ac4198dfe84830904194833f12390906522832f127508a61148245048208c46ed40e581ca039c32d48258bb61a0c34c475b8eb640ac1198dfe9043147c51347b985aa0b4c51447b1839a056a3d0c21522651d9610a8bbc8eb708b41218ddc8d8f0cb4323433b941a15142ed82630b9a17442408f9708790cb619d832c885b19c424b84290a4a1b1c2164675959228c408f892c8bd329bc5c8811f12cd02a629e80a88b7f14fc2dc442d8a4a10b228cc7ef0cf1131616991e6885b125c89a42ef81f60bba054c671240a43ca027c42d0152013c7fb442d809e35ec2df82e505c60b4432c85190a3a10b42f484e7098e131407a83b70cea1d6c4108825121200ac27d83cb13ad19d628c85bf0cb214742f484e7098a10b416e82e3122220c427d83cb140517a621686b70cea146429f85bf05ba0b9432682d10cb2013c41a8a1f13a22bec18c81f7113e0bac2f484290e761bd4379834719d2427c27f8c22885b013c5ce85bf05ba28644f581f705ca0b8c32686590152456c50f842d06322d7437a83470852081c802475b83ee42e460346f58e563a8a28bc5b919f6145a33ac5bf05ba1bd22dfc04f1af6146433a851d0cc2013c1b9853f0eb61adc4838a1f13a22bec18c81f7113e10a42f4849b186620d42df45e98d6e2bec57884970bd11d6e29f85190cea1474330804f06e627ac0fb8b9d120e287c18c8b5d085210b424d8c3322b616fe0a985be885b2e7429f8b8b092e10b23abc65b0e5315347964675809e35ec28c8729009e1d5c844867509ce14fc28e86610d6e0dcc0858307098e07a4248855d0f661e741b9912d02a6013c50f8afb0632439444f47578a7e1464394804f21120dcc085830703d20c1418f86b7147619942d48e2b0ab90f3e1e784c88e53013c3948a188eab00a41014729809e0dcc28c810b117516fe394879f0f9e16fa394c7550e720bcc17580f50c8a47c426446f5809e4222335c11f1e85191e41a890b067e27fa2dfc6f50a2d14660278519120d15961e1905f1e65146628c80a91daa1464054804f1769146628c919f0b7e159428c804f1af61adc844853f15f607dc24a85e9947620d43328e928b7f159428c82dd0cc6013c1b98d7b143e1adc29f831915f6227c90184950786) (q (ReplayFast.packedGroup 6 0x239c2f783811c3509568f880ad165e094c2ee861c80ef15ec03b42538a8616348b78f3a843f2e9430d415f86e20a7a03acc7900e905566e88dc280eb01d46ca815f00ee15ec47786b310fd01de010821b015a01bc0368dd91b4601dc310821f0cae0e546ef836d01bf0d44427883d070221a203bc021043601c46f2847300d6357c0368da300de376402281551bde15dc47385cf0bb617644148899072a037c03d807711a6377a0afc021043601c4037869b02be094c6ec8de502aa37bc23983ab0aee0ac430288df11ce1f5c42b91c511d2168c1f642538d3601c400f806f0af6237c4758849228a094c26681290b56203408f8d8d1b2e367c1568473075616dc3028a0917d9094e2bd88df00e2008c03788b50242140444883e107f2168c6fa8e1f1c4e0ab423983ab0b6e17fa0afc15f0af6237c4758253116a048412a42538af62124038806b003e133409485ab101a047c6ab8d9708e60eac1f691c50f0216946cc80bb0896122a0afc0210436007c0af88eb1092451412988b50252362c08f880c84ab16ac448425380460484280889107c20fe46f040df80da368c00f80df024e362a0afc0210436057c45f8d8a82bf008410d869b015a094c6f586a502be1334298415f80de37640368da31bbe0d4415781af01be01c46f2847300d6357c02280a700c209541f988c90ed247148d191c902be02dc0b981c71b650956011888f0b2e100c1fc88e5115e37a46f0850107c1094e0368da3035e01c46f283ab08e6008c26b85110a5a1ea43d391c5190a0fac21783f307f2111c1ef8de0843f02b4038806f187905566ec85b71bdd01d603a88110729046626083e080eb20442ba8d9500e201ac030806f00da236445f811900f22a1403a8d571b1a366c6cb82af08f20eac6cc804501761dca03ac67d117e04642ba806b003e01bc03680751ada36bc6fd8351055e05543b491d723462fc45fb8dd302e605e48898d8482ab01c471a83ab08e601b46d7806b1ada0114053802307e20fb426983f307f238fc71183df07c2111c2608d85006a07343cc8dbe80eb15d4038802300de01b423c84d700ea36ac6fc8351055e05541f883ef074e0fcc70f83e1076a22b20aac06d00e236ac0378df900d635a43b491d723462fc45fb8dcf02e6439410f40758aea01ac036877b0ed2468c0aa80751ab20d4406f816682ab1dec3b686c12236135c23c81b500de01b46d280df0a2234240aa83830a5901d62ba877b238a11e40da804500c201b41578075239202ec6d641198aea01c4035806100de01b46b28e151b4e37cc03c8d9100ea385a03cc0ad0a6901d60d780df075611cc26b8511113a1dec61387690eda468c642911b02ce0584217812304a6095403a8079023120464da867b102220dc479483980de01b41b88368906f19f41748342902319ec053806d11e620dc79b82cf1022238c43e884510b60b0c1be8e009023007c09385a50b562214425881110c6224c1be81211b22047c45b4837906e169441c48f391e623924dac9b50cfa23625b2c06f00da0dbc5b2415580de01b46d28d8d1bf61dec0aa8166936b32842c68657071e26d460348f38b4a23ca6fbd1ab0b1d37c66b08dc504f237c26cacd95240936a68d5858c9b2b00848d5858d0cae00848d58de300da36a40378df7003e089c6e6820306d6049c1c78d951c260d449555205a40a1664010821b1bc608544224e319c6215e46f1520591d6237c00f85ab1122048409488b5101a365408f88489573178c55c52038d2e1a541eb84670ae6454441547758eea20aa173c029004e0b9a900c5e30ad547fe2f087c48ec3125c21487610f9e16e28fcc545004e098c54b87df23e7120421e51f180de01c43ef40b984c60dc405c90e9854203340474d3784ca12124ddcc0b1a8e100469b46cb942207c44dd464583e607bc4f242eb8c8a0baa0a2c6cb0f8d050e8748143027e051432e86630696327c8848bf4a1d3456c32e895c9fc70d2c68b4b33a35e255a503cb2d01fa26523afd1990ebd267622c83e28c83030432048c38cba19843318b33140e03f44ce452f8a5e230a1fbc03b07ed20d641a895e8a2f145c21490e90c863f8a28bc4290a2d09961318265040516163378584a3cb17548f1c6090c691a7657b869c867b0d8c293833ca39f184c2e651b98cc20de44d851b583e60c8c1698cd4a3630ecc4db51afa29a0146028864b0caa18343408d0f0b1d469601491aaa2b71adc498514985be0c0a89fc5e503fe3cea89ac5e50ad944ce2418baaa25f184c2fc5127890611fc1c451218c26162a58ac21505b20c5a53fc9d5162a094453f4e87a22e3a1c6ea5117a22e08ac1129000a22f3fbc11a903298ff08dc1108dec8eeb44a463f43a9875210c43ba83c6964f2c9c1d6800ea1e70e0c16c8352983f152c60f50b78bc615ca264c51d09913e1e24d8f869f33181c1c44efb82f605d473d4ef5a11e15ec81a4b1b963629fc1c18a3e9ddb18648dc861a9d2b19bc10a90b6906308a441844cb8a36132a740c3bd0ab52f665ec817902ea3a525ecce8102f63e625eacbd51cb12f3e5e78e4e97ab3c140bb8ef4979f3bb40bb8efa8b5b16b45e74a1d83de07c450e45ad8b3e16a42d68bcc979f2f645ea859b179d2f662cc85a517b143b665080b09d6708ac75950e780620152872c2ff224d438e23f8d189dd3) (ReplayFast.packedGroup 6 0x1b7c098848b18ca11a43fe420f8cba198c1a586c71a21058632e866306961b1c612414186961b1c68641138cba198c1a586c7196d00763bc83a5051e0864026883b0cc2198c1638623197e10048388cd1003a107c089883d0cbe198433188c30b5225ca089c28f197e188c163883b04320e943bc907119a2007465e83a7006610042368285196601ac01f864d02e6060c0c88c7b06d6310406c814111a61b3c65c86ab072632bc30892b8803b1004236828f050a32cc033806b0cbe19843e98cc30756044c1cd83e3011e00740b98183032244cc63d8c41199a036401785110366083c38181608227198433184470116122c089878118821b4401781408fa7197c33087d28ef30a3c66343a5851e03046634219843202f405a8c9722e6305a10cc05f043220ec32f866104e20e946638d27194e45cc141884d186220a44588c42874b086441d86610cc609c41d2884b108a328c614884d0ef205cc0bd81131899211632e86631092197c331820503ae006c330828310520f8c223883b04e2213442781131886304401780550daa1b7c422484f84e205cc3bc8c1d046630e2422c623091611a4422484b8cc2198c64b8c1910aa1de40b9817b107b044c62043a58432197c330828f197a0e943e9c3ad13390e9610c828f197a325c42a883b0cc2198c3118cc3074a0154017883c874b11ac36686d523321b7c2458447073632fc6678cd10aea15ec10d8cae8433188c1db80331096213c1478cc7081a215402a86d10daa1e0410c886319850866147885500aa1b3402b8cc7050a32cc41d86610cc6188c3b886df0f1e333423f83a5088e1f4c245811302d611c46208c7b19a608643d7835119710e96668843d160200a41d28cbf183e086c23683ed0af632ba42ac65d0cc62152427c84b00660edc41d868f0bc2188c233884f186230642068283109a20a402a86d50dbe1e3c61a885b0906218c21e8c2c90c71124770485b8c9630ec2e684711436122c2248c2c909f20ec138805f109d21560a38ffe909f00cc3308663109a01543bc86cf02e605ec8ee8113138e314a426c6610cc604f4088883890971974331884986961b1c64f439b8cbe19841cd48458cbe1a4433182c70bc24a5c615883f80d616dc150483d8222310241dc82f0cc61974363834b0cbe449465b823d1a2d20e632e866306961b1c62448378182104c247926300a920be1639107105d050632e866300aa050411e8ffe841f00fc32e8663238a1b4400a83ed00aa083c2ba814104360d2c66d4817a42e122a02fc2c707e6205c6a38d31080e017c602482f8cba198c1a586c717e920a601488ce902f0fcc40b840b081a43f4605481787e6205c68189bb07fe10545ff48178bc20fcc163881707e634ac20a805b17f5205e347865f0cc20f9423183ad07c1091600883ea847708ec8039043044a383a11dc23b0466089c6e4423b9fce08f46ee423984723fbc1228dc2847308e411d8dec86170c7c185830e8eb71d6c40b8d63045a357a40bc23304863ab23adcec71d6635ba114c2290eb6242a40ac9171231204e4628d4d1b81204611382331bad20364068fc1046636c2406c23d044e36ca3fbc37f070228a23d8c2fb06850f266a183c91b0e08ac789479b81de05ba1e4c3c9045a35da0aace870f360db40aa47a9870228823d3ca9f14b60df457c479b9d0e08dc11e82271bb51e66571807b13151dee5a287738d662b32362c40107ea3892360d1e50baa47f431a46479c76101c860463782160ddc28e9192802f005c35b887a8bff0f647c345ef80d601bc3fb45b7804208122d3c06b00de065a2d1c61b0bf110be21491530a25100e2ef8634879308cc1218f0c84ff09fc05382c91cce0dd43e2421f8bce43ba03ac4070b4d005e03a801711b1037e6418eea80f33a347c881791df101b60df83a2802f19f400b80ad014e43b4035806d046601e48a280df071e174c1a18403043e0ddc1e482ff0f610f26053806b00de0db473383c8843f007c087821e880702b42808530843f029c0e3806b00da087c1c788bf102e205440987ff06fa3d640988f1081bf19f45b2834280f3005c05680a721da00841ca807916ca20e4164820106d901e603c8017015a029c876823308060e54038806f00da037c7d190252046144442a887306fa20fa06fc017015a029c8768233080622fc0368395150a00fc038806b00c2037c7d58fa91cf63ce47d38475080e02d426b82af0d8a232206fc8bf072a08cc00b80ad014e43b403880df20923d64823851109ae101c4448121114d100e1ca806f00da409c82580df1f590db61198243047a3f9212ac4731949087e62b8bcf02ea01de0bc8e8e80eb01d41b6807717be01d42f2845323c201ac037884d11d60d1441d8647110e19bc10a821f05a620e41b8837b05420c5c0f4879a843f0e3c010821b109a221c41d886511d60c841be8ef480ef31e403b415f9d2e2f5203bc07500ee0e3c0af8b65043d057e035806f0bca057a10fc0210402087c8f0882e843f01ac0378df1043e35741398d62843f09d413b8dc680ef01d463c91f1015a09541b6887f00ee087c37d436d80420ed212ac075004209541b683b58a8636a21b6c6fb23e202b410f425580ea31e48f880ad04aa188403b836d0bba18da03bc07523e202b43108021043601dc718436d815a188447488ef1092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x393c0ea8e590086391c26b81af002a009c34d852d0a22396c4db85b50f56097204dce590086391c0b28e651ca602940b18e4f062639543d78e6109ae007c00c80b1017e06bc00a80650082059c37486e1246a468c06a802701361a6c29685111cb605c62e389b6813724ac1cb85c7069a026a0b3c0431c8e058c72780a5062639540b28e651cb211e43d78e60814b396418e8e53013a395405f81651cca010c72381af00ca396400a80d50032007c8f484d71cc2443c3ed81711a39027605f81651cca058c72780431c8e06bc0328e590082005443d923504b602948d18c85099a135c7288e61013a14c20b2c09f02ca180472941658086391c0b18e4f02ca0c4c72a8e5908f606bc00a806500821ba43b892130d86160401383950d36180c30286230b6a28146aa82cf015639744db8ccf1cb5059672c847b0086391c0d7801500ca0104374877124261c6c0b18e4f0b0203542308217105e004c72983ed07e6014c87e8d54814b010c7238065035e035400a8041246a468c3fc835102e602940e58e4a80fb0c4c3d78e548087007c02181630e06393a021c1b11caa058c72780e901d602ac04f8043105e394c1c7836b0591010e234801502ca11a40d88e5502c6393c02180e91c92019400a8c1318220d3c90991c90dd21c1436191c500fa027473281d11cb239742c08167074e395c15385b51136398a153c027004a09bc134835b0886179c22b869882cf11a405583ed0ed6059a0e8c0e91c92019400a846902c6393c021834f0e0a1ba403e809d1cca47248e280ab1cb6396472e85810756333c1f68167870e355204ec46901aa009424184811cb2398472d851102ce0eac04e41b182c6393c02180e91c920194075801501aa00941bd81b103a2027c15a87050e0e11a424184810dd239647308e5b00fa14440b383ab06a20a9c21a470782c6393c00f87039cc614a611682331ca621546aa42b5813e03a472481b102c6393c0218065002a21ec1a742ad8b86196a0e8c09f03a10a9e2da80a31ca1074673280e91c9206c40b18e4f0086019400a887f2392471409584cd1cb220b41f9805d10e63552051c26f1a4609a204fc8851cb9027621a834d10c9005601291ab0029026e0b38e5a806310044148d54802b009c00c801f1c9e0acc15382ad1caa394c728801510aa3554018919b06c20d6c04d8997044a393204dce4f055a39441598e550062009c00f8019002a0ad47328025182630442e2809b1cc23a7c42f409b9c9e0ab472882b51cca171c72d85b50566395401883611c920d3405180d50a22059c383807d086a0eac72c40319c9e0acc1c78e54802b393c1598e55013e0e4c15a8e650902396c72c83ab0906398400c82ad1ca20a9c72982b31caa028c04e809b01aa009c00f834d23360d841ad8e490a22059c3818707238a01f421a85b5132e39340e88015006235544148844813f0ad473284811cb6120c73082ad1ca20acc72a80a3013e0354012869b0c2a09bc1a683611c9214440b387070dc214a244bc5c50cb521a60d68868824b396409285771cc5049672c83a708da0fcc1f691c50f0204943c7489380e211fc42a841e8edf011c068876f059e1c241ca4149817a052402a425985620962448c2ab10aa394a444c6b90f1d221606080c51109221e1fa87ea817f030c05f88859c9644246aa487f88f63962426c4d707dd077e2bb8e588037077c72881d71c9a008400d82b11cca213488791a6909b0a944268e5290fb11fc73041258c4a398a005c00900160492076c12901d603b243dc87b1cb9213672e887b1cb2034c72580d11aaa04cc0d48067007e397405980ab0802001426b90e7099a398436686d10e9e21341588e5510be399243dc46d1cb121ce2038e6290d311bc87a48658b6a09ba42dd0fd1ca5215602380d10161213e31182ca909b019c15791c890970a5c015484989ba2faa422c3ed107b15ec731483b818e18bc247483988fe46c2417c22d1cc520a61f9805c8edf005c73146019cc6143e1168237084f393c8b78e4c863b11b472e4165905e392c093802701aa03a4414812b1c92394c26681b30362398472a84dd039a396472f87af0156033c18e839507fa39941c78d550c5a1a6c1a681cb02e6109c28f843d1cb623243b4876f238a468c361878102ca1804214850e905f069c5168e48905328b472481a71976392a40ac7090c710d064b3834113e613ec4a247d396362af41be8a6c8ef32c6c1c0837f14551c36355889712791aae40a891e8b6f28ec1c18a7c874b331c65e844f18310e6e1cd827704e639c21cdce6b04ea3d2a1a5cc011e55086610c8f31089a397210cc44f0892396a107c20f1fe60aa47fa420f854a0abc7fe401d803a20ba0b0c46d07fa123a0a0c6630cba0d2a00ec65d0cc60d2c16381cd003a20ec32e86610cc6188c02f8c9f017a044441c813d0286344c28683f31a22439c0a086d50dde1b7c0b0878f1a29058632e86610a1648fc266877718c9050605e80310d9a050468981490826439a0a0c77d0d9a02f432e86610a1614341f980550f1e04cc68a84dd18c9017e32e86630d8d007602f801d02c2083c00e8113050620a432f86630b6e20ec16382710c460e6c10c844f0cba198c0a0421981821974330866304310e6e060865f0cba198433183e3088e0866621870d0dba0d2c36381111072) (ReplayFast.packedGroup 6 0x10d2442c18108c121762eb885c90ff17547cc487d80c62d42023c04722ad21ee1bb8a24823b0fd408e487386e633ea432c5e119ad1a2e3458b8290bf0ae4470485b875a11641ef484f871e19ea422c5e1237120f6195837d0ff120be02785e71a1520b61bd8c629053167c10a824a90230de48ff47f985b2318a3edc53d0b091ebe1e18bef189e1e323d5c5a1042a4152180c301022905f607e817c8abb157464882f08713184c1c485cb0bb619223b7c54b0a9e09ba3b5c37503fe260a301c3d7114913a62748b2d128a13c45b3439b8c060e6c737471b8b3646fa178c2d505e11c367e48f5702663772383c5d91a151c1633783168e0711b424546d980720f1436c807e85d707dc3da873705d61572118c225047a4142111c2310445001623680048dd306a40e146e38c661a62370c4dd02551b0e1eb90b68d5716545c046a59c42112c70f460599523dfa301c07307363d2413c8f628c0300940874581804a00a48de8ab907c114b6082872882230bfc0884529936e117a288c38f0ba5143e1be838315b1130e23a8bf884ab01a412a40e781ce40a20a2cb15028a16121a9c5bb18a20d4a234c37503fe24ea230c0e302d510d6065808e884f03dc192814d238632220dcc1ff0d261a5c0dc8b7f060d010633180410cf90e0644f8a368477120468d42399a722f2a118c23b046208e2111c23b047208bc1118dd486d700a4133425b83e6096c179435b86c23c6a1a8c02504050d3e555856e863b176c131837105410b2628d91ee856b0ad482e901f044a391215ac8111bde08f47f842ad8c121bea153c68317590a761ba89e7060d09ce2b785730cae1a54183425d8786156a12dcc910abd085e0f98cd4841b0dd457e41d581f203ec4bb415782ae075427c8b6683bf01c423f80b080fb01f47638ea704e63afa0eac157171507464ae9011128906e61e984c3127506c63318f3282e30f5426541678bca15c20b2c377154d058e1bc816922460a1c0ad415d84a243ca092d1290c7903be2ed82630ba103b61b986850cc226c206ac5e711e902fe23781b90e9d029622c84de8087030c021409f8d561c341c08383124101f603e906304ee400203ec27904ea3fe2018c0c51181006e16e8d828017002c731400da00a45bc150400b80163554119823d084d002e883807d0062399404f8e4f0b0e398c0688e531cba39641ff846d0aea304c608800b1c8e20ec3c091c507de1334076400b813e393c73180d11ca6397472c83ff08da02cc03e8575008a44247258047001606a441d87810efa47141f6801907de00341d58e570e9e396c00d8b7a813f398c05580170a5101f67318017043a393c88380ab0a5100c673181df00623972021c2ab239100c6731850f1ca643f40188e5f1cb2398c2878e5307fe189444291091c96106472b8019024a47147308781112601f2018c0431196396473183ff0c4a221423d8045002e44240b087810dbe47141f683ef075613342678e5b1cc200c423f88910dd1010e72c8e630a1e394c06883ff0c4a221423d85eb002e163c95c8043013e395c20c8e5f02c21e048e283ed07de0eac267887d1cb5027e72c85eb0b1e010c73180170a1e394c06892b907fe189444291091c96006409291c51cc21e0423f807d90c6396a021ce630a1e216a020c2f70cb500c672581ad2306398200cc46d07ea0a7200ac5db0545004e0d68c1a8017304c60880271cb200c472480ef01e2002c234847b08e6399472d82ad136d002e04f80431c8e058c7278019003e002c0d48e4b221235541158e5325122eaa005c00b00fa0294732400b8086391c0b18e4f002602fc72a8e59001639840188e490082005437492350dc6475c41e820d105e394c3d78e6517d20e3c1ca8e51069a1a6c910860304e2213a009c00b0026398205fc0431c8e058c727800b1cc20c4c009c0131cca120c383401382c6393c72c80431c8e010400a8581014a47248e291f7105e085c729801307da397420091291aa9029672c81631c9e16042f5800b1cc2009c03380691196394472d847f136e17242c8409d8b92196a005c00b02c6393a005c0431c8e002c18980a51ca9002e72c809d1cca16040218e47036e135c00a80d5013e002c8f440a5813a148c2fc8394813b20bc72980431c8e06dc72c84d70062392400a80d5013e01f48f4809d0626392c72a80d3071e05a40e3407d804e019c0348e5100fa396a04ec82f1ca6027c0218e47036e396426b801501aa05748f48133062635543b78e548137171c137407d890205c2018ce590086391c020801500ca06bc0b18e4f00fa394c04d80bf0aea00c473084790dd21dc442683f3045601746aa403182ca399404e8e550d4a007c03e8e53003202fc01880b10086054c0138397233603cc25191de813b01f472981631c9e010c7238313013901f60b28e6502c6393c0218e47035e019472c801501aa006400f809f006202c442a80d31aaa392c72e813308da2b04230807d1cc100c60b28e650086391c0d780651cb2010400a84690902120c3748e5b1cc239743b880308137059473280431c8e06bc0328e590082005472980bf02ce1ba43b8809b0902120c72d8e611cba00c61d584d700620faa04dce53017e010c72381af002a019402081670dd21b8491a91d702c6393c05283131caa059473287af1cc2026c728839502c6)) (q (ReplayFast.packedGroup 6 0x124450d83c30ab62d248a284e7146e12b22adc55b144529b60128cea90cf2b2447188668b231ad4536854b0b2129b65158a210d6a286c1e18a7b14da2ce253dca230d6a286c2adc3c30ab51646340865d0c26343c2c84a6d969245142738417146f1e3437989968ab7451427384170f1a1bcc2ad8a368b97152c30985ca946f1ae45684a2b96561ae45624a259672288e35c8aca94432cc435c8ac694372d1c35c8ace942f196c0e0c049038121063098840942b154446d4a118302071a507c049142d1a963528d66828f36740a38f44827304e409a8dc0878b0e9c1e24a0983fe179452649f383fe0a8a4ddc5df0d9126d608581650cb213224d8c10b02ca196426349a984563d824d1c2a7009d26767ac81331bbd265e2cc811a931720347e28dc1044a3f323adc81302f61d6a4bbc46d07d525ce2f291b892cf15e42bd90a8927706b40e1492f82160ddc2648659060924862f081b08ab714f42c9855a8d8b1b1471e8da12185245e32b86530cb2343c2c646c59c721b1471745e38c262cba1edc5e307b6146c6b5490b842a16846f646cb8b32435a322c65f0d0a3df474f41d78a92075c2b640df8c8a1b2a03cc07901bd23d647a817902ee3c1a47ac00b02ea3a6a479c9a3134214944d7407980f205ec0ba8e7891df217413246b591de2b5435a8ad691df1adc35c8b4a91cf113c01c83f5074e00643af83c68f6f1edc00c48e580c601a474248e388fe2b22470cfd11d8e05dc7db447b88f60fba46fc67d0a15234e1b88364919f2d8c2d28b60918b11ac2258489242e0202461c0f90ac907461c18a8282af055c0e848b58caa2312302cca90c0a39d42278f88914f26ac0df895a908f148434c447188e22a923d0c3290f4120260778481152d1fd61f3815e832f0dc41318196870b12041c247b794f6271a3d1c0650f45004e23580c500264652146c53d03e60a32364c6610f6d18fe26990388a2b45840ad44af80ce018c75c44658bca237c0fd8ce084bb0f0c82f825c88ab11fc8b18027157d1136893853086ab120468c42f18b2e14f4740410d893e0432146c5990abd075619a8846837b0de44d6417d86f20d540be89ad06aa05f422a828d06ea0dc455a86c705e22e740ac920b0e6a1cf43a3870b21fe0e748ac417d86f20dc41ba81d518ce1154146827102fa2e5c4d18b6b01fa072c08a8951037e12bc0908b3682fb319c0be8aaf130a2a6407e81cb022a24940df8121095e2a220bec17d133e288c47f8337119e13dc090899482fb05640be91a9128a0cdc404417d82b2133424a80fd066a05f47a181bd0e6a1cf43ce87470e161c4c5468515114e2a8c2598475089a00e4461852b0f4a1b5a22ac28d06aa0de41b886970d2a29f457d8989161605646338aeb024211547a18339867224c222ac0fd092a1cd439e879d0e161c4c5468aa30966109403983b708ca11522aec5990ab912be2d08f08851b0de41ba828d13f644dc4bb43019182311444e428d91ca0dd41bc8371228a319c27389f912ee283c50584af122107561ba828d21120d541468b0b06aa0a341b88ab503aa0de41aa828d06022e744ae863f066e482a180c355051a0754178c0f712b90b5635c8b72851b2e9c178828d03aa0b5434b83010d9203d407e80f7158624ba364cc670cfa234c575430185aa0754178828d06f20c0431f8335241518fe0ac87350e7a1d1c38588a722b23d7c2d8c1bf235d165635c8a6686030754146869701ea03f407b8ac312890bc61b8869514fa1ae45598cb518e90a361ba837113f204841ba8a0306ea27ec1ba837903aa0b5417881210d2a284479d8c67051a0c0402e81cb1222238c0df88b485e32e9c4fd8c670b5605645058495077e42547418a15084a21fc66242d595f604840ea837506e243ac507895101ee06fc5508b372416014c39e86c9174e05420eac35506f20dd41b88695131226144bb89ad0242265447f833700a60b544d28f3b19ce319c8a281e9076e267c27381d505e10b5616a81f30b56482466a873b13521c7c12682490586082c71989aa86ab0de485f86b70b2a23bc47388e106ea2bec0ac85b115f642bc1aa84fb12610d5633986c705aa482c3fa87350c7e1e743a3851523960d523fac7f5241516562ca86b7159a2bec34b85ff15d6125447783791312056447388e10ce6287c9018adf11e6482c39a873d0f3a1c2c3898a8d188e05fa479c67306ea1b1a2caced50d2a23cc34a88e111ce23bc2ca86b7160a14f40f9855c8b2b165447986b7160923ce3398907196a287a477c37111d71adc53e48e98f522a2a473c67311cb0dd484448e39416075448848e186f21adc1ba8673211242fc07b893091bf2aac2b5417d82b23d0c89d817c91ab07ec8e048d3863e233e6a0914e9013482c0df8808918b03cc39448c3816e0202460c37d1af122fe19b895e88ab115456f48b78d662ada45acf091ae6090c77f48b19e120c447a2479b8f3644f40b7421785aa085a457c1bf130922b658389a9037e2562178c4b518b60bc2453c37f21fd20be326882e81d703ac094482f8ca6196450043898a960e22383c707105d213623c884c82c303140b046c587fe1b1244ec3291d2908d611a8c7e86db0db488b485f8456217a443c46d110d226e1438f2e879f146c1e748998a964482449c0b51bfd224626788d490ef175443b44358322) (ReplayFast.packedGroup 6 0x19e43f787370ce6422476a81f321b92ba689c8d34946328c40874adb95b610a457442eda1120bb449849f785b227da195c68106552cbe34089209657142c851487b88a6179443d42ed85a60bb258dc681108911a622985e51c5607ec2344b15934a31a45814675823e2e222cec5df0b3911c65b28674818f031c238458180421602295c46f0a552bbe0628aee800b02f400249cf939e1d1631b874495c718dc571449f8c6e127a57ec325191d1a2e344868a87a3151c1e848e580ca23920a2c66f02892a963428aa484ab011412a48978d02225a08ec0bb0239058e1728162806306b4018452b835a14aa05cc5db01712be68c090d295df11b47724a0d8bae28320dcc453037113be8d984ee94df29bc4934aed821635c24e7c637139d0f3e32c82f9079d282614b83e293371a044cd479d8a361e724cdc729133524561bb8914936b15346a443cf879e279a19ec36f0cc6194479b833d0df526c6866865a8e8b042c4da89b109910a3e1478be282e300a450d415d82ba2bba086c745021a05c248bc3d908a10dce34283728fa70dd41a48a088ef31de43e9464d8c9a245a03bcbcf1df601dc7c94a8b9c162e5a446ca8b11490f562ef851b07aa22342334ae382160ddc49783050796279a493c9e7124d2b66507830695af0ddc50789e7060929de1a48b8682bb273453b815d15d9281e16f8a0695ab3a9450d4ad38d6e28ea568cf85120d26c60fe8a20893f1474085849d1362131c24f8a22959f183c31d4acb8bce1b22563c3d305be264a2cec51b08c501d603a859d1c3a102c7144ac58946288a525c65f0ace292a1e8c3d1240116a6072810e8b3f33e485885a91e9e1adc2cf8b0494eb038c89649f38bca27ca46ac5e511a911a64c98468934f269c0df8956949712e432d4a498cbe005c553884b114910be2a0842e946344e407249f59fda15824d1c0170d95079e0f385ce9337288432d49958baa181c31a45a98ce616a47fb445d8fc211724c9c109005525ee1b8901291d312843ab485781c6043a3d4c22b1b391abe1128d9c8ceb0b7455d81690d6919ae59b85251669143e357804b16890cae2ef8d4e83cb079451881e50a1e29d20f2c8e906fa1ea4525415983ca09b2025cc2302b2319c4cd8b4102b21a04025812b06e62b340e58343065619ac4ca404b8096266c6118b4102b21984340836f05ba0dcc5018675225a30cc00d84bb228919d62ea8856884f06fc213404b984605646338b41133605642f08cb5043a19843ae851b08823aa43408845025625ec0258acb15a228c45698675158a08542148f5a8097072c59e8b35149224fc10a811f009525ee4bd8992933726646118c6702b12666288838f218d0d4e1be8352932314c4288498f871e0ab24bdc98f133225ec4cd899111f610a408f82151eb50dce42286610a3a0dca226c44d19dd0dce1b989a2921f3bb437d432b866a27d4195890e8cd724fc59a8a49037e19aa561d0d110951a963528cb10892113c6b44ac182162e1a55ec61322fd2ae606682ce91770ddc08586591175281e3008306940705ac2308351003505660ac8b2c8127033404946cb8bc218e651b863c82b30564566428d99220a320accc23174e05622adc1f118960afc3de87210d950566611865d1682056431c855b0bbe1c1c59d8cb5167a14f45018a07166e12548cb8a4890af182442888568c7305645a08c230cba1a045b2855b0bbe32d455c852f016218e44eb8b3b167a07c415f859918961ef439090d7149118e62ef8b6505ba28dc0448639032e45ec3f0845e9573156c5a0815906de2d942ef8cb505ba48341bd8b3b167a2cdc59a8a49092a2af459f860910af215c2fc8ab90a612af61948599042a0d643a18315023e24fa55cc0ab256220522adcb4118462cec8f2855a916b14848ff455b8ab62ca2024c049116919160248644955701248ab44658092119246ac04911a911a60248468837301240dc434f80920d3a14ec0490539077e02481de8b0301242c040e78092039a394c0490e511d5e02487568a5b012429647e980921fa2425c049109520560248814954f01245554aa580923a7a277c04909dd1c26024870890e70124439487b809221ea551c04916f529be0248a6e93cf01244f349cf8092273a54fc04923352a5e02491b6951701246704a85809230aa541c049180529ee0248baa946f012494b4a2b8092443a512c0492221288e02490f081630124058402b809200aa510c04921bd286e02490e088831824131844090af1824131919d10ad28562f08cb4930f1f042c248c1878628dc5f745138f9a1f02220c5130bf10cde7cd833708811f0e2a88d488f3b179c0d846b583822a5a2c8c66306ee0a9a1a9c25106a51466237848887132c5c28c4159965a0e245a08a89109e2cdc24a8b3b02b22b4451889870a7a0b6433782150b3233c48ed857e82b32cf424a853d0b22056452482d90cde1f0c460459192f60b6433783b1113915760ac83008713308c32e83891682177c3408d4f043e2a2459d8a0313ae07dc65a8b3d127e14f407d855c8b1717648e7438996522cb46118389167647942adcb37095a2cfa289c857142a21da1c4ca2b144a286c35a8389144212b621483c3092a451427384170f1a1e1c380879d0b7e476c2894389967e164432a8867095a184c1c4858a895b28ac51085910d6a))) (q (q (ReplayFast.packedGroup 6 0xb641d8439f873e15c24b2c0750095254e1538a1e907f20fc5b1480396061ae45d944c786ea131a400c8010ffe30dc401494f8c0223824a1c4a315d124a6370851090f73cf443d804e923b247449482d9123a250c4b2894f128e19bc29e8493193924be7398ee6924f1ae458c4199965e17840cc82a2922b0e3c487491387a63e02486c2dd00362aec0c4831c91f322a477f8db502623d0227cc12f1b25121e243893e87a70f4c4c9439f852e35fa09ad0a310ae13e40e58fbf026a3f840bb839f11f10dae0e0836b005523a629885a291cf184c44fc38f0df51fde0df89708b6f227c3fb85b691c3118466448bb945a4352352d12b06cb0e541b2421984321a94098860487970f2c4c94895898209da3f6cf271ef604bc7eb401586ea0052375c89512d10c463f683111b0d04ee321813a84ef1b9c1f0414b8d662c1209dcf251faa3ee43758e16826b04d409d814b1e89068e834900904ee3b3a09cc13903450dae1b58438913f2adc586837d14d51e9e055861e87030e043d3426d8b8e09b21c0c3810706227c53c46478c8e10547788e2c916338648558401214d0a6e874829a826b3e3409a90a291431564473489594e6047c5c9419d8d060672432c9a71269068e4a9894712c6068c4a144398872225241fc3c316f104e609c8e0f1fa604cc7ba482f95162efa09ac1351fc120a6470896d21051bfe84590590442406a344c92703f22b5a343c6890d0e1a0c0078b270dfd16460ff887a86cf013c1b3818b0b211bd637a802708851fce10681ff0cae44d23f8c4c11f0101de03b87168fdf3f7c2008fdc8fdb22c409e8ee88fa7198c69a8d4915891d6e3ad83c88f3b057c38b83fb17b2002c3ce81771de50d2e74e88e90055086610c834b1e511e7678183fb1e091e6628e851f07c90c461888d9c80f326ec1ef407780f2089403b423184624052243c95b090e25023b5c76b1bb915e67a38f5304ee39b22bbc5770af215ec84e4577a07215dc822476ba0721d56200903c8e9b085403b430f9bc60ffc6f3430ba22a196c55585470405051e185830f1ee60c4c82041398272051a393c75507c11bfe2338b008dcf009c08746c58cc603d417c89b08cf30a0c895466b84ee357a321c66b168917fe017802d001512ee05e81c480eb01d436244338caa2b521c5c43307160fd41f44305970e12ec32b854d0a9e264c182450f96d2047c52a44fb877e417c67644f9a2020c1225dc4bb0cb513ce38e824c898f07fc3f88308898b2ccc4af449d8c8612ca24dcd5313d10a86037806b05410d1e2f0806f107d0ac63a685bf15220ac4393433381820152196c1f9053906e60dc8453041a12744f342e385c6097c0aec4612245043635b8b0715a61adc49886b7021a1bfc0ae4159809e2a62086d15b0d6e05640ae84fb09e604342cf867313a22b3457885ff0fda147456f898915f601ec2148cf9120e0c3429780951ff63b720acc6b702ba13ec28784f319f20ccc330810d09ce167c33989d1120e3b5457886810a5e126c3f68adf15f62c04214832d098a27ec0ac836f068d05664e88a7d02b209441a49064868f126c33082dd140630ca196c9d1009e2bb437391e713f504368ad815d09f219cc62a86b702ba13ec2798333021a198c3398af1159a126c3f68adf120e287c34085e1196a14bc57d8b05160210a41a481e30e9104368ad815d09f219cc62a815d09f613cc3398347065a131c27386b70b3e19cc5788acd021a2b7c4838a1f0a5e2bec5808c94898f1adc498867302ba139c33c84c70dff13e457544c78a3a042c45d84c68cf31adc8ad815d09f22bac0ae84fb09e614742ff86788dcf0b4c4fb45ff95e217fc56646798b3e27ec8da8b0286070c0c4bc415d82ba3052329c2ed0ca519960f9917c82bb05745694637837e26aa181cac706050cc628691fa85db24bc31b83d314dd057667c86b705da05742cf833087ab0b6418d43b590ae3322198c33122b6199433c85dd0fe61bfc38f8673159a014c4838f4f160a15042c2896b10510bb635b815d0ce60d2417683b50dce0cc42cf83d51312456c198867306922bac07c8f21120e18047a7821b12190f5648b8f9707aa45a404a88a11d9a1e644ea46e786ea114c0ff876b12f20c0c56386e68f130f4c4f343b585da167c33983312112199433c87ef0e6e42fc57e915a85db0cc4339834902ba0bb43e9804f0f122e440fe859f20ce0ed48b490430d6e085453f47898bba19cc1bb834914990bb635b82ec820f041c55342ed85da013c2cf8665065a19e43f787370ce642244e88a5d14f90bb635b867302ba0de448987890b3e0cb41a4879d0a3e0bb428690a285db167c332832d0cf21fbc39b815d0ce60d242328027088642841768ada8f3b0de4568478986f214745684749842a40ea373c3750fe2260a329c915021627f20aeced50d6e0574332859f066219e43f787b518e207c44e8415d96620dd40ae86650ce60d242cf83310cf21fbc3da8c7103d2260c18184850ca60b7c43287f107121e7404743898bc20b1c417829a82bb1adc59883770cca19cc1a4859f066219e459b87ef0f6a1d243c48c7103d224544c180f502ba07c44e68389139505762cf8c7103d22454027832b02ba453c3734b378b3e19cc33283770cf21fbc3da8c7103d227fc4c1828105be21940cc8b2f120d2cc62cf8665065a) (ReplayFast.packedGroup 6 0x1954553812b01e61a948c5456f85fe017433185730ade11442f2865505961f9e0f18154841b45141a44109869204248a24167841a07fc32b81668213017408443db920625a447e41098fce01d4084434f91f20c441e48813048608b40978d8a8213142417683db05fe04241a743db88d2217409583db1d52025449f821984322ca23f3c3490256198c28482ed15521e24260865b14962a9c00d918b01e51de616581548e2f072c40685a110c90c3e0e5805306220c3c40685a1044e269c53f8dc482bf1c5c3bc840102bd1f6e41285708f9740e423c904087b30afc4f7410787b2041c2b5479b86f2179c045851f17ad1de647a8f9f11ea30fc77b45d98cba1762136d17f0b8a09b441946478c8e29423abd0eb073e0cd22dec5d50b79199645f8b0c8c431ae457546178d662e3219ccfed19590cd619c833f066a244219cc33913f512ce68284428423084425945d98d02087a2e7ccf9021a19cc4b189068b7b1fa431a44398b7a458221bc7cb21a22a8a044c5d906e2098c18e8089087201ac54f8a83093e10dc2e744b3878612ca19bc0fb066d17a62cc87da89eb197427a45cb86461992190c3210cc915461ba89f28873154421c45a7a31a1e6a2c5ca032315159606288688abb2d9451b444d8baa11322a3c0ef101210f21b3c2dd06cd14e605d88c48a2717d4456450f8cb6219c29c41078caa041c264450b879a21ca270c5e51e750e061c081e507ce1de2263c621146e18ea14dc26f053512961bb86570a8e152456c43cb8d06285a1cfc0e5120d0cc603a841f00950c2e5ef80ad814e02b467a830a82bb152c2c5815c8617441c0aa429f853e070209cd17902710b8e02e8964853f029c16785a685131a5465a415d8d02152c0ae865a8483198c3e44181803e008c252415da25e238c2e541398d2e1a5412b846681cf095c894829e81cb03942ae815d05ba0dbc5b286810cc62234082810b24520a2489189ff0692062c0c081e905c607fc0fc8689165e039c42589b50f86341c27088210b5a0434273813922520902171c55d06de057416e8289111a448c0c5866312a6013a144c2e302ba15745b280e5111a097c073836f05ba198c3408a0f020a042c1988d07052e20846a48547136a098c4ff8283051219dc120c10d04820d242d6851320f60b0c5e3415d8aba0b741b7815d111a1574185825f04c603945b286810cc648a450f8b2f0bc20d24073848503fe32d451884bf09c10c2e2ae82dd06de0574171c0e50aba1a041a482dd06de2d943318485170e07640738f2f0cb60c2c2a28a7485032aec4a1415d82ba29da0abc6810ead04d634087e681cb157416e836f0cc603944ff81e9026a0a04171810d143e0c642f08b1b07960a0c53883490256142c0ab8241213e2e1c7b8839f01ea293c2f485650a1d0f2e0728281143e1784597855d06de0b745b29123031e0a7c8c48a36873f2d845d0842917a50b8e0fc855d05ba2d943408663157605a401581c11a0a03ba140c55d01ca287c8f2804e826b15741b782dd01ca27fc0ff8a1f0bba478c02740e5911a15740728a1f0d020dbc4dd83cb05ba0574171839f05020bfc44d8283021a0b741b7815d200a142c0ab824120f240fc765822d02690f2e34080e50aba0dbc50f89bb098e0e7e2ae8a1f06de039434089bb05ba22344a78a1f12c60392171c55d069234da0dcc6170b1d03962ae836f0796211c44682e3037203942908b2e81cb157416e836f111a211c46c82ff0796210408682e30372198c34080e5141209044bc850b02ae2ed484c85a5107d06e616e8b650cc604244cd40e58cc617940ff8543037203941cf48478796157416e836f111a05744238f2f11b30a042ae48478aba211c140488d94ee1572423c55d22de0b741b786810cc6150c0fe865b1132149c6644513821a2c642898b228dd70b741b78a032245144e58f8a450a262b9458f842915fd0f2e2ae82dd06de0d242428b8702ba0f2c37582890e930a0c31e46eb8aba0d2424282dd06de2e1c0ae81d91e5e238430ac5dd23c50f2e2ae8349170e1f9416e836f02ba260c24283cb03fe098c14185ad021a090483d8f7520861bac4939164879715741a48485170e0b741b7815d1e5e076447086150bae2d94340866311de0f2c423461583b22d9448988ee8ae344544d9449f8c2a02c2196c32d00550bb64e782ed093e1d1417b8a4a8abb287c42789930aba043450f832b111a0d244d8824106ee260c2b8852f160235ec5ae8b9d085229a43a48bbc8ae32dd45e18157176a14fc2b8891c911b15741a48a1f1362264c086837711b23d3c53789830052009c44683410a1a017412083491c1a40fc11990a293632c6c329497982ae25e22aeca1f109e15724c9c98f143d261e3728c4a8abb287c4c7855c8e371a0450040498cae0122289cce30a261c6a263c349098d0c0e2cc83029307086c8b49148924f085449343038a7e42d44c341b986ea114c0dc81ff06920c0a4bcc349165525c65578a9d124a0854840455d821a1574585496d9f8a3d440998dd4911b2a9c446455d821a15724b4c3e70f55258e2ef91e28abb26b455a8b9d14d215745de491d923a258a4b0cbbb189627a24a5d161033d15c65348b8b156a2c2c3388570928f1ca482d4901915a17b44d348a78d72229a3fac90112c21fd44a5450f8a1e251a2b8c83d0926)) (q (ReplayFast.packedGroup 6 0x451412b910701561a1c02e916f0cba140c2c6858f0caa152c3e489a3241a3a8a051d145059e028c107827922f2068c2ac83811dfa2c541a183770401068e7bb812f1e45028e8a282cf070209e48bc8efd002e15d412b91290c9a0a9c2c6854b0a9e1ca407180a303450a9e77e857504ae40140d1c299023a068c4f28559046e41f20d1c8b3034641bc83588a11d6d09e61c0857504ae3b4c807912920fe09e415390a707b7095c769917921561edc8524381870244a410e83db07d23ff4113902c87d308b411b8fe887b74134807822120fd0e068a283810686017428181bb06ee0b3c12b912922de0bfc88383db034a1fb4349863d235a48343d383e912ce20ba1f4cf25025e3de21edcf11025e3d62107cf0b025e3d3208ed00d1fea402c7508f4d2012083c459811c87030d0c0dd914522f20b3c1c087ed05fe44a4807907f04420f3e10e904c87030c3c02e859b0b320a3458a83198bba19da187c9a716090b3e095850300b90a9e856813f026e3c9c9148f7a851b18dc584426da35e04e6072820105121a5c8a2867d04da45e409c915d1426003a09cc01b01ca19f48a2820106ea0a24136813904ae45e434a8f3b05ea0ddc331805d02421a04146865b14da286a146c8e7051a462c8bf81cb05960a9c40185a500fa1bfc3188828851b2c248a284e7173626ac5b98f6f156509b61008375059603941bb801b228a072c494831111f2090c11b8db11b1204bc6ba42018c9a0c1a084c1d90212080479786030a8a09a2100cf2f02120a3442e81d900de08042858be104da18ea100c28d0212177403781d910ba0f345f386350c1618f41478a7b02b6283c100428d809e2e42084c109047e013c8f28906821301bc32e8f2f0bba08fc3428319009e03b42a2885d171e0f7443f916705ba13d4084867c82cf059c1fc840f1b75075614681d48523113c87c801884ff11ac224879684e7032422f424587ea1c0a0f0c35f17e506c6377919909ae11e41228d3e82cb29b488a413b8cc62822056c95f003f1acc498400f815a007c34286810c9e0e4400785890b1a12048d28abe803f0d24056801f02760594176854303c206c20b2c01f069204ec056856f02ca3a4c1398779040604b40ee858c84e7132432a81e082cb19340b2420d85220b2a0e3c3bf1c4904ee1a480ad038e0bec0f086550a8615342b7813b07be2b2c120413b869202b40e381e10a8601744b2801f069202b40e381e10a86072c2a582f700ba0bec174820d00ea04ec095916f079e163c3a28ea3059d083602e80ad22de163c307807522de072c17b805d05f60ba409d812b0d4a0f3c2ae874483c310cc02041c7841a007c05686630ade01740e382731a5a12e468741c78ade083400f80ad0c9a071c25c830703c209fa153c587113d09fe1ba82cb0cc6343c0aa41e1860e1a54331865b0a9e078400d8cb523560e440e585b70eb622c42d58b1483c3006c02581e50722072c8d5875b0ee63d7a0e3c01b03c106c61398d2d0b0246aa00fc01f021615ba010d00506c9007e02e82ff069206c4010801f021e46ac8a284bf04fe05520d8c2fd05fe0be4056820d0a1233944a341679fb2101c6dc40ad815a0174342868107220b141c083e8815b059c0d88e9305fe02b40538bdf0bde0b3a0d8c16716ca0e3c00f812900ba008410d8017014e071c0d8834902ce2d94010821b00ba0a9c17f830f097e09fc056430f82ce0174202888e854f029c0e3838f003e04a400b810f03630c444004167869204240b381b105f60bfc15391f50ade211428e835106e6252a153c1b105ee0bec1a481670212198c187820d0ade0b2415388cd05c50a9e33183db12420a9c89586ea87b71a4c25b86350c7a01041b285c5125635121e7c89b06c90c3e0d882ff05ee0bec0b381090692198c18782970fc20b241ef430f80ba078617480750277072c02581e50276190c1c88533127e28b47bc8f25025e3f5209dc04b03ca0e4409d41b18692059c2b781b106ee47d402e810b0a3a05943e281e1061e2f940aa430f834a32ec0aa41b180ba08340e5856f0fd2059c08486630362006c03a83b7097a12e449081e307b6177c1e7863d0c6a196c2f590d3245e04ac2ce84250b86169c0af830f0fea241438b8ba887b701d400d81cb0cc6434404a812909d247948c5871b02be0c3c1ed44e980ea025486881cb02de14cc0af88f30c8d06c644a80748277072c299813a82cf04241a484e902ce06c43bc87890e4d1de617b866303f2087c56141b189d204240b3879900ba0ddc3ed830703c21de40d88155052632ec0d2477986ee01743ed830703c21de23edc66305f2042c3f044e98212198c0b384e905ee1f8427482f702ce0bec08487e900ba198c40481f914421f6c202480986921e263318aa90f9113a608487e90f12059c02e88091042160410d84e90a1233a2410c789039620841ba830719ca0f3c0f081290622121c69d4821859608740aa4809869222548a247db897a0a5c3ed47e982121dee025877a8fcf341421e47898b5e16842d58bcc8eb720347eb416782120b8c54a41098eb6059c084820d24fe14243f9878914963cf48a043db87b623da3adc167041a49fc3f98167041a0b2c284805d0cc61e2425c8a4b0fcd1d163ad834f11f5059e0b387450adf142410641678ade059c084885d04e60bec17b8a95114a) (q (ReplayFast.packedGroup 6 0x1b7c070810f00721464820410f8026111c227808f1d5d00e6019803911bd03860688005206e190436986bf1f9203140b988271d5e06247d281a7038500167e480c50682034420c8ddd2072043c0b980051eae038491f9041035a070c35f88c7099a1f92002c341207210646ee80330009043e1a09039083237747e48033021e03847ab8005800a133446f4191a07a0d041f98013086a40dc20c81c92086005c81e8ddd018240e4068817303223abc01688930d9a1b3c8ee807f17fa111c81d83ad084229bc1c28f570362438c8204435886a44246ee4435839603440b9819108690d0633e8340886b209c7574341868200cc2864341a07e00cc33f8340878b121c81e4033a08600cc068867f0b3e2572019d03d094e004c2609037086a111c14884c301a200cc1e2864089870fd481c4435a07a03444a084c1206e004c2278eaf086a023c7e4817303123e9414881a7018a03443ee864088f7004c05843c5a0721b3c35e83c481a30344230cfc9081f004c0e6423ba07223241f7903b047615da1c2c0e122d50aa605d881700fd0a960b9910a8523441c6ee41bb889e1b62068c0d1036f3774075c013220d016e009805a81a301340dd84c8819f06a40758f56819346644439038818f167c27e409ba2f240fa01cc0c7207100de23690388027004c04d8eae8027029c05580131f9229ec8158039006d0206235903a802700e46ee802d010240fc009854f207a052436791dd019240dc14881b6819300e46ee8081207e00b42a781490d9e477481e844f0fb2207c2304039a07203247578081207e004c81e8039206e0a4481e846d019e3f240648eaf010240fc2a78aef0f021dfc8e291dd103e3c3c068800707d6034e26684d30a9503460648eaf019e06dc7e44039819e3f240648eaf0a9e40f4059844f00722bbc3c0877f238a1d8c8ee88d1078a0fdc03f8f57094e3c3c0b99100810340f4059903901363abc04080d1019e40ac7e480d3206e113c01c90430c5e09143bf91dd036d034e8bc8080810713344434081814e02ac0099039013602047e48a7b010502067578ddd207a11b42a780b301021e04069903709120a46223844b04eb438c81d41b78166207c230807e81a711b422784888107020c6ee40c7899a13740028f56813703246ee80cd010740ac12190428027410481c85391d5e004c7e480d32056033c01bc85f1bb9004e0318045207a11bc2a780b3035a004c2b291c90102377406885592055004e009903d08de153c0638ddd01a240ac15482a5206a408413a87810efe471464291dd006e40ec1d5844b1192130c26b8fa51eae0d848bb4037a07a02cc2e381b7006e3f9c0ec912b013609c41b08177010506de223844f070a0eb481b40c7a07a11bc2a780b3015602043c08489088e112c227903b1a3240da040c04d0376153c36884c91125004e022903d08de153c0599045010240ac06980d11f923774063903b0756112c24480130f021dfc0db8c85081d031e8228081205603446ee80d31f9201142a7903d018e0a443c787810efa1b440db87a5112617ec295870d027a13342854291810240ac0698fc901a2377481e846f0a9e02cc05585f3052240dc0db8781047f12242238d18836f153c8e286d108f6213444984cd1eae04f428540c79f924114031903d0a9e159405fc625208502060318045207a11bc2a780b30156336c66e82b9055618b406385650efe1df47e491dd0e9e02fc3d180cf106206dc81a8fa51bba08fc7ab802d207603a40408447089e40dc56491151545156631790428a730334064822882ef05dc7d24031807e1e043be86d10062000c02a42758a9e40f441d9042847f3774016803f2056018c81e846f0a9e02cc2258539091209c413a877d106240843d180bf047e3e941b0903488231044821446188c23c3a2a7c3f300ba1daa230c17302ee11847d2454b8fca3d5a040c08100fe09d40b98c0d2041142e3f28f0e8a133e944248f5689d313747ab44c99f923774386813d24523c3a25fc4a5173112e63098841113d12de32e8706893b436c62543db91761392146c2b507b6055210fc28d12b5035632f808b01aa1a2c10f40d5a512035432f821f07a22afa1aec657055a0d7443b447984ae055221ec713093903f64bf80fd14a903ce32a865701e5106e0e5804f071d0ffe03387fa8403080420d840707fe36f220dcfdb082a36ea207c5f708610e5e1048cd107170e2c50e81f313790e2e50e89f083cb1a14340839703ca31b4013802915460e2a0f2c3970d021a148af81e505890e5e34086851a06016c05583970d0d1016011864d06950fa6353800f15810f6e694861a87b319f40724381801e19f2153c3d916260b044e9427980e217747e58443087a02ac2de420f8bfe0152100c7ef1b81068e0d182011c5e08b46f14201848608ac82a41a3a10a3814119902e826f277409b8243046640b209bce01045a377a08ec375228d028e022806908e6472201ec03d01460d2205bc8b3190e047201ec75704ae3b2405b81372122095c7649179211a113c02e83f3220e425c84780d108da0e9c83b862f048a1e048e2876307da00f42ba8ef522d2400a09bd093027e04dc78c92291ed9028e33e865d04ae0e042ba80a322de017488380ab0d0e08040d1841b214e34b42c683db0caa09c43e44201a2f245120d1d16f1a5a) (ReplayFast.packedGroup 6 0xdc08b4007a072048c008903d000e40dc1fa846d006e3f24062844700023c3c068847f208200fc0d681c3091205cc0ba877d1f4a06c478e8f56802300dc7e480d1002640f4062801108fe410401f81ad038605cc0474011a07a00dc7e48007206e00440008f0f006201c426684dd20723d5c23683f50fd601ce88e877680e314c4018c0371f9240f40628007206e034482081ad007e070c0e2817312de37742068031111100fe0688007206e1c443688082806f40f481c80d1000e40dc0758ddd0c821b5436f86cd23321b44060803f00fe01cc7578013003200dc7ab8beb1f4a019403881b301a501c62368007206e01c400991c90162120482283ff0be60aac81082452056026e2238c0e806f01fc01b80d1000e40dc0758ddd0c821b34377810e806f000401b8f0e80ff001c81b80d100fe1b34041c641036d01fe2668007019240da039c08300fe01cc6ee80b51bba133400390370022000478780d12072337c10786cd23321bbc3f580a10f962d4c274407f80023c3c0638007206e000478780d117d63d5c06b9183208240e43e58d3f09ae1bdc3b887eb006b0fe482140078022000478780d1006a3abc04d9039207a001c05d817b02f23f247d291051bba1dac10786cd17d63d5c0d89183208100de06b80d91eae2fac7d240359a3600dc1f9903d006a029481c80390fae11b4821845908fe120482090450aee163c26f8625151616d42fe4037802611640478091075a33741ee897310b500d60099103002300d47578037208240fc0008f0f002640e42678011011e111c22c903d206e221c3af83f6802300dc820903f2072133c0008f0f00223e9406c80351d5e03440b980bf206e029422c904306aa15dc2c7894c806f004c0ef402d86f22092008c071002601fc81e80351d5e40fc21280d1002200b40c18fc9035a03140e187150dbe10443c78037024701c423d402d802200d47578425207a00b481f80011e1e25bc22c9037099612ac4cf4011806a3abc212903d005a40fc237817312de111c22c90370812048c24480110f01048e81e8173084a00b4062910b1f9100b66ee80c1005900d601a81179f9204060008f0f02f6001a01ac0011e1e00d4063cfa502f2001a01ac425010600d4820847f000e05cc2938f1d223d020e15280068023471400840359bba02d4016d03f207600047878ddd005e034481e841308de015441b86cd233200dc01a802c806f40ec2408036806b40fc81e8ddd082611bc06880011e1e00bc02a86d50dbe08fa016d0370023224481c4007802240e4016903f000e01c40098035099e01fe820847f016100d681e9043006a18bc894902a806b40f481c846d005a40fc20880bb01a2123c3c08751018d001e016903f207a0004787803501a2004c81d844b000e37741c380011e1e00d481e903b089602ec03f86dd0dbe11ac24440078826001a016c083002337743b58461207a00b40084083a2f2004681e9037098640f481b87d90db61bb48e280d100023c3c01a80110952020c07f90390fb21b6c3b191c50dae113c0318045022e0e9c4438019078e1aa433681ed0b260b5c5ed408380023c3c06b80d91eae3e945f58083207100463ec86db0dda02ec01a81bb0022040208bc46d089e0fd415440a5822e1164009808f000235c40098459075a0f8c038808f01221a240528355111648e479e411780261164048817d01a2045c5d184370a0212f456883c4822f40e426680011e1e03441f984191bba40f4821802f018211b402a86cd233208ea04dc4cd00e20344009809b07e6106481c8ddd207a410c449846d0d9a46641f583ef002215dc08b84810ffa3d5a04dd03d0136016c6ee409b813601c40098123090202c2091d03908da133406880011e1e00d405d80550d9a46641f785772085045e06888c72236043e0098d3f01a7077c820409ba0720ff404d876a817f22448e987be81031904931827e806f02fc8224033888e11640408488805b02d40688893005a1b4c82086bf1275001e44980b51155001657a859915e5000681e92291eae00dc002903f0c7e001c0099039000206bc5088fa48003001481f903d06820fcc068800100661b3407583331bb9001e002903f207a0d041f980d100263f2400384d52072410c7ab84d308da06a4019877d02c220ec3118a05205500ce8cc86ef07d600440914007a07a3f240199041021e40dc002903f06820fcc6ee80d3000e05dc7574007818a0344009806b23a2023c2238459207611ac24487810efe1b44642814921ce001c7f38431050e28ac66c40d39bba40f47e480332082043c81b834107e605cc01680d31d5d00b606280d1005a224c36791dd00fe2ff4223827481a705cc6ee8005207e40f406881891f4a069c86286bf2072034c4634033800a40fc81e834107e60344009846f006605cc08b8f5709aa3774060840f1f9209ac38887150da21b7c44990e709123abc7f38447051e08a208bc005207e134408b852301a20642019c005207e148c01980d122023d5c268819189c625220bbc03301a2215c0bb88fe806306b406280d10f021e0c01886d10d7e224c87384bb1d5e0aec7f391512055043e0db8005076e0d0402684228087004c02180e19456411201ccddd01a21b444498eaf045245cc1114005a07a004c0c88291000a40dc7e480c506820fcc06886410daa))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c1788c4b18e2157c54789c915620efc2e783750d0600641648ab480ff0ca42d082150e3a0924029892480f7127c35a40738a0a2e742828a1f0a0a022427f850500e62e2c24b8a690a0a241c03f84ff0a0a2e2c08f85df0a3646842738661026a32d45de8b0b084e26b40de807b13d602a45da4073810601fc27f850517162f0c24b8073176a29a40488a19064a241c2268bbd0a7a464439a8afd181226b458d89ea812314141cf4089873e2862041c07f09fe14142738b5d17160224534842d179603940418a188113141429d853f061a2ed2041c2d3064a19c424b84290ec223b43f185eb0a461d0c416862680ff456c282895c80f7177408340798a0a0d2457140738a8a0c32038c5e90dca046a036c06d08ea11f485e406da17611dc865406b846608f410d8fea80ab1a1402a405b8716401a02ac6631aa1011665d8ba480870f7c28283e2807700a4103403990222a5201ac07907c1006601a89db0c422dcc2f0803b00862db45758a53006a276c5b780390e861cdc190801880732dbc0218b6d0c422dcc5758a53006a276c02280199416006401c4045806a276c5b7889d1532166419482d303e647ac02a87a116e20dec5bb835d1525010e02280190c42010c5b9405596de2d6438240458c422dcc01a89db0bc2294c57583291e762d6410e80010686315401a89db228a11445758591128a45e44cf81cb037e20347e6404395d600d44ed85e1196a34f200ccaeb14a60ca48b48b5900022dbc01a89db068607fc5b6859900863154090801880872dbc5b68599128a2cb401fc05d00a637b201dccb5153500d65758a53006a2a6416c803f16da1ae45b98d3d23ca2dc429f803b06a500fe69e82d514a600d454c82d923ca3d3c6408b7116de17ac2a08352806b315435c8b7314a609c415f803f0bba00d469e91e5196a08740278b592066267c8a38fcd037e251201ac6b916e600fc2ee8d3d006a32d459685a116dd00fe35c8b7316da00fc2d58b2d006a2a6a01fcb6d03e21ae45b982bf14a609c401f8b6f00861ef46398a9b23ca2dc2021c1f10d722dcc15f8a53065209c439f87210e4a1cb4123827b21ee082c1278a0b1c661944027894506f601b44cf403f8856405a01ac12123ca2d9c01a8b6f0c1a2854201812b14a62bac5a689db128a2dc408f803f02b2267c0e581bf00f618ec0498e68807f20f46228d52806b479401f8b6d0bba46243ba8b4d114600d44ed8a37174900fe2ba894502422d9c529812b043a16645ac9080807314f42cc803915322bac54d8a5306520df40a2803b8bd6227a01cc5990aea00e44868b71153603942ec821d169a294c5ac8b6b1d5210a482b40398b3215d44cf8aeb043a294c4a281cb16b206fc7e640378112243405c403582422d9c2ee844704e225140198a9b0d3a294c10e812b023e2d647ad8aeb057e3d549178f5d089639b2019c5dd04a500c665a821c803325145b38a530027047c008c12b1ec1001e1208208800311840688013002206b481e8101018a3abc0038447011e05cc0e180010e21001e0038f570062000600c81011d5e0004681876a80031b4481e80c500023c3c06880eb14ca3772018c011207a03140d680011e1e034438881c302e605d478e8fa4800f004481e80c5035a03440038031163a1c441c6403180023c3c06b801101a200c2003c0011e1e035c008903d018a001c81d847501a212343c08b1d006334fc81c4019a0720fcc0808eaf002240f406281ad000e40ec0688013075600cc81b8031207e133c4bb876d238a1afc00c4033800e40ec81e80d1010206da018c3f302023abc008903d018a06b40688013083200e438880198f0200640e14011800e40ec0088473207100660b98033011d0046008903f2082001c81d80011e1e0344009903d02020314757806b1456411400c8ddd005e02042098149106e40dc36686d50c5a1c8c36f902b00660244607828f04e240847f381d304b10066008903f207a004c82081011d5e01ac5159045003240e4003903b0756410c3128bed238a1e040b0401987e6340a008c0112072006401a90368033004481c91790eaa3772008c0d100023c3c82080371bba00bc05e80550daa1b7c36686d1207240f40808eaf00223d5c0d4803a8023410401881011d5e01ac81e801100322cd481c8007207611cc1d580d100023c3c01b8ddd005e02f402a86cd23320fb433686d50dbe1b4402284e700d2004c66d8cdd0076069c0678fa501d228ac82282970afa00ac0e786a901b603743d68498807701ac003903b08e60eac8cc83ed008a01a4009874f008602c48158483208a0ffc2f990210136122a01bc01100b500c6003903b207211cc1d58011003240dc018877f006e0fb40228069207a03142248863007648d40d381a90a1100ee311857500023c3c01d8007207617cc82284830c36187c2da804b0aae0ea201bc0190022001c81d903907561da4018c0011e1e00ec003903b207a1af422483c70aae012c2994019a072001c81d800100623c3a008d039000e40ec0008f0f07e600640088031899a137446480731ead00661f98007207640e41d5847300023c3c0688013083240f46ee9043018a00bc02a80170d9a46641f68a2b0aed004681b8007207640f422480c52072410c00882450f02471400c91870aed004600b80130c4a0382003c0071d5e) (ReplayFast.packedGroup 6 0x15404487810ea6031c21484ad00d616cc53082151bc900d600c8055011200d4063cbb10b322ee2044cb570b322d5202acb950b322e5a01ac495085e12b45d74027839a001c00d898f009602041f28311131624bc20a840b09f235f2003c0e5004e0f6400382f700ba00d417f832b00aa01d4147893f009645142ee81ff01121a7402789290431001e01a83d905fe009c19582fb0d02479406386770d261784027819f1e36001a040c08112ad031e18c8035804e0cac1ec82f701ca198c3408297018e451409091e5008632040ff8611009e2642013c3d905ee0bec3318681004e0a5c06d800f006a07fc5d2856717be1f4a06dc68101ca0f6401380d30cc60bec2ef86c905ee0a5c09091e510561dd4201918902ca18341018571058e060405840d38cc60bdc14b82fb018e45148ae80d30085031e05083dc804f072c013825722a2015441586770bc2025202ac075174a012a013c0c701b603948f2915d231605ac01380dd00aa4624294852081bb17742f0858a81b703941ec82f705f6198c340800f00ba14bc63391e500ea3b14025845f01a714845c240c781a60f6417d82f716ca448c0ed868123ca09a4063892081a7039406981211c0e03568d6851081a70f6417f80e500ba034c3ce914507b20bdc17f86811252035406c85ab162a059a06cc31111fd03562ee81fd0ad603cc5538a4906221ffa069c0e507b2017417b82ff0d0224fc02591450bba07f449483110ad603cc52440d195ce097457940c995a629a2057c72b015d0206498891b06520854086895d12b22554359895f0192242469782150aea0874000834306ea16642a085e1019e17ac038858506061f043e382b90f9a1c841259059010216e2067c6fb071e19742c1875c8193166415f81f10939031e34980c5a31218e2020c5d70a8a3cf4341865f008207fc0fe84a309420ebc552836a818307cc179825b087a1cf205fc1f31ed102ee44c900502b902e61bc819881531a142a1865f03f6101455240a58d4e211400786528143319c007409b8d662efa049c37d14b102463b28a688113197c34085450c12143a01fc3f30b4200fa041d07523c2286203fc2e70f8501167b58e0902623c5a008ca7d1a3e029403f804513f2022409089950066457454e8ab1155a249400c801103e603ec2498211151d01fe0448aaf014a048402289f9014a020c492404594fa02243ab8a29008a2ab435b8ab51a4a04840088a9d151e19c403f8aaf228a26548ae84e71562249400c8bef017214fc08f83c309261e343c386f30e821e4c2b084d9044e148c18a8cef0b6d01fe6928011151e02240908a9d0aea14f42cc807f00321ebc2768924808b0294049809113920afc514808910b202a40908aaf153a166c10a8ab3043a249408f85dd024231d4095804523123d5479f838f10aa0e744ce40939452022435b86b918ea2ad45598f4f024208740958970812302242f281ff06ea16440fd8f3d0d860a6a044c757014a028404d8d2501122abc63b809122e1022654485a10aea3494044892501362a24029809300ba02446ea40899a4a07a405f89f9011202ec04d85dd014203545a740bf811207a404d8859094a2e64692408983d229f404d80890bba347a044c985011229f40508019151202fc1db892501f2014c4578d208113028400c8089151102fe2b9809a817707bc4e440a1814a349404d85dd04a601fa04dc0a515122ab404d89f9014229f405d8c750eae24942d58053016a27242f38cb51a3d02ee5448aad013627e4050875714fa2abc29e859703e631bc55b892500a602d44e485d9130a22bc07b825b077e3b0c00c86f918ce05442788a9c816b07cc15f82eb09e5028663a88eb156a2a245568a8f077a026c4fc8681016a29f43ab85ab03e6158c3de87210e5a0bcc492805301f6093400c82c3057e14740508ab2816b026c4c28a89155a2a3c1de89f90eae16ac0f985630f7a1cb417980f71249026e5448aad0b5629f4492833f00a6029451480c500320efc27b8d2500222a3c58b80bb0e3a2ac405a85d5155e0854038896b0495020e5148323042a19bc2ba87b9153a047c18d87431cee006403fcaaf145245746338a89153a0f9c10e87aa8023177c53e8011196a22da008ca290b9e2ad403f8a8902422a74492811f155e087410a8599002101fe06089f90b9e2ad41f98a7d010627240f8807f0702319c04d40838b5602fc55880c113f22a840418019092a022484a408386ea020c53e40c598ce0e02060ca290b9e2ad43dc8323018a2a242d580c0818b04848ae8a9d003242cc49240c1945246d455880bfa3ca31d205dc01914fa16d40868ab50d662adc2568aa0817316d40868ab50a7e00648a284e701361ebc5448121153902d653e89951a3d02a653e80331a3d029653e86b71569028640889c8813719f42ab83f3124a197400c84f70136451400c83bf124a028402985ab1baa45e480a40a180320efc2738757124a02844fc87b918b9028600c83bf09ce249402985ab03e227240508139097203d427d8ab0814316dc1c890a522f2386204dca89155a00641df8757124a07a402e82ef13f20bdc02985ab056e1f847124093955e249454e8a8900ba3c02048c12115122494029805d145200cc55791691215020e0418aca811313dc49240838d0222da03fca29155e14f42d0807f0f6a)) (q (ReplayFast.packedGroup 6 0x43ec6948a050b461b840498bb30b323d847e681331bd9024e2c881ff043e262a03cd0330b3201de5d980478aa207fc23c40438056001401b890f043a0b2c027806b08361ae45dd8a67043e455201bc055063e00ac5b282dd06de139c00286630d0200dc2eb885d0a8a3cf434c83b722f212f40f482ff03fe1f4c00c82cb00d604ac906892d06f600fc3c687910e3e1cfc1d188a91236256c2cd90d6806f00ac10e8005008600dc5308bb3175e0854161859b206643ec1658fcd00ee2c5201bc0e500aa010c02380370112006403b81e906de198c2ed80e705ba448c27386810a4e196c29d807902420cc41db89f5125901e633182dd0d0201d4025407786de0b748918b65000a039433184b702d20a7c1e5886701dd011e015821d000a0b2c035803f0b3240cc10a8594808700ac10e800504c60b2c02181cb008e01ac01a8bbb134e0252035c2c3057e27a201ac59903960014165831f1fa2087c03c81f10069011e0e582cb14c22ebc58a82a722a9010e002826300aa00ac5b284e70d02010c085810500320704362878d0de6200c35c89608087099400d402b85ba016403580430056072c02380e5096e01da015c04300d6039404984b7009e00ac03bc68101ca015403b82dd027605c4886850305c500ae5b2826d02c607e40b8802a8127010c02a86550d02039403b86630b52011e219826c808701ac34080e5235e2d9416e80050cc6196c68783d901260484095804305fe14b40e580472252029410f85b1162a0b0c4be89a10b4a4762023c1cb235e262c10f85b1162a25f44d085a5023e3d443578f608087039402a91af067e1a0403b801900d6198c16e865b0126048468781b90a9a2d941b784e7000a09b402182b921f60b2c55c8283041a194434c815706f6058c4db852108be0edc453892d0eb20e8a021c0e500aa46bc340806b0cc60b7432d8093024204ac687854d008e010c8bc870703960d3a023c6810cc6343c02a80e5235e01dc00c806b05ba196c13681e916ca024c0dc80b1024204ac2a684e7000a107c884804701e60d440b1873104e6229c401809513562f044618b5a812b16948e3409380aa0394340866305ba01dc03e40758fc201d203ec7e105c501de5b282dd06de198c2808505001e0c12035d1af05ba0154273800501ca198c340867d0a8644fc32d804f09220cf41bd806b01120062035c33f0d7227a44d5821f057e03e468083a280b3198c05d4055a28a039201fc6b9177500d662587bd0e42091c10a90d88063198c0938a2d05020d42003cbaf134a1d345304005800a001c07283d9228a022401882890c1a281c6fb4031806a3b8c01a80e500fa048434a803f06de1a5c28880312306118a018c07d01ca01ac5ef83d9006a1a548c48855083e00fc8a2836f125247948bf82fd043a022400281cb0062001c02c816f00ee015447f407d81ca45141ec803505ea479434b8695011200c43318681001e012c2978ec51dc643f403a845d07c900d601a803f80d6001404a922f105500d634080e50126198c34c8005000e0f648a28089140e01ac8f2803505ba0ed400d4035843a00140e5806b23ca00c4003917f006a029403c807d007e0c3a03cc0791211029605280b71f8e08dc7e640b7844e08847e840a59f863f041168fc48127001400380e507b245140448a0700d647941348093024226640358031000a1baa049c06b006200143758031009603941ec8693228a022400281cb1252462c31e90fd00ea080413b8b1502be16ac06c4089a2ba1404007406b81ca001c1ba85e10542033c30886ca807f166458a4031974a00c41ba80070bba0a846408611146d00c60729145000e17742b9917918ee08745cc85490cae14ec00281cb0e9609a45d282b917be320438485eb019a00c4494803f131622b402a8011121209442dd87d50e4a32ac63e8227044a37f202ac98b061e0c4404482270af608cc6e6403f8bba15cc5cc86570a9200c48bc84e70a7631dc3a583d301261b0c07a8573076e072c4c588ad014a0c3c02a803f00d6275a052c011128a029425a40938bba15cc8bc83b709ce2e6429d8c770e961fc4090809312b200444a48945226202963c687010b76094448440938396262c02a808980d601e63fb89d080d715e40998dd90cd6370a02ac30f042a28ec0df90b880630dbc00d9123004f0f4c42b4005800e009c00284bf18ee0c2a002c031004e0ddc195800701ca198c34086930baa4514273806b009e01548bf8929006a017472091790c7604843068079060e03d488481a1071e14440a98f1b2306196c29d80810112024c002811f147e28f45198a350b320972002c00501a22b72049c39b0c0a272a044c089012601f41cd811f14c2166453140938126047c4e040938c0a2762044c089137e271418089de811302dc049801080f3009c1958e4106ee0f6417c9109034901ae03c80a480ab001c01a8155109e087201ac633113d00c6018863d06ee001c183801b004e2fcc65d922f02b500c6340837701ca198c34c851d07b2009c19582f914124794092804f071e00c4906402786ee001c01380b9058e001c2f082a10e1218d2018c12112c9009e072800706ee178415084bf0d0200c465a832b2372006c183898f113e0b7c17083890bd6335c09381cd04ae009c1f9808106223aa43118673131624bc01a878f0032) (q (ReplayFast.packedGroup 6 0x156001862901162a54422805511ba016402b86b310d5015e02b8d4a80b31784045806500d2019c19d8591015e3ecc142863c80af01940348063117a006454683c316f9015646e8a95000618a4422806500d2019c43c88bd0022006438c8356809b45dc025cf1b09c9006e43c80098d662372001c1830312063c042808b06f219740b98061005a012c34c829505260a2c004800303360a7418483b30dea003a001c06900ce41847e7819b00d2019c78a80031a0604f46fc400985160a4c030806900ce00242818beb03360a7400d90611e2a3f3c7b2812f0005006e1d68e0680130a2c14980610012066c14e83ad08390026034806720c23c547e79073027e066c001c06900ce3c5404b800900060264174800500361c3c1c8839920d9012e314921b0d0a09bc314917500d2019c6308cf30f0a115467b40498ce60124483402185ba0082024c5cf021a19cc0248a1f055a11041c74049a33e19cc4838673143e001404181f70ce61b1c08685d501920b4c35b86ab196a2c12023c0fb12bd010e2bd909a80831a14636403d800a01fa01bc3ab08e60fc201ac005068500a62808005219d005e01485db0aa6005a018c5db040a077400bc261002d00ae05e80c31c11005e2e691f30ba1005610e82b48027045412b91091ab5001e8928110800b039400b821d002a001c02a800516122c0c4988a3b160a01e419782150002022400c802b009604840098af08057014c1df91cc802f0054003805509ce001407286630d0246bc5848b030b4a005c1ec808911320064583853f005607a417b8c710f661eec389803115e2140c02587e100ba014c0e34031800a2c242d28a3b01ca19c424987af195a1ab456f898905b212dc692402b81ca22645838a3b065e00145848b030b4a09b407a82fd05f248a427d804b02422bc408f84931ec23d441ac82250df2053a00bc0e50cfa401410580e514760cbc0028b091606169443a84e7011245bc00c826d01ea0bf417c922900b22c1c29f84fb00960484578811f0ce2124c62f8f511ece32641ac878d0f0e07d40f881eb07721be43a187950e021ab40a6814f062a136c16c82db017a06ac157825505610056003805509ce0394340893114760cbc00a867d0a86022400c8017041645bc8d58efd04da160430086c5024221ec3c38af100221d0408f867107a9005e6968015802a001c002821d161228ec582859b042a011c81982c113a100560028015227e0b2a00ac00700aa001410e82cb03fe2c141658b091a663cf48bc8b070bda0a32003c0050056001c00a82cb1a5207fc1c784e10df63cf430d4015800e00ac02a800501ca24a400a821d002e19f4023806b0062055417f88f9229900c6002917910ba245200bc0e5002a01540158007000a1a040e581cd25120bb405389151322140c020401581ca015401580070022139c33e8089003234b407280050bc644fc2a1867d0d0245bc13686c50f0e1ae464687470936299a003c02b00aa001407283d9125200548a680350062001c02e910702420352003d16f05fe00141888017069e0b2c6949151231600dc03c80070b322eea01bc1f905ee0bfc331868100920d2c4c84035800a00ac008805507b200548a682ff125243ec884838f22de04dc1be8a6714c20b0c2d28044806303941ec801505fe001401580550112453417b82fb1252198c340803104ae00d434c8295041a04b41a740358d02147c09d833080630bdc17f82fb01ca015404486810a22206409d833100ba441c09091ac802b00ac0188015006a095c884803706ee14541708306806f00c410e8015006a442401b80a5000a229a01bc005140900d610e802b000a055487d82cb13160dd418382e115721454453401581ca0f6402a80890cc61a0417c807d07b20be40728031043a0154044802b000a1a040908015006a035488340358cc6055487d82cb0f3604ec20f401587b200c4331868101ca015417e8089140e1b9c00a85550b5100560e58031043a001400a88a7131500560e583d90062087400282572252029400a89a7162a01ac01a403181ca0f640158011235e09b4018804d221244a402e91070242029c1c780370b1a029429685b1007a0df44be403187b2039413691af00aa022400c802b0022139c00286810062012c0908043113e161c36287870e821ae4533883d1711010e07283d9005600c402581210372264201bc0e504da03d48d780550112006418f802b09ce0014340889f0b0e1b143c886fd029e1ae433a8a668063039413682f900aa0224331868107e601d2015c0e50cfa00ac10e8005006e010c03b803121f6281402b859103fe0a34480898a80af015416e802b01ca00dc00280311a52168c3708a0521f601dc3318681010201e41888331052e046409088e8806301dc161804304e200ac00280e5006e243c02a821d069a011c0408079006245e412b82cf2212422c8418ec71ed63f444e3812f037e1b5c78b805705fe2fdc14c8be91f6d00c610e815505fe00c402240798b3616945d7403185ba00c40954077808600ac10e8005012601dc002802b043a015407280431776299c10a809300f200dc5e0895b01120064487837b0b3202548bc910920a23f341e1821f096e2d6a04ac31f02aa08d46f682ff18e23c4c3d981310e820c52049c02b000a2eec533821512b6010c01b8055043a) (ReplayFast.packedGroup 6 0x2542005c023000217942a28543001600e48f0800508a60dd40ff84bf00b2330201cc02300021514005864f23c217941ba80391242116c66040018cbe0dc43ae803d0cae15146038001000a07fc25f87f310ae0e5479b403d8bca15b486481ff000247c402a845701dd008e23491e080030dc40258001004600f405484c70906320201ec3710096000401185e523be2892011c06f004600f2000c00100960dc402191350caa195c1ed40438002012c02185e50c79010e1b8828306ca19642728395145a0da201ec39509dd00060328d2d007a018c03285e5021a01840338e2b23c21b1c1a2850709d62ef400080432145019e1b885e50ada1d24277406583f646aa031c03d00960e5486483cd06e21a1432f91b3152e119454f80f10cb500f62f2865700c2234c3a4806100c61a1432f85430caa195c03281e3021a348c1b88c0708ca038c074804b122e1b0c01e86c704720d14478814701fa3c7a032c5430caa1a1432f81e3021a47845de8b43171625a453440638cae01846918371180e05a45534061872a012e0fd91ab1b0207ec8d58017021a1b1c025405993c6023a02bc0f702a101562f2854523f2098c3ef88d5171d01361418108807b0dc434288b4807718540868005068619f401d8f4f066a00f2025c345007b0244000403b8bba075c7a7821a8007000c8f4403983fe15ca018c1d1164900a60028394804b020c0028a6a8037149452c4017800a4782005c5dd1f1500261198f548007000c35b88788007002446e8003000a020a001c01b1086000c032806310f2005c39e870b001605fa00bc00b1915000e001881a8017001404180f71015002635988788007235c45e800b0012000c03280691046210c041819b01da0064546879f0e724462004c879000a0022005c01b0a22002c00b80030cba0194033802510fa0e3c37d80291072095c6d280311f2a032c0ef403180ce01947d8887d15ee0014340865d006248bc31e85dd0cf6078c35d803b06d900c6032806705963ebc1cc881d0582220a014c06700ca3ec443e86810b820ab40ca82cd1f2a3ebc1cc8878804b2bdc32e806500c619248bf85c90b8e2be454288e3010e18aa005c01700061974005917f0b8e1bec1ad8af88017005c0148af70d0219740b9809700c6019c288918322ee45845f984390fce133473780e30a3e067400581851d221ddc0978b1d0e221ba200bc0050d02000c32e8017004a000c002806500d2019c7d9917f0062066c0f3403180d201940338fb3000619247d58abd119601940348fbb0af63ef2014c0050d021974012c18d031e015a00bc06300d2019c75d88e504ce00948b040038cba01a403180670006005c01480311d76239401c85d30bf245840f0802501e2225c1374039802e000c01888e522ee00a4025800300c601a4018801711ca0e4c76891771cea00a476d805509ae3b5a018c0170cba00e457b8481072600c401e40398052005c001865d00c6019c01c8c2110fa01342ec85d303c21f9a026c06300ce0e4c75b806700c621f48bb8e6f1d7a013425784d700a900f601480170bf20e4c00180290bf201d446e40398052005c43085f90cba0e4c018c03117e63c6c52f8683013900c601485f9000601940318e891d1601ac73f4029802e000c32e8031005211fc39588db0a6200f429a40298cba01a40318c2f11ca45845f98f1b004a196c01c85310a6a00a400280588073018c03480671d76120c3b78039119500c62ec85e70a6a11fc62c4017896e1a14001865d0062005c57b8ea90fce098c030835f10f9005e1ca80030062463c00b86850cba01845808481251223740ad807506c612ca03ac06300ce3b0475e86a31d6d018618e833b12f6407467f87d10a8d00c60018063002e002c342806900ce3aec472836104c63b4401888dd0d423b6c8fe869f1dbd00c647283790cba0194034806300ce001490685d30df6148c2f5819b0d32061c74c8031100e201428b880e806301a4031812f027e39d426e8ed8802f1a14001865d00d2018c03380171d7623941b1836104c6062c76888110062018403a920d136a243a03ac06300d2187429a8edf1db601ae35188dc80c3005c342800311ca062c034806300ce3aec12f83790cba018403540318d0a000c472818b102201a403180671d760d840b4825f04c60d8c1bc865d00c202ac8dd803100d7283c02bc19b0d3100c6031806900c200c439488cb0c3200e651c821b1d6100c6034806311ca221474c84f5025214cc73a8edb106a04cc8838d68802f1a14001837900ae005c57b803108860e5401c81a11e6e14748274039831600e2018c481063a0cec21d84710061005e031806716020c740cb80170676098c8b791291ac23aac1178a871d69015e032806300ce22149448e7d04c62c0202ac86f11720dfc429400380ae015400280030c52022c1bc865d00ca01a403380590a3a46e4412828b1d523eca02cc06500d222f4008801901062a348a5872e80af0154001808501160184032806900ce01ac7548fb3050e0a1402b8fa109c23ed422282211f55015e001805500ae200c030808500d618a4045865d00ca01a40338ea91f660a2c8dc819500b101ae55d82e500f50166032806900ce3aa47d98f9d050a3ed41d0886b10e221b4256888080af0214045806100ca01a403385e108823aa47d982851029)))) (q (q (ReplayFast.packedGroup 6 0x40158af100ae24dc588811f0a7a08542cc803305ba0dbc01088bb1ec100ce34d8a8100160b6401940578bd6175431a40338cce00cc3a187e300562bc424b801280ab1d5c0314007800e0272026c7570ff1012e3ab8d2080671d5c18b401d803a163a004c3c9006604c4121800880934ac4567404780de006201fc023007d011601a8a948077006400b806715c10006000803a807b0b3c01d40398a0600ea01ac035013900de1a1809c8057048401d402186de0082014cba70075003601d8a9500022edc03f803b12be2a540008bb7005600e45af80290a3602545c6803701062c3402e8053009627b402a801100e22f144ca800d177e3d7c0e580771b7500ae01d8029012a00dc0418665152a00045db895f005602fc01e80530df200441b989af1ebe015a014c03b006e020c54a8001176e00640238028807b00ec0008bb7161a07540388bbf132a2f1201bc05d0006003c2db895f005f014c70c402b92be01e45c640298eae005c060401d843a40c4024401583e60cda007c0050722000e0018485001e00ec001801507d20b74342801d10f6017c014802b044a40640479014805700ec01482dd00061a1400a83e910f6017c02e8e2f1c4a00f471e4029803a000c00a805d044e08cc6e6807d0051000e001806d002a029402682ca805300ec02e83e905ba1a1443d805f1b95007601d801500ba0fa41b7802105ba2d9434280290056378c00e807d10f6017c6f0402b86de0084042808720a500a66f6802920a9000e01d801500ba0dbc16e83e900422d9411481550346003c001801d1bda00a60459058803b1a14042807d003a3782001c03b002a01741b7802102aa08a417f83c9001e13340d182dd000a22ec1f48b650d0a0ba400181cd10260d3c014822d046601f4701801d80be15a4022801d0ace0ebc322402982e61a1405480d70eee1bc48c2810301fe01ec0178e25003a0162001c01500ba0dbc010815504520bfc1e4800f099a0b7400288bb16ca02ac059839506ca435409b81690566007429a84e5086612845648a23065a04243d38065005202a40da80d70626000a014c08100fe01a200ac03b002a0dbc01082dd0d0a00140138b871176017400780a1039600ac000805f0052204c00c8b1500fe005c8418e2504564142014c02900da3cdc33c85270d821392015c36f05ba00540138b87001e133402e80051176008404c84e5231e00ac05282ca8057072c40983c90346087c03a802b014e02a43bb86f7163a1dc40578037042606a405140af9c6e08ac84340a98f523daa053cf612066415c0d48777057a2c74051409986de0b740028098804f009c01d401580760dbc01082dd0d0a0014242805d001e055404a81cb1316006405380011e7a34b4694861d0029029e02f8b1500fe005c1188e24814b0a0c036409d8cfa00ea04cc52721a900560e5898b002a3d7c289830e8087147c0214097930e17a204acc670075024604888028127451401d4089807619f48a28089068502460118d4a807b0fd401e408f87f600f2045c4010079021e20a803c810b101c01e405380a600f2040c5a1007901fe2d5803c80fb0fe401e407b878200f203cc4f1007901de1f3803c80eb16bc01e400785fe001a038c757042d0086002802080db00148ea40518eae0512025c757016900ee4838023143d00e61de803c804700e401185e100960312011c0510076001419a80350cfa008c03685991fed012e428800500960dc41a34039800a478401c406b8b3201c201cc03b000a3fdc01c8ff700a201b4035873b0de616645ee406b800a42247fb87570b9648240354073876e107a01cc1f32111008e01c802280df00e4039406d80722ef2035c039145d01a658786b317a1019e1dd803c80cb26e4239806c80c703e465684ed2285010e2ef8042805b0dd40fc8a06801b00340164061801a341202fc00d0fc1016e00686e280b300344914055801a1d72027c00d1a1501260068d0e808b003414b4043801a1a6201cc039216100760068706802f0efc01e4013864e005c0b6400d808a197c348868d0cc600341048a5703b2039a006c05900860114006868f0cbe1a4432e868d0cc6004c20c863d04ae0a8c233804f07160e9400e40138026050c0218045001a197c348865d0d1a198c665838b04ae0a8a009c0450d1e1a44330866300261a34006869100aa0a8c021865f0cba198c024405980ba011202ac257008b050402f8bf51a2e00341218cfc8087197433186c70282167c68b401d8cbe1974467400d808600743468691008a192c55c800d0b19013e32f865d0cc60e5a022c05f008a197c32e86630b5a3f8a024c38b1881011600e80438cbe198c10480df0225010602081e5243e2afa01ecc230ef600045a040398ce6287c024810d0c2a3b52019c3c9026226a402240238412016a000cba5000200ec95885dd004612c442e8f2c804f0bfc33e4023974a000401d839525622c9c0198bdf19022e7c0118f3d007a2834513803903fa0d9c0134023974a00045ef92b1190200ec1ca8b27173e151479e803d141a289c0fe8b870046034c32f83d707a22a94007403d84f2115c33e87b1192500e679e8001141a3cdc513402382121f7c027400b964229041c18a8080031794011801900020044005856d219207a40ff83b701060cd4904873d228a1c4c2738eef082e) (ReplayFast.packedGroup 5 0x14dc013801300363cd40988f8e804f01640e583770006023407a80070326009c02d82b480530004015808d20ba40cc0958f61026604c47e68f13039604740c9805a8013000c15c802701ea04ac00440198002016401b80170cce002c34d802b043a0854359805715e20064249811f16060dd429e85990afe00447b082d11175006602c800b0d662c0c04b89d0802f01940008037000a006402b8017127a291c4c6802b15e23d7c02a40178032005c01b80050b3200a448f8215043a00ba014c017006e00641748029005a086c0128037000a166410a802f9ebe072c7e64029800200dc00280570052156c4ba81bf005601544f04029800200dc00280571302270c0158c4b0672296a00cc067006e0064010c0010056003200cc037000a2f2400b803706ee00142cc853d000602340218063000200ac5c687af16bd005e01b8005177d003e0158000800700a4001400d800a015c00684ed0159003600680050c2d003600c893080070164000809300720114011800d001e005c02b803715e219a42498b031476047c0018b05132a2c1c29f8011004204ac6ce8d8b045a089c0368d8f0cf23622008c5b700220b641d8804c802f1acc007c059012201140118b0d00ae00040498045004600e45c68001001a024c022802300720054012827d001e177c0018bbf132a2f1429f80730096326c8b682d9009e31d2007c00d002a020c012804500462d7c1e18bef0f1a1e1c3798741132e000402c800d012601140118039023e20f45df80110c9a1a14095806f1b25003602280230159000e2ba8599042a08746f64001801a011401b8003000a000400b8041001e24cc49a8011127a014448c400f806e003c02e8041058a00040178377008601a401d80531c2100be0178041806e000c00285b6802f00dc00180050b6e00dc00280410002015c0388017007624cc2ef8d4f005d01c601b800500820004007805d00e20ddc02180691c224294029807f126501c6498802f800200dc007805d00a600bc0e5807f162a36da017c037001e0174017404b81f2012a028c00b00a100360228023001900ee044803a805b022401640078112001a037c089027501a604483e4801b1acc00640678c460112032c0590121018e0448a9a80bf1acc51e404b837e012a02cc00100890066044801909da2bc2013c3c9004e0552028c5990a7a014202bc08900310076005814b0bd61ccc00e40338042163a018c6b10d66290a005c6b3147617d42f885750d361acc01b80330006003c02e8031042a02041e786a3013e002c02986c11c8500c602e800f0006020449c8031005d00ce35985f1161200dc35985f50d36)) (q (ReplayFast.packedGroup 3 0x2e344608b5e801700fc04d40098002178433b4007800644a44154003806e000400482e900ca001c02289950046024c273802b0006023402b895f004a2e345e2827d092614fc008836f006617ac036824f23da1f3c3c58bef195a2d7c02189ae80131acc000801f000e011400e8065132a008c04984e70056000c046805715e219a42498a3b160e14fc008836f00da093c8f687cf0f162fbc6568adf00862622003c0070296005a003c017003e016400b8019000e166402f40078002005c00c821d005604ac0008059000600c401b800b00560024014822500260c44003896c8027000401b8003006200ac005869b2512) (q (ReplayFast.packedGroup 2 0x10640228007003a2b7c1e18bef195201ac7c1878d160a181c38085bf160d002612b8002800b1acc0008059000600140498257008a26540118047083200ac2ba8bb7098a2e3400a80070c9a00f40128b5f0012047c1e180490c0a31ac030843e800b0164000800b006e001402b80450056001c01086b3176e) (ReplayFast.packedGroup 1 0x350002000c01b805900ae0024002893116062c3451d800f001a2bc4095811f0126)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32727 : (runProg 6 (evenMask 217) (s32727,get4 s32727 0) p32727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h48 h64 h66 h76 h79 h84 h87 h91 h96 h99 h104 h109 h112 h116 h123
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32727 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3992 u76 76) u91 91),(R Z7520 u116 116),(R u1 Z3 1)⟩,⟨(R (R Z911 u66 66) u84 84),(R Z5351 u96 96),(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨Z1825,(R Z6004 u99 99),Z1825,Z1825⟩,⟨Z2849,Z6830,Z2849,Z2849⟩⟩,⟨⟨Z270,(R Z4455 u96 96),Z7706,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5517 u96 96),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6248,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6924,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z462,(R Z4745 u76 76),Z462,Z462⟩,⟨Z1331,(R (R Z5631 u96 96) u109 109),Z1331,Z1331⟩,⟨Z2271,(R Z6508 u99 99),Z2271,Z2271⟩,⟨Z3443,Z7073,Z3443,Z3443⟩⟩,⟨⟨Z679,(R Z4965 u91 91),Z679,Z679⟩,⟨Z1560,(R Z5795 u109 109),Z1560,Z1560⟩,⟨Z2632,Z6742,Z2632,Z2632⟩,⟨Z3691,(R Z7267 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4226 u48 48) u112 112),Z7568,(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R Z5419 u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6056,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R Z2877 u87 87),(R Z6858 u104 104),(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4563 u48 48) u112 112),(R Z7757 u116 116),(R u7 Z315 7)⟩,⟨Z1127,(R (R (R Z5559 u48 48) u109 109) u112 112),Z1127,Z1127⟩,⟨(R u121 Z2123 121),Z6316,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3221 64),Z6950,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z514,(R (R Z4813 u76 76) u96 96),Z514,Z514⟩,⟨Z1395,(R Z5649 u96 96),Z1395,Z1395⟩,⟨(R (R Z2396 u109 109) u112 112),Z6592,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3515,(R Z7135 u116 116),Z3515,Z3515⟩⟩,⟨⟨Z702,(R (R Z5022 u48 48) u112 112),Z702,Z702⟩,⟨(R u64 Z1626 64),(R Z5826 u109 109),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u20 Z2676 20),Z6764,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3738,Z7314,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4342 u48 48) u91 91) u112 112),Z7594,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z988 20),(R (R Z5439 u91 91) u96 96),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R Z1921 u109 109),Z6114,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u57 Z2941 57),(R Z6879 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4640 u109 109),(R (R Z7824 u99 99) u104 104),(R u7 Z341 7)⟩,⟨(R u20 Z1195 20),Z5583,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2177,(R Z6376 u99 99),Z2177,Z2177⟩,⟨Z3321,Z6981,Z3321,Z3321⟩⟩,⟨⟨Z560,(R (R (R Z4852 u48 48) u76 76) u112 112),Z560,Z560⟩,⟨(R u20 Z1412 20),(R (R Z5690 u48 48) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u57 Z2518 57),(R Z6668 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,Z7191,Z3572,Z3572⟩⟩,⟨⟨Z779,(R (R (R Z5215 u48 48) u91 91) u112 112),Z779,Z779⟩,⟨Z1727,(R (R Z5847 u48 48) u112 112),Z1727,Z1727⟩,⟨Z2748,(R Z6791 u116 116),Z2748,Z2748⟩,⟨Z3786,Z7398,Z3786,Z3786⟩⟩⟩,⟨⟨⟨Z194,Z4411,Z7637,Z194⟩,⟨Z1056,(R (R (R Z5488 u48 48) u91 91) u112 112),Z1056,Z1056⟩,⟨(R Z1973 u104 104),Z6188,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6898,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4683,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z5602 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2239 u99 99) u123 123),(R Z6424 u99 99),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3384,Z7037,Z3384,Z3384⟩⟩,⟨⟨Z621,(R Z4889 u76 76),Z621,Z621⟩,⟨Z1487,Z5741,Z1487,Z1487⟩,⟨(R (R Z2585 u54 54) u58 58),Z6719,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3633,(R Z7225 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z851 65),Z5284,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u66 66),Z5872,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u126 Z2813 126),Z6810,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3833,(R Z7484 u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4022 u48 48) u76 76) u112 112),Z7531,(R u1 Z12 1)⟩,⟨(R (R Z916 u66 66) u84 84),(R (R Z5366 u48 48) u112 112),(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨Z1829,Z6020,Z1829,Z1829⟩,⟨Z2853,(R Z6837 u116 116),Z2853,Z2853⟩⟩,⟨⟨Z289,(R Z4484 u109 109),(R Z7724 u104 104),Z289⟩,⟨Z1109,(R (R Z5525 u48 48) u112 112),Z1109,Z1109⟩,⟨(R Z2052 u48 48),Z6264,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 Z3198 126),Z6929,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z476,(R (R (R Z4777 u48 48) u76 76) u112 112),Z476,Z476⟩,⟨Z1340,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1340,Z1340⟩,⟨(R (R Z2290 u76 76) u112 112),Z6532,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3454,(R Z7080 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z683,(R (R (R Z4984 u48 48) u96 96) u112 112),Z683,Z683⟩,⟨Z1574,(R (R Z5799 u48 48) u112 112),Z1574,Z1574⟩,⟨(R (R (R Z2660 u99 99) u116 116) u123 123),Z6750,(R (R (R Z2660 u99 99) u116 116) u123 123),(R (R (R Z2660 u99 99) u116 116) u123 123)⟩,⟨Z3708,(R Z7278 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4236,(R Z7576 u116 116),(R u65 Z33 65)⟩,⟨(R u20 Z975 20),(R (R (R Z5424 u48 48) u91 91) u112 112),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1879,Z6070,Z1879,Z1879⟩,⟨(R u64 Z2886 64),(R (R Z6864 u99 99) u104 104),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4594 u48 48) u112 112),(R Z7781 u99 99),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5563 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R Z6332 u104 104),Z2145,Z2145⟩,⟨(R (R Z3259 u123 123) u128 128),Z6958,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4824 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u20 Z1399 20),(R (R Z5656 u48 48) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2425 u48 48),Z6620,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3527,Z7146,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5038 u48 48) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5832 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u20 Z2681 20),(R Z6772 u99 99),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3753,(R Z7325 u99 99),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4352 u91 91),Z7599,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z994 20),(R (R (R Z5447 u48 48) u91 91) u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1925,Z6130,Z1925,Z1925⟩,⟨(R u121 Z2950 121),Z6885,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4654 u48 48) u112 112),(R (R Z7830 u99 99) u116 116),(R u71 Z361 71)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R Z5589 u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2187,(R Z6384 u104 104),Z2187,Z2187⟩,⟨Z3337,Z6992,Z3337,Z3337⟩⟩,⟨⟨Z564,(R (R (R Z4869 u48 48) u76 76) u112 112),Z564,Z564⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z5699,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R u121 Z2542 121),(R (R Z6684 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3591,Z7203,Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z5228 u48 48) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1739,(R (R Z5851 u48 48) u112 112),Z1739,Z1739⟩,⟨Z2764,Z6796,Z2764,Z2764⟩,⟨Z3795,Z7413,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4420,Z7652,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u87 87),(R (R (R Z5492 u48 48) u91 91) u112 112),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨Z1977,Z6200,Z1977,Z1977⟩,⟨(R u57 Z3030 57),Z6902,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4700,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,(R (R Z5609 u96 96) u109 109),Z1288,Z1288⟩,⟨Z2244,(R Z6444 u116 116),Z2244,Z2244⟩,⟨Z3390,(R Z7051 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z631,(R Z4901 u76 76),Z631,Z631⟩,⟨Z1497,Z5759,Z1497,Z1497⟩,⟨Z2605,Z6725,Z2605,Z2605⟩,⟨Z3644,Z7242,Z3644,Z3644⟩⟩,⟨⟨Z864,(R (R Z5295 u48 48) u112 112),Z864,Z864⟩,⟨Z1779,Z5968,Z1779,Z1779⟩,⟨Z2821,Z6814,Z2821,Z2821⟩,⟨Z3840,Z7492,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4040 u76 76),(R Z7539 u99 99),(R u1 Z16 1)⟩,⟨(R u20 Z922 20),(R (R Z5397 u48 48) u112 112),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,⟨Z2859,Z6848,Z2859,Z2859⟩⟩,⟨⟨(R Z296 u66 66),Z4496,(R Z7736 u104 104),(R Z296 u66 66)⟩,⟨Z1115,Z5537,Z1115,Z1115⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z6934,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R (R Z4792 u48 48) u76 76) u112 112),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1352,(R Z5639 u96 96),Z1352,Z1352⟩,⟨Z2310,(R Z6550 u104 104),Z2310,Z2310⟩,⟨Z3471,Z7098,Z3471,Z3471⟩⟩,⟨⟨Z689,Z4993,Z689,Z689⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),Z5812,(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R (R Z2665 u99 99) u123 123),Z6755,(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,⟨Z3715,Z7293,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4286 u48 48) u112 112),Z7582,(R u1 Z38 1)⟩,⟨(R u20 Z979 20),(R (R Z5431 u91 91) u96 96),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1894,(R Z6082 u104 104),Z1894,Z1894⟩,⟨(R u64 Z2898 64),(R Z6868 u99 99),(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),Z4602,(R Z7799 u99 99),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u7 Z1145 7),(R (R Z5568 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2160 u58 58),Z6352,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z6965,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z548,(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),Z548,Z548⟩,⟨(R u20 Z1403 20),Z5669,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R Z6634 u99 99) u104 104),(R (R (R Z2449 u79 79) u109 109) u112 112),(R (R (R Z2449 u79 79) u109 109) u112 112)⟩,⟨Z3534,(R Z7158 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),Z5047,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R Z5839 u48 48) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2686 20),Z6779,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3763,Z7334,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4380,(R Z7610 u116 116),(R u20 Z158 20)⟩,⟨Z1032,(R Z5463 u91 91),Z1032,Z1032⟩,⟨(R (R Z1945 u46 46) u54 54),Z6148,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6889,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4662 u48 48) u112 112),(R (R Z7846 u104 104) u116 116),(R u71 Z366 71)⟩,⟨Z1235,(R Z5593 u96 96),Z1235,Z1235⟩,⟨Z2196,(R Z6394 u116 116),Z2196,Z2196⟩,⟨Z3353,Z7003,Z3353,Z3353⟩⟩,⟨⟨Z572,(R (R (R (R Z4876 u48 48) u76 76) u109 109) u112 112),Z572,Z572⟩,⟨Z1461,Z5723,Z1461,Z1461⟩,⟨(R u121 Z2550 121),Z6708,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3610,(R Z7213 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5240 u48 48) u96 96) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z5856,Z1744,Z1744⟩,⟨Z2770,(R Z6801 u104 104),Z2770,Z2770⟩,⟨Z3806,(R Z7442 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4439 u96 96) u109 109),Z7666,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z5505 u91 91),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z6216 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6906,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4711,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R (R Z5618 u48 48) u96 96) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2251,(R Z6468 u99 99),Z2251,Z2251⟩,⟨Z3424,Z7059,Z3424,Z3424⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R (R Z4930 u48 48) u112 112),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u126 Z1535 126),(R (R Z5770 u48 48) u112 112),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2611,Z6732,Z2611,Z2611⟩,⟨Z3651,Z7253,Z3651,Z3651⟩⟩,⟨⟨(R u20 Z877 20),Z5301,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1791,Z5984,Z1791,Z1791⟩,⟨Z2830,Z6818,Z2830,Z2830⟩,⟨Z3861,Z7500,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4094 u48 48) u112 112),(R (R Z7550 u99 99) u116 116),(R u65 Z25 65)⟩,⟨(R (R (R Z964 u84 84) u87 87) u91 91),(R (R Z5401 u48 48) u112 112),(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z1859,Z6046,Z1859,Z1859⟩,⟨(R Z2873 u87 87),(R Z6854 u116 116),(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨(R u7 Z308 7),Z4536,Z7744,(R u7 Z308 7)⟩,⟨Z1123,(R (R Z5544 u48 48) u112 112),Z1123,Z1123⟩,⟨(R u57 Z2099 57),Z6300,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6940,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z496,(R (R (R Z4800 u76 76) u91 91) u96 96),Z496,Z496⟩,⟨Z1364,(R Z5645 u96 96),Z1364,Z1364⟩,⟨(R (R Z2320 u46 46) u61 61),Z6572,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z7128,Z3503,Z3503⟩⟩,⟨⟨Z696,Z4997,Z696,Z696⟩,⟨Z1614,(R (R (R Z5819 u48 48) u109 109) u112 112),Z1614,Z1614⟩,⟨(R u20 Z2670 20),(R Z6759 u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3722,Z7299,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4304,(R Z7590 u99 99),(R u1 Z42 1)⟩,⟨(R u20 Z984 20),(R (R (R Z5435 u91 91) u96 96) u109 109),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1903,(R Z6094 u116 116),Z1903,Z1903⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6874 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),Z4619,(R (R Z7818 u99 99) u104 104),(R u7 Z337 7)⟩,⟨Z1182,Z5577,Z1182,Z1182⟩,⟨Z2164,Z6366,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6975 u99 99),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z554,(R (R Z4835 u76 76) u96 96),Z554,Z554⟩,⟨(R u20 Z1408 20),(R Z5684 u109 109),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z6648 u99 99) u116 116),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3566,Z7175,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),Z5055,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1720,(R (R Z5843 u48 48) u112 112),Z1720,Z1720⟩,⟨(R (R Z2740 u54 54) u61 61),Z6785,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3780,Z7367,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z4396 u48 48) u112 112),(R (R Z7625 u104 104) u116 116),(R (R Z189 u66 66) u76 76)⟩,⟨Z1046,(R (R (R Z5474 u48 48) u91 91) u112 112),Z1046,Z1046⟩,⟨Z1957,Z6168,Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z6894 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4668 u48 48) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5597 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z6408,Z2212,Z2212⟩,⟨Z3373,Z7023,Z3373,Z3373⟩⟩,⟨⟨Z609,(R (R (R Z4885 u48 48) u76 76) u112 112),Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5734 u48 48) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2576,Z6715,Z2576,Z2576⟩,⟨Z3616,Z7218,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5261 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z5866,Z1752,Z1752⟩,⟨(R u126 Z2806 126),Z6806,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3823,(R Z7461 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z265,(R (R (R Z4443 u48 48) u96 96) u112 112),Z7693,Z265⟩,⟨Z1088,(R Z5512 u96 96),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z6236,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3095 u58 58),Z6918,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z453,(R (R Z4738 u76 76) u96 96),Z453,Z453⟩,⟨Z1317,(R Z5624 u96 96),Z1317,Z1317⟩,⟨Z2258,(R Z6488 u116 116),Z2258,Z2258⟩,⟨Z3433,Z7068,Z3433,Z3433⟩⟩,⟨⟨Z657,Z4946,Z657,Z657⟩,⟨(R u126 Z1546 126),Z5786,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2620,Z6737,Z2620,Z2620⟩,⟨Z3675,Z7262,Z3675,Z3675⟩⟩,⟨⟨Z895,(R (R Z5333 u48 48) u112 112),Z895,Z895⟩,⟨Z1821,Z5996,Z1821,Z1821⟩,⟨Z2842,Z6823,Z2842,Z2842⟩,⟨Z3868,(R Z7510 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3996 u76 76),Z7522,(R u1 Z4 1)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R Z5356 u48 48) u112 112),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1826,Z6008,Z1826,Z1826⟩,⟨Z2850,Z6831,Z2850,Z2850⟩⟩,⟨⟨Z271,(R Z4459 u96 96),(R Z7710 u116 116),Z271⟩,⟨Z1103,(R Z5518 u96 96),Z1103,Z1103⟩,⟨(R u71 Z2023 71),Z6252,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6925 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z463,(R Z4746 u76 76),Z463,Z463⟩,⟨Z1336,(R (R (R Z5632 u48 48) u96 96) u112 112),Z1336,Z1336⟩,⟨Z2276,Z6512,Z2276,Z2276⟩,⟨Z3445,Z7074,Z3445,Z3445⟩⟩,⟨⟨Z680,Z4968,Z680,Z680⟩,⟨Z1566,(R (R Z5796 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2634,(R Z6743 u104 104),Z2634,Z2634⟩,⟨Z3692,Z7271,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4227 u48 48) u112 112),Z7569,(R u65 Z30 65)⟩,⟨(R u20 Z972 20),(R Z5420 u91 91),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6060,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2878,Z6860,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4564 u48 48) u112 112),(R Z7764 u116 116),(R u7 Z316 7)⟩,⟨Z1128,(R Z5560 u109 109),Z1128,Z1128⟩,⟨(R u121 Z2125 121),Z6318,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R Z6952 u99 99),Z3231,Z3231⟩⟩,⟨⟨Z515,(R (R Z4818 u76 76) u109 109),Z515,Z515⟩,⟨(R u20 Z1396 20),(R Z5650 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2401,(R Z6596 u116 116),Z2401,Z2401⟩,⟨Z3517,Z7137,Z3517,Z3517⟩⟩,⟨⟨Z703,(R (R (R Z5029 u48 48) u109 109) u112 112),Z703,Z703⟩,⟨(R Z1627 u30 30),(R Z5828 u109 109),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2678,Z6766,Z2678,Z2678⟩,⟨Z3739,Z7320,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4343 u48 48) u91 91) u112 112),(R Z7595 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z989 20),(R (R Z5440 u91 91) u96 96),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1922 u109 109),Z6120,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u57 Z2945 57),(R Z6881 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4646 u109 109),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u7 Z342 7)⟩,⟨(R u20 Z1200 20),Z5585,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2180,Z6378,Z2180,Z2180⟩,⟨Z3326,Z6983,Z3326,Z3326⟩⟩,⟨⟨Z561,(R Z4857 u76 76),Z561,Z561⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R (R Z5691 u48 48) u112 112),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u91 91) u96 96)⟩,⟨(R u121 Z2535 121),Z6672,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3574,Z7192,Z3574,Z3574⟩⟩,⟨⟨(R Z780 u48 48),(R Z5221 u91 91),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1729,(R (R Z5848 u48 48) u112 112),Z1729,Z1729⟩,⟨Z2757,Z6793,Z2757,Z2757⟩,⟨Z3787,Z7400,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4412,(R Z7641 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R (R (R Z5489 u48 48) u91 91) u112 112),Z1058,Z1058⟩,⟨(R Z1974 u104 104),Z6192,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6899 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4684,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R Z5603 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2240 u99 99) u123 123),Z6428,(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3385,Z7040,Z3385,Z3385⟩⟩,⟨⟨Z623,(R Z4892 u76 76),Z623,Z623⟩,⟨Z1490,Z5750,Z1490,Z1490⟩,⟨(R (R Z2586 u54 54) u58 58),Z6720,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3635,Z7227,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5285 u48 48) u109 109) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1763 u66 66),Z5956,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u126 Z2815 126),(R Z6811 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3835,(R Z7486 u116 116),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4023 u48 48) u76 76) u112 112),(R Z7532 u99 99),(R u1 Z13 1)⟩,⟨Z917,(R (R Z5375 u48 48) u112 112),Z917,Z917⟩,⟨Z1830,(R Z6022 u116 116),Z1830,Z1830⟩,⟨Z2854,(R Z6841 u99 99),Z2854,Z2854⟩⟩,⟨⟨Z293,(R (R Z4486 u48 48) u112 112),(R (R Z7725 u104 104) u116 116),Z293⟩,⟨Z1112,Z5531,Z1112,Z1112⟩,⟨Z2053,(R Z6268 u99 99),Z2053,Z2053⟩,⟨(R u126 Z3199 126),Z6931,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z485,(R (R Z4784 u76 76) u91 91),Z485,Z485⟩,⟨Z1346,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1346,Z1346⟩,⟨(R (R Z2291 u76 76) u112 112),Z6536,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3456,Z7086,Z3456,Z3456⟩⟩,⟨⟨Z685,(R Z4986 u96 96),Z685,Z685⟩,⟨Z1577,(R (R Z5800 u48 48) u112 112),Z1577,Z1577⟩,⟨(R (R Z2661 u116 116) u123 123),Z6751,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3710,(R (R Z7285 u104 104) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4239,Z7578,(R (R u65 Z34 65) u66 66)⟩,⟨(R u20 Z976 20),(R Z5426 u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1885,(R Z6076 u99 99),Z1885,Z1885⟩,⟨(R u64 Z2887 64),(R Z6865 u99 99),(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4595 u48 48) u112 112),(R (R Z7789 u104 104) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5565 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,Z6340,Z2151,Z2151⟩,⟨(R (R Z3260 u123 123) u128 128),Z6959,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z4825 u76 76),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1400,Z5660,Z1400,Z1400⟩,⟨(R Z2426 u48 48),(R Z6622 u116 116),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3530,(R Z7147 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5039 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5834 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u20 Z2682 20),Z6773,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3754,Z7326,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4360 u91 91),Z7602,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z995 20),(R Z5453 u91 91),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1928,Z6136,Z1928,Z1928⟩,⟨(R u121 Z2951 121),Z6886,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4655 u48 48) u112 112),(R Z7831 u99 99),(R u71 Z362 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z5590 u96 96) u109 109),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2188,Z6386,Z2188,Z2188⟩,⟨Z3339,Z6997,Z3339,Z3339⟩⟩,⟨⟨Z565,(R Z4870 u76 76),Z565,Z565⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5705,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u121 Z2544 121),(R Z6688 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3594,Z7204,Z3594,Z3594⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z5236 u96 96),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1740,(R (R Z5852 u48 48) u112 112),Z1740,Z1740⟩,⟨Z2766,Z6798,Z2766,Z2766⟩,⟨Z3801,Z7420,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4427 u96 96),(R Z7653 u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u87 87),(R (R (R Z5493 u48 48) u91 91) u112 112),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u7 Z1981 7),Z6204,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),Z6903,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4704,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R (R Z5610 u48 48) u96 96) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2245,Z6448,Z2245,Z2245⟩,⟨Z3413,Z7054,Z3413,Z3413⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z4921,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1498,(R (R (R Z5761 u48 48) u109 109) u112 112),Z1498,Z1498⟩,⟨(R Z2607 u116 116),(R Z6726 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3645,(R Z7246 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5296 u48 48) u112 112),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1787,Z5972,Z1787,Z1787⟩,⟨Z2825,Z6815,Z2825,Z2825⟩,⟨Z3841,Z7495,Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4064 u91 91),Z7540,(R u1 Z17 1)⟩,⟨(R u20 Z924 20),(R (R Z5398 u48 48) u112 112),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1836,Z6032,Z1836,Z1836⟩,⟨Z2862,(R Z6849 u99 99),Z2862,Z2862⟩⟩,⟨⟨Z297,Z4504,Z7737,Z297⟩,⟨Z1118,Z5538,Z1118,Z1118⟩,⟨(R u57 Z2086 57),(R Z6288 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),Z6937,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z491 u66 66),(R Z4795 u76 76),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1358,(R Z5640 u96 96),Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6554,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,(R Z7105 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z691,(R Z4994 u109 109),Z691,Z691⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5814,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2667,Z6756,Z2667,Z2667⟩,⟨Z3716,Z7294,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4287 u48 48) u112 112),(R Z7586 u116 116),(R u1 Z39 1)⟩,⟨(R u20 Z980 20),(R (R Z5432 u91 91) u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1895,(R Z6084 u104 104),Z1895,Z1895⟩,⟨Z2908,(R Z6869 u104 104),Z2908,Z2908⟩⟩,⟨⟨Z334,Z4603,(R (R Z7801 u99 99) u116 116),Z334⟩,⟨(R u7 Z1146 7),(R (R Z5569 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6354,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R Z6969 u116 116),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z551,(R (R Z4832 u76 76) u96 96),Z551,Z551⟩,⟨Z1404,Z5670,Z1404,Z1404⟩,⟨(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R Z6636 u99 99) u104 104),(R (R (R Z2450 u79 79) u109 109) u112 112),(R (R (R Z2450 u79 79) u109 109) u112 112)⟩,⟨Z3550,(R (R Z7165 u104 104) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),Z5048,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5840 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2687,Z6780,Z2687,Z2687⟩,⟨Z3775,Z7337,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4387,(R (R Z7613 u99 99) u104 104),(R u20 Z161 20)⟩,⟨Z1038,(R (R (R Z5466 u48 48) u91 91) u112 112),Z1038,Z1038⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6150 u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2960 121),Z6890,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4663 u48 48) u112 112),(R Z7849 u116 116),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R Z5594 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6398,Z2198,Z2198⟩,⟨Z3355,(R Z7007 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R Z4881 u76 76) u109 109),Z599,Z599⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5725 u48 48) u109 109) u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2551 121),(R Z6712 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3611,Z7215,Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),(R Z5241 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5858,Z1746,Z1746⟩,⟨Z2771,Z6803,Z2771,Z2771⟩,⟨Z3808,(R Z7451 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4440 u96 96) u109 109),Z7674,Z247⟩,⟨Z1077,(R Z5506 u91 91),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6224,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3071,Z6909,Z3071,Z3071⟩⟩,⟨⟨Z436,Z4724,Z436,Z436⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5619 u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2252,Z6472,Z2252,Z2252⟩,⟨Z3425,Z7060,Z3425,Z3425⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨(R u126 Z1536 126),(R (R Z5771 u48 48) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2612 u116 116),Z6733,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,Z7254,Z3663,Z3663⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z5314 u91 91) u96 96),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1818,Z5988,Z1818,Z1818⟩,⟨Z2832,Z6820,Z2832,Z2832⟩,⟨Z3862,Z7501,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4095 u48 48) u112 112),(R (R Z7559 u104 104) u116 116),(R u65 Z26 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5402 u48 48) u112 112),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6048,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R Z2874 u87 87),Z6855,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨(R u7 Z309 7),Z4539,(R Z7750 u99 99),(R u7 Z309 7)⟩,⟨Z1124,(R Z5551 u109 109),Z1124,Z1124⟩,⟨(R u121 Z2112 121),Z6304,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3211,(R Z6941 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z499,(R (R (R (R Z4806 u48 48) u76 76) u91 91) u112 112),Z499,Z499⟩,⟨Z1365,(R Z5646 u96 96),Z1365,Z1365⟩,⟨(R u126 Z2391 126),(R Z6576 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R Z7130 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z699,Z4998,Z699,Z699⟩,⟨(R u64 Z1615 64),(R (R (R Z5820 u48 48) u109 109) u112 112),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u20 Z2673 20),Z6761,(R u20 Z2673 20),(R u20 Z2673 20)⟩,⟨Z3727,(R Z7300 u99 99),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4308,Z7591,(R u1 Z44 1)⟩,⟨(R u20 Z985 20),(R (R (R (R Z5436 u48 48) u91 91) u96 96) u112 112),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1909,Z6098,Z1909,Z1909⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6875 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4622 u48 48) u109 109) u112 112),(R Z7820 u99 99),(R u7 Z338 7)⟩,⟨(R u20 Z1187 20),Z5578,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2166,Z6368,Z2166,Z2166⟩,⟨Z3317,Z6976,Z3317,Z3317⟩⟩,⟨⟨Z556,(R (R Z4836 u76 76) u96 96),Z556,Z556⟩,⟨(R u20 Z1409 20),(R (R Z5687 u48 48) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2507,(R Z6652 u99 99),Z2507,Z2507⟩,⟨Z3568,Z7179,Z3568,Z3568⟩⟩,⟨⟨Z758,(R (R Z5201 u48 48) u112 112),Z758,Z758⟩,⟨Z1723,(R (R Z5844 u48 48) u112 112),Z1723,Z1723⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6786 u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3782,(R Z7377 u99 99),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4400,(R Z7628 u116 116),(R (R Z190 u66 66) u84 84)⟩,⟨Z1047,(R Z5480 u91 91),Z1047,Z1047⟩,⟨Z1968,Z6172,Z1968,Z1968⟩,⟨(R (R u121 Z2964 121) u123 123),Z6895,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4670 u48 48) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),(R Z5598 u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2213,Z6410,Z2213,Z2213⟩,⟨Z3375,Z7024,Z3375,Z3375⟩⟩,⟨⟨Z615,(R (R (R Z4886 u48 48) u76 76) u112 112),Z615,Z615⟩,⟨Z1475,(R (R Z5735 u48 48) u112 112),Z1475,Z1475⟩,⟨(R (R Z2581 u54 54) u58 58),Z6716,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3619,Z7221,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5270 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z5867,Z1755,Z1755⟩,⟨(R u126 Z2807 126),Z6807,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3824,(R (R Z7469 u99 99) u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z267,(R (R (R Z4444 u48 48) u96 96) u112 112),(R Z7695 u116 116),Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5513 u96 96) u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6238,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),Z6919,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z456,(R Z4739 u76 76),Z456,Z456⟩,⟨Z1325,(R (R (R (R Z5625 u48 48) u96 96) u109 109) u112 112),Z1325,Z1325⟩,⟨Z2262,Z6492,Z2262,Z2262⟩,⟨Z3437,Z7069,Z3437,Z3437⟩⟩,⟨⟨Z663,(R Z4954 u91 91),Z663,Z663⟩,⟨Z1553,(R (R (R Z5789 u48 48) u109 109) u112 112),Z1553,Z1553⟩,⟨Z2623,Z6738,Z2623,Z2623⟩,⟨Z3677,(R Z7263 u116 116),Z3677,Z3677⟩⟩,⟨⟨Z897,(R (R (R Z5345 u48 48) u96 96) u112 112),Z897,Z897⟩,⟨Z1822,Z5998,Z1822,Z1822⟩,⟨Z2843,Z6826,Z2843,Z2843⟩,⟨Z3875,Z7512,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4007 u76 76),Z7525,(R u1 Z5 1)⟩,⟨(R (R Z914 u66 66) u84 84),Z5357,(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1827,(R Z6010 u104 104),Z1827,Z1827⟩,⟨Z2851,(R Z6832 u99 99),Z2851,Z2851⟩⟩,⟨⟨Z287,(R Z4460 u96 96),(R (R Z7716 u99 99) u116 116),Z287⟩,⟨Z1105,(R Z5520 u96 96),Z1105,Z1105⟩,⟨(R (R Z2024 u99 99) u104 104),Z6256,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6926,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z472,(R Z4747 u76 76),Z472,Z472⟩,⟨Z1337,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1337,Z1337⟩,⟨Z2282,(R Z6516 u104 104),Z2282,Z2282⟩,⟨Z3446,(R Z7075 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z681,(R (R Z4972 u48 48) u112 112),Z681,Z681⟩,⟨Z1568,(R (R Z5797 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2635,Z6745,Z2635,Z2635⟩,⟨Z3696,(R Z7275 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4228 u48 48) u112 112),Z7572,(R u65 Z31 65)⟩,⟨(R u20 Z973 20),(R Z5422 u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨Z2884,(R Z6861 u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z317 7),Z4570,(R Z7774 u116 116),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5561 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2131 u109 109),Z6328,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3257,Z6953,Z3257,Z3257⟩⟩,⟨⟨Z519,(R (R (R Z4819 u48 48) u76 76) u112 112),Z519,Z519⟩,⟨Z1397,(R Z5651 u96 96),Z1397,Z1397⟩,⟨Z2413,Z6600,Z2413,Z2413⟩,⟨Z3519,Z7142,Z3519,Z3519⟩⟩,⟨⟨Z704,(R (R Z5036 u48 48) u112 112),Z704,Z704⟩,⟨Z1659,(R Z5829 u109 109),Z1659,Z1659⟩,⟨(R u20 Z2679 20),Z6767,(R u20 Z2679 20),(R u20 Z2679 20)⟩,⟨Z3750,Z7322,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4348 u91 91),Z7596,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z990 20),(R (R Z5441 u91 91) u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1923 u109 109),Z6124,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u57 Z2946 57),(R Z6883 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4650 u48 48) u112 112),(R Z7827 u99 99),(R u7 Z343 7)⟩,⟨Z1206,(R Z5587 u96 96),Z1206,Z1206⟩,⟨Z2183,Z6380,Z2183,Z2183⟩,⟨Z3328,Z6986,Z3328,Z3328⟩⟩,⟨⟨Z562,(R (R (R Z4861 u48 48) u76 76) u112 112),Z562,Z562⟩,⟨(R (R (R Z1442 u84 84) u91 91) u96 96),(R (R Z5692 u48 48) u112 112),(R (R (R Z1442 u84 84) u91 91) u96 96),(R (R (R Z1442 u84 84) u91 91) u96 96)⟩,⟨(R u121 Z2538 121),(R Z6680 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,(R Z7200 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R Z783 u48 48),Z5226,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1734,(R (R Z5849 u48 48) u112 112),Z1734,Z1734⟩,⟨Z2758,Z6794,Z2758,Z2758⟩,⟨Z3789,(R Z7409 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4416,Z7646,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1067,(R (R (R Z5490 u48 48) u91 91) u112 112),Z1067,Z1067⟩,⟨Z1975,Z6194,Z1975,Z1975⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4688,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z5606 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6432 u104 104),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3386,Z7042,Z3386,Z3386⟩⟩,⟨⟨Z624,(R Z4896 u76 76),Z624,Z624⟩,⟨Z1495,Z5751,Z1495,Z1495⟩,⟨Z2592,Z6722,Z2592,Z2592⟩,⟨Z3641,Z7232,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5292 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u66 66),Z5960,(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R u126 Z2816 126),Z6812,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3837,Z7490,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4032 u76 76),(R Z7534 u104 104),(R u1 Z14 1)⟩,⟨(R u20 Z919 20),(R (R Z5383 u48 48) u112 112),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1831,(R Z6024 u116 116),Z1831,Z1831⟩,⟨Z2856,Z6844,Z2856,Z2856⟩⟩,⟨⟨(R Z294 u66 66),(R (R Z4487 u48 48) u112 112),Z7733,(R Z294 u66 66)⟩,⟨Z1113,(R Z5534 u109 109),Z1113,Z1113⟩,⟨(R Z2054 u48 48),Z6272,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u126 Z3204 126),Z6932,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R (R Z4786 u76 76) u96 96),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨Z1347,(R (R (R Z5637 u48 48) u96 96) u112 112),Z1347,Z1347⟩,⟨(R (R Z2294 u76 76) u112 112),Z6538,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3469,Z7096,Z3469,Z3469⟩⟩,⟨⟨Z686,(R Z4990 u96 96),Z686,Z686⟩,⟨Z1579,(R (R Z5801 u48 48) u112 112),Z1579,Z1579⟩,⟨(R (R (R Z2663 u99 99) u116 116) u123 123),Z6752,(R (R (R Z2663 u99 99) u116 116) u123 123),(R (R (R Z2663 u99 99) u116 116) u123 123)⟩,⟨Z3712,(R Z7288 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4243,Z7579,(R u1 Z36 1)⟩,⟨(R u20 Z977 20),(R Z5427 u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1888,Z6078,Z1888,Z1888⟩,⟨Z2888,(R Z6866 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4596 u48 48) u112 112),(R Z7792 u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z5566 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6348,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3261 u128 128),Z6960,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4826 u76 76) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1401,(R (R Z5665 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2427,Z6628,Z2427,Z2427⟩,⟨Z3531,(R (R Z7153 u99 99) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5040 u48 48) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5836 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2684 20),(R Z6774 u104 104),(R u20 Z2684 20),(R u20 Z2684 20)⟩,⟨Z3756,Z7329,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z141,(R Z4364 u91 91),(R Z7603 u116 116),Z141⟩,⟨(R u20 Z996 20),(R (R (R Z5457 u48 48) u91 91) u112 112),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1931,Z6138,Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z6887,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4658 u48 48) u112 112),(R Z7834 u104 104),(R u71 Z363 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2189,Z6390,Z2189,Z2189⟩,⟨Z3351,(R Z6999 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z569,(R Z4871 u76 76),Z569,Z569⟩,⟨Z1447,(R (R Z5710 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u121 Z2547 121),Z6692,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,Z7206,Z3595,Z3595⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z5237 u96 96),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1741,Z5854,Z1741,Z1741⟩,⟨Z2767,(R Z6799 u99 99),Z2767,Z2767⟩,⟨Z3803,(R Z7421 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4431 u96 96),Z7654,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,(R Z5502 u91 91),Z1074,Z1074⟩,⟨(R u7 Z1984 7),(R Z6208 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z6904,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4707,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5613 u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2246,Z6452,Z2246,Z2246⟩,⟨Z3415,Z7055,Z3415,Z3415⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z4926,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨Z1499,(R (R Z5768 u48 48) u112 112),Z1499,Z1499⟩,⟨(R Z2608 u116 116),Z6728,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3647,Z7248,Z3647,Z3647⟩⟩,⟨⟨Z873,(R (R Z5297 u48 48) u112 112),Z873,Z873⟩,⟨Z1788,Z5976,Z1788,Z1788⟩,⟨Z2826,(R Z6816 u116 116),Z2826,Z2826⟩,⟨Z3854,(R Z7496 u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4068,(R Z7544 u116 116),(R u1 Z18 1)⟩,⟨(R u20 Z926 20),(R (R Z5399 u48 48) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1837,Z6040,Z1837,Z1837⟩,⟨Z2865,Z6850,Z2865,Z2865⟩⟩,⟨⟨(R Z298 u66 66),(R Z4524 u109 109),Z7738,(R Z298 u66 66)⟩,⟨Z1119,Z5539,Z1119,Z1119⟩,⟨(R u57 Z2089 57),Z6292,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),Z6938,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R Z4797 u76 76),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1362,(R Z5643 u96 96),Z1362,Z1362⟩,⟨(R (R Z2318 u46 46) u61 61),Z6558,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3475,Z7112,Z3475,Z3475⟩⟩,⟨⟨Z692,(R (R Z4995 u48 48) u112 112),Z692,Z692⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R (R Z5817 u48 48) u109 109) u112 112),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1604 u79 79) u87 87) u91 91) u96 96)⟩,⟨Z2668,(R Z6757 u99 99),Z2668,Z2668⟩,⟨Z3718,Z7295,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4288 u48 48) u112 112),Z7588,(R u1 Z40 1)⟩,⟨(R u20 Z982 20),(R (R Z5433 u91 91) u96 96),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1897,Z6090,Z1897,Z1897⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6871,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4604,(R (R Z7810 u104 104) u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z5570 u48 48) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6360,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6972,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z552,(R (R Z4833 u76 76) u96 96),Z552,Z552⟩,⟨(R u20 Z1405 20),(R (R Z5673 u48 48) u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u112 112),(R Z6644 u99 99),(R (R (R Z2451 u79 79) u109 109) u112 112),(R (R (R Z2451 u79 79) u109 109) u112 112)⟩,⟨Z3563,(R Z7170 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),Z5050,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R Z5841 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,Z6782,Z2719,Z2719⟩,⟨Z3776,Z7347,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z163,(R Z4392 u109 109),(R (R Z7616 u99 99) u116 116),Z163⟩,⟨Z1041,(R Z5471 u91 91),Z1041,Z1041⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6152 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6892,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,(R (R Z4666 u48 48) u112 112),Z387,Z387⟩,⟨(R u57 Z1242 57),(R Z5595 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2200,Z6400,Z2200,Z2200⟩,⟨Z3359,Z7015,Z3359,Z3359⟩⟩,⟨⟨Z602,(R (R (R Z4883 u48 48) u76 76) u112 112),Z602,Z602⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5732 u48 48) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2556,Z6713,Z2556,Z2556⟩,⟨Z3613,Z7216,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R Z5242 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z5860,Z1749,Z1749⟩,⟨(R u126 Z2800 126),(R Z6804 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3809,Z7458,Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z262,(R (R (R Z4441 u48 48) u96 96) u112 112),(R Z7676 u116 116),Z262⟩,⟨Z1079,(R Z5509 u96 96),Z1079,Z1079⟩,⟨(R u7 Z1992 7),(R Z6228 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z3088 64),Z6911,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z440,Z4727,Z440,Z440⟩,⟨Z1315,(R Z5620 u96 96),Z1315,Z1315⟩,⟨Z2256,(R Z6476 u104 104),Z2256,Z2256⟩,⟨Z3427,(R Z7061 u99 99),Z3427,Z3427⟩⟩,⟨⟨Z653,Z4936,Z653,Z653⟩,⟨(R u126 Z1544 126),(R (R Z5772 u48 48) u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2613,Z6734,Z2613,Z2613⟩,⟨Z3665,(R Z7255 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u20 Z880 20),(R Z5315 u91 91),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1819,Z5990,Z1819,Z1819⟩,⟨Z2836,Z6821,Z2836,Z2836⟩,⟨Z3864,Z7503,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4203 u96 96),(R Z7562 u116 116),(R u65 Z27 65)⟩,⟨(R (R (R Z968 u84 84) u87 87) u91 91),Z5406,(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R (R Z1866 u99 99) u104 104),Z6050,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2875 u87 87),(R Z6856 u99 99),(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨(R u7 Z312 7),Z4543,(R Z7753 u99 99),(R u7 Z312 7)⟩,⟨Z1125,(R (R Z5552 u48 48) u112 112),Z1125,Z1125⟩,⟨(R u121 Z2117 121),Z6308,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3219 64),Z6946,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z500,(R (R Z4811 u76 76) u91 91),Z500,Z500⟩,⟨Z1366,(R Z5647 u96 96),Z1366,Z1366⟩,⟨(R u126 Z2393 126),Z6580,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3509,(R Z7132 u104 104),Z3509,Z3509⟩⟩,⟨⟨Z700,Z5000,Z700,Z700⟩,⟨(R u64 Z1616 64),(R (R (R Z5821 u48 48) u109 109) u112 112),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2674,(R Z6762 u116 116),Z2674,Z2674⟩,⟨Z3733,Z7301,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4316 u91 91),(R Z7592 u104 104),(R u1 Z45 1)⟩,⟨(R u20 Z986 20),(R (R Z5437 u91 91) u96 96),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1919 u109 109),Z6100,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z6876 u104 104) u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4623 u48 48) u109 109) u112 112),(R Z7822 u99 99),(R u7 Z339 7)⟩,⟨(R u20 Z1189 20),Z5580,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2173,Z6370,Z2173,Z2173⟩,⟨Z3318,Z6979,Z3318,Z3318⟩⟩,⟨⟨Z557,(R (R Z4837 u76 76) u96 96),Z557,Z557⟩,⟨Z1410,(R (R Z5688 u48 48) u112 112),Z1410,Z1410⟩,⟨(R u57 Z2509 57),(R Z6656 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3569,Z7185,Z3569,Z3569⟩⟩,⟨⟨Z761,Z5206,Z761,Z761⟩,⟨Z1724,(R (R Z5845 u48 48) u112 112),Z1724,Z1724⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6788 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3783,(R Z7386 u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4402,(R Z7632 u116 116),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨Z1049,(R (R (R (R Z5481 u48 48) u91 91) u109 109) u112 112),Z1049,Z1049⟩,⟨(R Z1971 u104 104),Z6180,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6896 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4671 u48 48) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),(R Z5599 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2222,Z6412,Z2222,Z2222⟩,⟨Z3380,(R Z7025 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z618,(R (R (R Z4887 u48 48) u76 76) u112 112),Z618,Z618⟩,⟨Z1484,(R (R Z5736 u48 48) u112 112),Z1484,Z1484⟩,⟨(R (R Z2582 u54 54) u58 58),Z6717,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3620,(R Z7222 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5278 u48 48) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1760 u66 66),Z5870,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u126 Z2809 126),Z6808,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3825,(R (R Z7472 u99 99) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z268,(R Z4448 u96 96),Z7697,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z5514 u48 48) u96 96) u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6240,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),Z6920,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z459,(R Z4742 u76 76),Z459,Z459⟩,⟨Z1326,(R (R Z5627 u96 96) u109 109),Z1326,Z1326⟩,⟨(R Z2267 u48 48),Z6494,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3439,Z7070,Z3439,Z3439⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4959 u48 48) u91 91) u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1554,(R Z5791 u109 109),Z1554,Z1554⟩,⟨Z2625,Z6740,Z2625,Z2625⟩,⟨Z3689,(R Z7265 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z899,(R Z5348 u96 96),Z899,Z899⟩,⟨Z1823,Z6000,Z1823,Z1823⟩,⟨Z2846,(R Z6827 u116 116),Z2846,Z2846⟩,⟨Z3881,Z7513,Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4019 u76 76) u109 109),(R Z7529 u116 116),(R u1 Z7 1)⟩,⟨(R Z915 u66 66),Z5361,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1828,(R Z6012 u104 104),Z1828,Z1828⟩,⟨Z2852,Z6833,Z2852,Z2852⟩⟩,⟨⟨Z288,(R Z4464 u96 96),(R Z7721 u116 116),Z288⟩,⟨Z1108,(R Z5524 u109 109),Z1108,Z1108⟩,⟨Z2042,Z6260,Z2042,Z2042⟩,⟨(R u126 Z3197 126),(R Z6927 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z473,(R Z4750 u76 76),Z473,Z473⟩,⟨Z1339,(R (R (R Z5634 u48 48) u96 96) u112 112),Z1339,Z1339⟩,⟨(R Z2289 u112 112),Z6524,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3449,(R Z7077 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z682,(R Z4979 u96 96),Z682,Z682⟩,⟨Z1569,(R (R Z5798 u48 48) u112 112),Z1569,Z1569⟩,⟨Z2652,(R Z6746 u116 116),Z2652,Z2652⟩,⟨Z3707,(R (R Z7276 u99 99) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4231,Z7575,(R u65 Z32 65)⟩,⟨(R u20 Z974 20),(R (R Z5423 u91 91) u109 109),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1876,Z6068,Z1876,Z1876⟩,⟨Z2885,Z6862,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z318 71),(R Z4592 u109 109),(R (R Z7780 u99 99) u116 116),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R Z5562 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z6330 u104 104),Z2136,Z2136⟩,⟨(R (R Z3258 u123 123) u128 128),(R Z6957 u116 116),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z4822 u76 76),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1398,(R Z5652 u96 96),Z1398,Z1398⟩,⟨(R Z2423 u48 48),(R Z6610 u104 104),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3521,(R Z7143 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5037 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5831 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2680,Z6770,Z2680,Z2680⟩,⟨Z3752,Z7323,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4350 u91 91),(R Z7598 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z992 20),(R (R Z5442 u91 91) u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6884,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4651 u48 48) u112 112),(R (R Z7828 u99 99) u116 116),(R u7 Z344 7)⟩,⟨Z1224,(R Z5588 u96 96),Z1224,Z1224⟩,⟨Z2185,(R Z6382 u104 104),Z2185,Z2185⟩,⟨Z3333,(R Z6990 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z563,(R Z4866 u76 76),Z563,Z563⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),Z5695,(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u121 Z2541 121),(R (R Z6682 u104 104) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3589,Z7202,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R Z5227 u109 109),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1735,(R (R Z5850 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2761,Z6795,Z2761,Z2761⟩,⟨Z3792,Z7412,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4418,(R Z7650 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u87 87),(R (R (R Z5491 u48 48) u91 91) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R Z1976 u104 104),Z6196,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3029 57),Z6901,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4696,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),(R Z5608 u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,⟨Z3388,(R Z7048 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z625,(R Z4899 u76 76),Z625,Z625⟩,⟨Z1496,(R (R Z5754 u48 48) u112 112),Z1496,Z1496⟩,⟨Z2596,Z6723,Z2596,Z2596⟩,⟨Z3642,(R Z7236 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5294 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,Z5964,Z1773,Z1773⟩,⟨(R u126 Z2818 126),(R Z6813 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3839,Z7491,Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4035 u76 76),(R Z7537 u116 116),(R u1 Z15 1)⟩,⟨(R u20 Z921 20),(R (R (R Z5390 u48 48) u109 109) u112 112),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1834,Z6028,Z1834,Z1834⟩,⟨Z2857,(R Z6846 u116 116),Z2857,Z2857⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z4488 u48 48) u112 112),(R Z7734 u99 99),(R Z295 u66 66)⟩,⟨Z1114,(R (R Z5535 u48 48) u112 112),Z1114,Z1114⟩,⟨(R Z2055 u48 48),(R Z6276 u104 104),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u126 Z3205 126),Z6933,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R Z4787 u76 76),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1349,(R Z5638 u96 96),Z1349,Z1349⟩,⟨Z2308,Z6548,Z2308,Z2308⟩,⟨Z3470,Z7097,Z3470,Z3470⟩⟩,⟨⟨Z687,Z4991,Z687,Z687⟩,⟨(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),Z5810,(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96)⟩,⟨(R (R (R Z2664 u99 99) u116 116) u123 123),Z6753,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R (R Z2664 u99 99) u116 116) u123 123)⟩,⟨Z3713,(R Z7290 u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4248,(R Z7581 u99 99),(R u1 Z37 1)⟩,⟨(R u20 Z978 20),(R Z5429 u91 91),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1893,Z6080,Z1893,Z1893⟩,⟨Z2897,(R (R Z6867 u99 99) u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z329 71),Z4600,(R (R Z7798 u99 99) u104 104),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5567 u48 48) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6350,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6961,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z547,(R (R Z4828 u76 76) u96 96),Z547,Z547⟩,⟨(R u20 Z1402 20),Z5666,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2444,(R Z6632 u99 99),Z2444,Z2444⟩,⟨Z3533,(R (R Z7156 u99 99) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5041 u48 48) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R (R Z5838 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2685 20),Z6776,(R u20 Z2685 20),(R u20 Z2685 20)⟩,⟨Z3757,Z7332,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4372 u96 96),(R Z7605 u99 99),(R u20 Z155 20)⟩,⟨Z1023,(R Z5462 u91 91),Z1023,Z1023⟩,⟨Z1937,(R Z6144 u99 99),Z1937,Z1937⟩,⟨(R u121 Z2958 121),Z6888,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4659 u48 48) u112 112),(R (R Z7844 u104 104) u116 116),(R u71 Z365 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R Z5592 u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2194,Z6392,Z2194,Z2194⟩,⟨Z3352,Z7001,Z3352,Z3352⟩⟩,⟨⟨Z570,(R Z4874 u76 76),Z570,Z570⟩,⟨Z1459,(R (R Z5718 u48 48) u112 112),Z1459,Z1459⟩,⟨(R u121 Z2548 121),(R Z6704 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,Z7209,Z3596,Z3596⟩⟩,⟨⟨Z811,(R (R Z5239 u96 96) u109 109),Z811,Z811⟩,⟨Z1743,Z5855,Z1743,Z1743⟩,⟨Z2769,Z6800,Z2769,Z2769⟩,⟨Z3805,Z7428,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4435 u96 96),(R Z7655 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u87 87),(R Z5504 u91 91),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u7 Z1986 7),Z6212,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4708,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1312 u58 58),(R Z5616 u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2250,Z6460,Z2250,Z2250⟩,⟨Z3422,Z7056,Z3422,Z3422⟩⟩,⟨⟨(R Z650 u109 109),Z4927,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u126 Z1533 126),(R (R Z5769 u48 48) u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2610 u116 116),(R Z6729 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3649,Z7251,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z875 20),Z5300,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1790,Z5980,Z1790,Z1790⟩,⟨Z2827,Z6817,Z2827,Z2827⟩,⟨Z3859,(R Z7499 u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4072 u96 96),Z7545,(R u65 Z24 65)⟩,⟨Z943,(R (R Z5400 u48 48) u112 112),Z943,Z943⟩,⟨Z1838,Z6042,Z1838,Z1838⟩,⟨Z2868,Z6853,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4526 u48 48) u112 112),(R Z7739 u116 116),(R u7 Z302 7)⟩,⟨Z1121,Z5541,Z1121,Z1121⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),(R Z6939 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z493,(R (R Z4799 u76 76) u91 91),Z493,Z493⟩,⟨Z1363,(R Z5644 u96 96),Z1363,Z1363⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6562 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,(R Z7126 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z693,Z4996,Z693,Z693⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z5818 u48 48) u109 109) u112 112),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2669,Z6758,Z2669,Z2669⟩,⟨Z3719,Z7298,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4292,Z7589,(R u1 Z41 1)⟩,⟨(R u20 Z983 20),(R (R Z5434 u91 91) u96 96),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1900,Z6092,Z1900,Z1900⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6872 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4612,(R Z7813 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5571 u48 48) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2163,Z6362,Z2163,Z2163⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6973,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z553,(R (R Z4834 u76 76) u96 96),Z553,Z553⟩,⟨Z1406,(R (R (R Z5680 u48 48) u109 109) u112 112),Z1406,Z1406⟩,⟨(R (R Z2452 u79 79) u112 112),(R (R Z6646 u99 99) u116 116),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3564,Z7173,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),Z5053,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R (R Z5842 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2735,Z6784,Z2735,Z2735⟩,⟨Z3778,(R Z7351 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R Z4393 u48 48) u112 112),(R Z7621 u116 116),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨Z1044,(R (R Z5473 u91 91) u109 109),Z1044,Z1044⟩,⟨Z1955,Z6160,Z1955,Z1955⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4667 u48 48) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),(R Z5596 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,Z6404,Z2207,Z2207⟩,⟨Z3372,(R Z7016 u99 99),Z3372,Z3372⟩⟩,⟨⟨Z606,(R (R (R Z4884 u48 48) u76 76) u112 112),Z606,Z606⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5733 u48 48) u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2560,Z6714,Z2560,Z2560⟩,⟨Z3614,Z7217,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5251 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1750,Z5863,Z1750,Z1750⟩,⟨(R u126 Z2803 126),Z6805,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3821,(R Z7459 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z263,(R (R (R Z4442 u48 48) u96 96) u112 112),Z7688,Z263⟩,⟨Z1082,(R Z5511 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1993 7),Z6232,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u64 Z3090 64),(R Z6912 u104 104),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z452,(R (R Z4736 u76 76) u91 91),Z452,Z452⟩,⟨Z1316,(R Z5623 u96 96),Z1316,Z1316⟩,⟨Z2257,Z6484,Z2257,Z2257⟩,⟨Z3430,(R Z7063 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z654,(R (R Z4945 u48 48) u112 112),Z654,Z654⟩,⟨(R u126 Z1545 126),(R (R Z5773 u48 48) u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2619,Z6735,Z2619,Z2619⟩,⟨Z3670,Z7257,Z3670,Z3670⟩⟩,⟨⟨Z882,(R Z5327 u96 96),Z882,Z882⟩,⟨Z1820,Z5992,Z1820,Z1820⟩,⟨Z2838,(R Z6822 u99 99),Z2838,Z2838⟩,⟨Z3866,Z7506,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4211,(R Z7566 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5417,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6052,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z2876 u87 87),Z6857,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4562 u48 48) u112 112),Z7755,(R u7 Z314 7)⟩,⟨Z1126,Z5558,Z1126,Z1126⟩,⟨(R u121 Z2119 121),Z6310,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3220 64),Z6947,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z503,(R (R Z4812 u76 76) u91 91),Z503,Z503⟩,⟨Z1394,(R Z5648 u96 96),Z1394,Z1394⟩,⟨(R u126 Z2394 126),(R Z6584 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3512,Z7134,Z3512,Z3512⟩⟩,⟨⟨Z701,(R (R Z5014 u48 48) u112 112),Z701,Z701⟩,⟨Z1623,(R (R (R Z5822 u48 48) u109 109) u112 112),Z1623,Z1623⟩,⟨(R u20 Z2675 20),Z6763,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3737,(R Z7302 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4340 u91 91) u109 109),Z7593,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z987 20),(R (R Z5438 u91 91) u96 96),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1920,Z6112,Z1920,Z1920⟩,⟨(R u57 Z2940 57),Z6878,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4630 u109 109),(R (R Z7823 u99 99) u104 104),(R u7 Z340 7)⟩,⟨(R u20 Z1193 20),Z5581,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2175,(R Z6374 u99 99),Z2175,Z2175⟩,⟨Z3319,(R Z6980 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z559,(R (R (R Z4842 u48 48) u76 76) u112 112),Z559,Z559⟩,⟨(R u20 Z1411 20),(R (R Z5689 u48 48) u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u57 Z2512 57),Z6664,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7189,Z3570,Z3570⟩⟩,⟨⟨Z770,(R Z5213 u91 91),Z770,Z770⟩,⟨Z1726,(R (R Z5846 u48 48) u112 112),Z1726,Z1726⟩,⟨(R (R Z2744 u54 54) u61 61),Z6790,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3784,(R Z7393 u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),Z4405,Z7634,(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨Z1054,(R (R Z5487 u91 91) u109 109),Z1054,Z1054⟩,⟨(R Z1972 u104 104),Z6184,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6897,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4676,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2236 u99 99) u123 123),Z6416,(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3382,Z7026,Z3382,Z3382⟩⟩,⟨⟨Z620,(R (R (R Z4888 u48 48) u76 76) u112 112),Z620,Z620⟩,⟨Z1485,(R (R Z5737 u48 48) u112 112),Z1485,Z1485⟩,⟨(R Z2584 u58 58),Z6718,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3632,Z7224,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z849 65),Z5280,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u66 66),Z5871,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u126 Z2812 126),Z6809,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3830,(R (R Z7481 u104 104) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z269,(R Z4452 u96 96),(R Z7703 u116 116),Z269⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5516 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6244,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3120 u123 123) u128 128),Z6923,(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨Z461,(R (R (R Z4744 u48 48) u76 76) u112 112),Z461,Z461⟩,⟨Z1328,(R (R Z5630 u96 96) u109 109),Z1328,Z1328⟩,⟨Z2270,Z6500,Z2270,Z2270⟩,⟨Z3441,Z7071,Z3441,Z3441⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4964 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1557,(R Z5792 u109 109),Z1557,Z1557⟩,⟨Z2630,(R Z6741 u99 99),Z2630,Z2630⟩,⟨Z3690,Z7266,Z3690,Z3690⟩⟩,⟨⟨Z908,(R Z5350 u96 96),Z908,Z908⟩,⟨Z1824,(R Z6002 u99 99),Z1824,Z1824⟩,⟨Z2848,Z6829,Z2848,Z2848⟩,⟨(R Z3976 u76 76),Z7516,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32727 ok32727)
