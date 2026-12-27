import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s40865 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 114361557975108) (lf 90117)) (node (lf 125355869642884) (lf 1117015860944044072) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114947140) (lf 981901274113589332) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291535) (lf 7674476113383164837896) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1663115) (lf 139646432870411) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 8486529189186280128556) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 139653412798566) (lf 1744981) (lf 1744981)) (node (lf 1007675) (lf 8560289124092278980616) (lf 1007675) (lf 1007675))) (node (node (lf 14161240211) (lf 16643981323) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184537) (lf 15435874356) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101305037) (lf 1130517865612050452) (lf 15101305037) (lf 15101305037)) (node (lf 3260687) (lf 828759098391920660) (lf 3260687) (lf 3260687))) (node (node (lf 14832328845) (lf 9150593950447406153752) (lf 14832328845) (lf 14832328845)) (node (lf 1728707) (lf 7822338331533634011208) (lf 1728707) (lf 1728707)) (node (lf 1099005867797004452) (lf 1130514568553513002) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3375425) (lf 8560081973902582349860) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3391869) (lf 936853182003937342) (lf 1597579)) (node (lf 26940786647049) (lf 981879282806980652) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 9371981933915436531796) (lf 5436465227) (lf 5436465227)) (node (lf 958547) (lf 8559982879317617229832) (lf 958547) (lf 958547))) (node (node (lf 647185) (lf 12885426187) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 1008908577555300404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134155184283796) (lf 1130488177992351752) (lf 134155184283796) (lf 134155184283796)) (node (lf 1941725) (lf 8781316788803793485836) (lf 1941725) (lf 1941725))) (node (node (lf 14295408773) (lf 774702705905336344) (lf 14295408773) (lf 14295408773)) (node (lf 1126002723126591642) (lf 8486421110491804434490) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202833862875) (lf 137998776336406) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522841) (lf 828753600967917590) (lf 3522841) (lf 3522841))) (node (node (lf 10671579287) (lf 981879282806915112) (lf 10671579287) (lf 10671579287)) (node (lf 1646787) (lf 9371927884122838220872) (lf 1646787) (lf 1646787)) (node (lf 131407143526567) (lf 96765278355504) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 828759099599880230) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000343173) (lf 1143997876691730443) (lf 1071984262045827160) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 9150449846254446313516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 9371972930014716657754) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 828755799051681800) (lf 2056419) (lf 2056419))) (node (node (lf 1433759) (lf 1026937269984591879) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 954875276826345524) (lf 97318457409680) (lf 97318457409680)) (node (lf 12691792317210304249880) (lf 1103496267042521096) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 17249067233) (lf 828755799320117260) (lf 17249067233) (lf 17249067233))) (node (node (lf 48929945329673) (lf 7527136356769936703512) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575583) (lf 9150593969139103825978) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 1130534358689366042) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424553) (lf 7453223280784909303834) (lf 3424553) (lf 3424553))) (node (node (lf 15101075601) (lf 954865381221548072) (lf 15101075601) (lf 15101075601)) (node (lf 57729796874249) (lf 8043735291414593568844) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835916005) (lf 1130514569895690302) (lf 136904835916005) (lf 136904835916005)) (node (lf 3490139) (lf 8560226090190170095654) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605869319544422404) (lf 1008900883859898412) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 95119232770189) (lf 954857686116761644) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 9371981940512506298464) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800679) (lf 855758700554993672) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 1144034160575987723) (lf 11879456905) (lf 11879456905)) (node (lf 12416606375) (lf 1026940568519524404) (lf 12416606375) (lf 12416606375)) (node (lf 9224371956933029675162) (lf 138001058463756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 6124994653782087483412) (lf 3383707) (lf 3383707))) (node (node (lf 10404224882845061103626) (lf 8265096191712208519192) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691389105) (lf 116561118134336) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 1130500274633703462) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 7674755346455666966554) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 1117004865827602472) (lf 1351717) (lf 1351717)) (node (lf 120410416455883) (lf 123158993305676) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176132714901618730) (lf 1071967769841221706) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3506533) (lf 936849889374634032) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 936859785516154954) (lf 155659)) (node (lf 10847144907794660253702) (lf 1117018059967332392) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 130306155323595) (lf 8412724220483030745172) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503584176538449985582) (lf 666607516205088776) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 81000834017446539126980612) (lf 954865381221548043) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 9371972904725949218860) (lf 7449468967) (lf 7449468967)) (node (lf 51133264076821) (lf 1144050653250650218) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007725) (lf 6051198665889813790732) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122323) (lf 83566373699608) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638576050203) (lf 136347495776308) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 1130531059751780372) (lf 1810637) (lf 1810637)) (node (lf 3195157) (lf 936849887495585812) (lf 3195157) (lf 3195157))) (node (node (lf 120956615032972) (lf 126454038577176) (lf 120956615032972) (lf 120956615032972)) (node (lf 46734412128323) (lf 8043735289215570313288) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616103) (lf 1103509463463952426) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506497) (lf 101166076330020) (lf 3506497) (lf 3506497)))) (node (node (node (lf 873787397950750852) (lf 3506557) (lf 1044946171204288580) (lf 873787397950750852)) (node (lf 10920940892388331913224) (lf 11543150636) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449731147) (lf 136353669906516) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 738665110243147784) (lf 974899) (lf 974899))) (node (node (lf 253959) (lf 954875276826345483) (lf 253959) (lf 253959)) (node (lf 35737416605737) (lf 1026926274868150324) (lf 35737416605737) (lf 35737416605737)) (node (lf 1826967) (lf 1130494775062216712) (lf 1826967) (lf 1826967)) (node (lf 69826438225983) (lf 6125012663782550487052) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256524826167014998022) (lf 900803493190074392) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956079) (lf 8043735281518988918842) (lf 69823350956079) (lf 69823350956079)) (node (lf 140202833862863) (lf 1130493676758532122) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277083) (lf 765694405930991638) (lf 3277083) (lf 3277083))) (node (node (lf 14966841503) (lf 94565113888808) (lf 14966841503) (lf 14966841503)) (node (lf 1892547) (lf 123158724870216) (lf 1892547) (lf 1892547)) (node (lf 1908841) (lf 1130531061630828592) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 8781442903887011250214) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074183301) (lf 105557411561483) (lf 11074183301) (lf 11074183301)) (node (lf 837765199679471754) (lf 7822338316140471222316) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396576851988690042896) (lf 14630600794) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 828759097586614280) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 14227767303) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 13690830900) (lf 3959857203) (lf 3959857203)) (node (lf 52232909905947) (lf 1130525561388253192) (lf 52232909905947) (lf 52232909905947)) (node (lf 17248821441) (lf 8560054939110678544396) (lf 17248821441) (lf 17248821441))) (node (node (lf 84122774184073) (lf 7822320290746845429784) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325103) (lf 12483117114) (lf 12819325103) (lf 12819325103)) (node (lf 17248821471) (lf 792723702625468452) (lf 17248821471) (lf 17248821471)) (node (lf 3244331) (lf 765696603612069914) (lf 3244331) (lf 3244331))) (node (node (lf 2885984291) (lf 12482723880) (lf 2885984291) (lf 2885984291)) (node (lf 15638012041) (lf 116561923440716) (lf 15638012041) (lf 15638012041)) (node (lf 136355080093924) (lf 1103509464806129726) (lf 136355080093924) (lf 136355080093924)) (node (lf 3318163) (lf 7674638261661448142890) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900803498022609028) (lf 11543863340) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577765) (lf 8265123224305089069100) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 136354475212896) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 74772696825864) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14027202705) (lf 1117015860944044039) (lf 14027202705) (lf 14027202705)) (node (lf 12416508055) (lf 1117012562409111604) (lf 12416508055) (lf 12416508055)) (node (lf 1810525) (lf 1130517865075179532) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 6125057704176870785044) (lf 3260681) (lf 3260681))) (node (node (lf 10671579283) (lf 116558433779736) (lf 10671579283) (lf 10671579283)) (node (lf 17248559295) (lf 119859653066816) (lf 17248559295) (lf 17248559295)) (node (lf 59930162274341) (lf 1130507971215212582) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506485) (lf 828753601907441700) (lf 3506485) (lf 3506485))) (node (node (lf 55528357437477) (lf 1035944469373550632) (lf 55528357437477) (lf 55528357437477)) (node (lf 927853687049044106) (lf 125358016593996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742765) (lf 1130534362313244752) (lf 7315742765) (lf 7315742765)) (node (lf 3457383) (lf 1071957878195994672) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3424633) (lf 114361558040656) (lf 548899)) (node (lf 15503581351) (lf 1144040757645852712) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323533) (lf 9150593983432754987092) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017630414) (lf 6051207670890045292552) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 13758505101) (lf 1035930178205564986) (lf 13758505101) (lf 13758505101)) (node (lf 12819243183) (lf 11543593004) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 138002266234954) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105595) (lf 828743704692031500) (lf 2105595) (lf 2105595))) (node (node (lf 10182836929063844724740) (lf 1116976278524985368) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11585104751532957843482) (lf 1144050653250650164) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 69825364451407) (lf 1130494776001740822) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 6375596059) (lf 1143997876692402200) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 954873079279550536) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 134702523875376) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227973) (lf 7674701308757696561188) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 127550328864836) (lf 2483101701)) (node (lf 58827831861283) (lf 7822257251347178405932) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966989007) (lf 8486511200076538052698) (lf 14966989007) (lf 14966989007)) (node (lf 811091) (lf 8781388844198808289288) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 1008918476045942860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91880723694654925561987088) (lf 918844280247222324) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287332377) (lf 1130500272620437512) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544365527102) (lf 8191048000041778364428) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10268893331) (lf 83569997676568) (lf 10268893331) (lf 10268893331)) (node (lf 11732417495893935505438) (lf 116560715481146) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 140202699612367) (lf 1130500273828397082) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195173) (lf 936849887629803542) (lf 3195173) (lf 3195173))) (node (node (lf 15100797081) (lf 105557411659816) (lf 15100797081) (lf 15100797081)) (node (lf 48933703852101) (lf 9150611991234194735176) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500754985) (lf 138002266783818) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490133) (lf 936849888703545382) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 327691) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 918828889097732140) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 139652607492186) (lf 123709085573321) (lf 123709085573321)) (node (lf 958565) (lf 8560081958509419560968) (lf 958565) (lf 958565))) (node (node (lf 3288473609) (lf 1008926172627337306) (lf 3288473609) (lf 3288473609)) (node (lf 1466515) (lf 1008922871206674484) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357895706) (lf 1130484879725854732) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227907) (lf 101164465553420) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462601) (lf 9150485864056349065240) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551866527) (lf 139650460008506) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 1130507971080994852) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 7453277323980437848090) (lf 3391789) (lf 3391789))) (node (node (lf 12013838499) (lf 1116998268757737512) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 8412697194487219961932) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 16442392644) (lf 61030211084363) (lf 61030211084363)) (node (lf 3440993) (lf 999900283755282474) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 112155286732811) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907596) (lf 9150566939844758159404) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698586323) (lf 15301689444) (lf 14698586323) (lf 14698586323)) (node (lf 140754200461544) (lf 8560199052099731406856) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1812127763) (lf 15301640203) (lf 1812127763) (lf 1812127763)) (node (lf 104465954128038) (lf 123152416636980) (lf 104465954128038) (lf 104465954128038)) (node (lf 6510321749) (lf 1130485979774369812) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 6494001592850987663380) (lf 3195149) (lf 3195149))) (node (node (lf 14698111123) (lf 8412697165899917639704) (lf 14698111123) (lf 14698111123)) (node (lf 17248559281) (lf 1026926275271098432) (lf 17248559281) (lf 17248559281)) (node (lf 107598678076771388835266596) (lf 137999850078246) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 8781397866791225835556) (lf 3440955) (lf 3440955))) (node (node (lf 88255274378863047984037892) (lf 1008926169741606952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 13691076684) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 1103509466953613406) (lf 15906676941) (lf 15906676941)) (node (lf 3441003) (lf 96762929381424) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 130854232637528) (lf 1335429)) (node (lf 57727112241189) (lf 16643981352) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 9150611997831264501844) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712428351662) (lf 7674521149379438624776) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 13758734477) (lf 1116994971498381370) (lf 13758734477) (lf 13758734477)) (node (lf 16040452267) (lf 139649520484396) (lf 16040452267) (lf 16040452267)) (node (lf 134155184283858) (lf 1130480481410842632) (lf 134155184283858) (lf 134155184283858)) (node (lf 2105581) (lf 7674512144379207122956) (lf 2105581) (lf 2105581))) (node (node (lf 14295408787) (lf 7822194189957278826520) (lf 14295408787) (lf 14295408787)) (node (lf 105015911211163) (lf 8043681238323460374586) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913288357932668928030) (lf 138001058545686) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3326231) (lf 8781587009179482718228) (lf 3326231) (lf 3326231))) (node (node (lf 1302683) (lf 837764092583575592) (lf 1302683) (lf 1302683)) (node (lf 97926090784102505085681668) (lf 8265123239698251857992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643239) (lf 138000521003056) (lf 128108608643239) (lf 128108608643239)) (node (lf 3195211) (lf 1044925280483475492) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 83569997447175) (lf 1044946171204403274) (lf 4630618117)) (node (lf 96218878664867) (lf 9371783753541599313964) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 9371954915616207143002) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 7674593206973476683784) (lf 2056437) (lf 2056437))) (node (node (lf 1695889) (lf 13691347020) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 109958276907060) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769417) (lf 1130507969201946632) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153061709118423230) (lf 8560027917512914272268) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1253401) (lf 837753100688637976) (lf 1253401) (lf 1253401)) (node (lf 106115691405487) (lf 119859250413626) (lf 106115691405487) (lf 106115691405487)) (node (lf 9371954918371161129118) (lf 1130514567479771162) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 7674755344256643710998) (lf 3260711) (lf 3260711))) (node (node (lf 1581201) (lf 426024) (lf 1581201) (lf 1581201)) (node (lf 48933166948361) (lf 1144024264971468872) (lf 48933166948361) (lf 48933166948361)) (node (lf 57731139051561) (lf 134705745166440) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359067) (lf 1071957877524906022) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926082057) (lf 837764092583575559) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786243596) (lf 8043735273822407524396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085524113) (lf 9150612004428334268512) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007269) (lf 101164197281800) (lf 2007269) (lf 2007269))) (node (node (lf 1187981) (lf 14630469639) (lf 1187981) (lf 1187981)) (node (lf 1387172460461703188) (lf 14227767348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066907) (lf 1130494775330652172) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 1044936278015803404) (lf 3350935) (lf 3350935))) (node (node (lf 12416393353) (lf 918817893981454360) (lf 12416393353) (lf 12416393353)) (node (lf 1581121) (lf 918839884214009920) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1103509463061299236) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 1044936278955327514) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 981896874993221672) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 9371927886321861476428) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 109412288176133265261609034) (lf 1130517869235929162) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3375461) (lf 93464394498090) (lf 3375461) (lf 3375461)))) (node (node (node (lf 614411) (lf 126453166161972) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 1008900881645305900) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 139653278580836) (lf 1728707) (lf 1728707)) (node (lf 2056315) (lf 8781587002582412951560) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 15436177510) (lf 14161191059) (lf 14161191059)) (node (lf 104465551376534) (lf 125351439925300) (lf 104465551376534) (lf 104465551376534)) (node (lf 14832853205) (lf 1130496974890811412) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 6494019607249497178132) (lf 3326221) (lf 3326221))) (node (node (lf 1269901) (lf 8412724187497681911832) (lf 1269901) (lf 1269901)) (node (lf 5570601027) (lf 12885770304) (lf 5570601027) (lf 5570601027)) (node (lf 130307497681061) (lf 1130500274902138922) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244351) (lf 828759099465662500) (lf 3244351) (lf 3244351))) (node (node (lf 125355869642914) (lf 1026943867054456872) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132458688581) (lf 139651667968076) (lf 51132458688581) (lf 51132458688581)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 1071953475720118320) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 12348751940) (lf 155653)) (node (lf 1368103) (lf 1144037459110920232) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 119860995244116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438291503) (lf 6051198663690790535176) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 864793387331960843) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 1026915280154820652) (lf 4228243499) (lf 4228243499)) (node (lf 51132995625029) (lf 9372063008604333998182) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089211) (lf 8781695088973470040072) (lf 2089211) (lf 2089211))) (node (node (lf 7748434236364146507923) (lf 16644137080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261784) (lf 1117019159478976564) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843421) (lf 137998642118676) (lf 1843421) (lf 1843421)) (node (lf 3293455) (lf 7010555462912068419604) (lf 3293455) (lf 3293455))) (node (node (lf 1220749) (lf 1026904285038542872) (lf 1220749) (lf 1220749)) (node (lf 1859779) (lf 8265060189303468556360) (lf 1859779) (lf 1859779)) (node (lf 1099008066820260004) (lf 1130517867088445482) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3408193) (lf 8781442902787499622436) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1044939574134636606) (lf 1335443)) (node (lf 57727649128485) (lf 1008900880973856812) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 14227947604) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 6125057697579801018376) (lf 1007735) (lf 1007735))) (node (node (lf 253963) (lf 1116998270033264704) (lf 253963) (lf 253963)) (node (lf 1450033) (lf 102261695397940) (lf 1450033) (lf 1450033)) (node (lf 1827027) (lf 1103472077786349576) (lf 1827027) (lf 1827027)) (node (lf 1153058959936815324) (lf 675616914483101708) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 954846693886673028) (lf 94568200896536) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 918836585679126586) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101321423) (lf 1130525562327777302) (lf 15101321423) (lf 15101321423)) (node (lf 3162395) (lf 7674593214670058078230) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 1008900880973791272) (lf 12819095707) (lf 12819095707)) (node (lf 1695945) (lf 8412724213885960978504) (lf 1695945) (lf 1695945)) (node (lf 15504007335) (lf 138000521166896) (lf 15504007335) (lf 15504007335)) (node (lf 3211601) (lf 7674638259462424887334) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074084997) (lf 94560953106439) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 7822320301741961707564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750395977) (lf 126458467762266) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056403) (lf 765686708007419912) (lf 2056403) (lf 2056403))) (node (node (lf 1695903) (lf 1026937269984591883) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 981896874993221684) (lf 105564995960976) (lf 105564995960976)) (node (lf 12691900403601361141784) (lf 1130517864806744072) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 17249067201) (lf 7010528436916257636364) (lf 17249067201) (lf 17249067201))) (node (node (lf 1261056275853262868) (lf 864774698452910104) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 17114341567) (lf 1026922976736215098) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457348688) (lf 1130494776941264932) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457321) (lf 828753601236353050) (lf 3457321) (lf 3457321))) (node (node (lf 1008911880251703440) (lf 981886979388424232) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 57730333745161) (lf 8265096220299510841420) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108608659657) (lf 1130517868430622782) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539291) (lf 1044926379995103270) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605869320014209030) (lf 94565113888779) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739125925) (lf 116559775957036) (lf 130303739125925) (lf 130303739125925)) (node (lf 1008921229322158224) (lf 15033253984) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2039929) (lf 855758701897170952) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 1144034161448697946) (lf 14026940553) (lf 14026940553)) (node (lf 12416606359) (lf 1035947767908483124) (lf 12416606359) (lf 12416606359)) (node (lf 9224371956933029609626) (lf 1130507969470382092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 6493929535256949604372) (lf 3178761) (lf 3178761))) (node (node (lf 10404368998033136959498) (lf 8412670144302153367576) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575609) (lf 9150539929242110165056) (lf 12953575609) (lf 12953575609)) (node (lf 1035953273856082082) (lf 101166210785318) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391797) (lf 936833390794637338) (lf 3391797) (lf 3391797))) (node (node (lf 29139809902627) (lf 981901273039798312) (lf 29139809902627) (lf 29139809902627)) (node (lf 120410282221763) (lf 9150593979034708475980) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941613) (lf 1130534361910591562) (lf 1941613) (lf 1941613)) (node (lf 3539301) (lf 101166881636400) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 111063023157322) (lf 286731)) (node (lf 10847144907794593103878) (lf 1144039658134208552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 8486511196778003169364) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538181550126) (lf 7674512142180183867400) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9887797121270329483274) (lf 981886979388424203) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7449600047) (lf 126455380754476) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 139654620758136) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007709) (lf 6124985642184786214924) (lf 1007709) (lf 1007709))) (node (node (lf 29138736029701) (lf 837753097467265048) (lf 29138736029701) (lf 29138736029701)) (node (lf 32439015923739) (lf 139646433312820) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1130534358286712852) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 1044936278552674324) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 9371981900930087698456) (lf 1302559) (lf 1302559)) (node (lf 55530505150531) (lf 8265096218100487585864) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029808365607) (lf 1130531061228175402) (lf 61029808365607) (lf 61029808365607)) (node (lf 3522881) (lf 999900283352629284) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1089541) (lf 3539325) (lf 999913472794427460) (lf 1089541)) (node (lf 1400875) (lf 1116987273641361452) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 139652204838996) (lf 7449862223) (lf 7449862223)) (node (lf 1007715) (lf 7674584199774221926408) (lf 1007715) (lf 1007715))) (node (node (lf 385055) (lf 954875280517398604) (lf 385055) (lf 385055)) (node (lf 26941055115281) (lf 105560230330420) (lf 26941055115281) (lf 26941055115281)) (node (lf 14899888278) (lf 1103475376321282056) (lf 14899888278) (lf 14899888278)) (node (lf 14093884496544902529118) (lf 6272586616372495335436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1252013892092182534) (lf 954846689523826712) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 69823350956063) (lf 8265096210403906191418) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070927) (lf 1130494776270176282) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 792716002353086486) (lf 3293467) (lf 3293467))) (node (node (lf 1302681) (lf 11543085096) (lf 1302681) (lf 1302681)) (node (lf 1892559) (lf 9150593976835685220424) (lf 1892559) (lf 1892559)) (node (lf 66527500755045) (lf 1130534360165761072) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391829) (lf 855785095410728998) (lf 3391829) (lf 3391829)))) (node (node (node (lf 738671712145571973) (lf 125351036780555) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 1417261) (lf 8043699245025388494892) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502259728) (lf 1117012562409242714) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1728691) (lf 792708305771692040) (lf 1728691) (lf 1728691))) (node (node (lf 1140957193) (lf 14227767307) (lf 1140957193) (lf 1140957193)) (node (lf 3557187603) (lf 1117004865827602484) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 1103509461182251016) (lf 52232909840411) (lf 52232909840411)) (node (lf 1157564758855778496) (lf 792710504794947596) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 101715094462613) (lf 8265042148516679974936) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819325087) (lf 1116994970223198266) (lf 12819325087) (lf 12819325087)) (node (lf 15101305041) (lf 1130500274499485732) (lf 15101305041) (lf 15101305041)) (node (lf 3260715) (lf 7453250302382673575962) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 1144016568389681192) (lf 2886000675) (lf 2886000675)) (node (lf 128107132035209) (lf 9150539935839179931724) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 1130531062570352702) (lf 128108541542600) (lf 128108541542600)) (node (lf 3342687) (lf 792726998811541546) (lf 3342687) (lf 3342687)))) (node (node (node (lf 109960827576452) (lf 1116987274916986924) (lf 109960827576452) (lf 109960827576452)) (node (lf 130303739076749) (lf 8412697176895033917484) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107586627) (lf 139653010145376) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583256) (lf 999873890375729160) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 1117015860944044043) (lf 1204243) (lf 1204243)) (node (lf 12819259543) (lf 1144034160575987764) (lf 12819259543) (lf 12819259543)) (node (lf 6510321755) (lf 1130525561656688652) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 6272631656766815633428) (lf 3293449) (lf 3293449))) (node (node (lf 12550660251) (lf 9150539907251877609496) (lf 12550660251) (lf 12550660251)) (node (lf 12953526449) (lf 9150566950839874437184) (lf 12953526449) (lf 12953526449)) (node (lf 107598678076773038304280644) (lf 1130514568285077542) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 7674593222366639472676) (lf 3522869) (lf 3522869))) (node (node (lf 55528894308389) (lf 14227767336) (lf 55528894308389) (lf 55528894308389)) (node (lf 981897982156300426) (lf 126457528238156) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315693645) (lf 138003608223832) (lf 7315693645) (lf 7315693645)) (node (lf 3342697) (lf 855780690787549232) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 1044949475108126800) (lf 77978150488493595035746308)) (node (lf 126455515504802) (lf 868392) (lf 126455515504802) (lf 126455515504802)) (node (lf 1062970472298815690) (lf 9371954912317672259668) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139654017630382) (lf 6124994647185017716744) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 112711552868493) (lf 102263910383674) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 1116987273641803820) (lf 16040468655) (lf 16040468655)) (node (lf 102762974708232082422267924) (lf 134705744666728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056429) (lf 7010429357724455305228) (lf 2056429) (lf 2056429))) (node (node (lf 10182981044251920580612) (lf 774702702281457688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104749883086422042) (lf 8043645209526441345082) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 69825364451359) (lf 1130496975025029142) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227927) (lf 936830092259754004) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 136349643374616) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 116561655005256) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238713586335782) (lf 138001058758704) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3260741) (lf 936838887815807012) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 130849266401348) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 8043618180232095678508) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040730831) (lf 1008926170412744794) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 6494001586253917896712) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 1035940073810214988) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 954873077803057204) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426865737) (lf 134702523547656) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304358756543) (lf 8559982881516640485388) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1253527) (lf 10200973336) (lf 1253527) (lf 1253527)) (node (lf 11732696719620923834398) (lf 9150539925943575281722) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202699612319) (lf 138001058578458) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162407) (lf 1044936278686892054) (lf 3162407) (lf 3162407))) (node (node (lf 1253521) (lf 116553870114856) (lf 1253521) (lf 1253521)) (node (lf 57729796874309) (lf 126457259802696) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 138002669437008) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539285) (lf 101166210547750) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1122313) (lf 1138728) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 112161729380396) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 9372063002007264231514) (lf 123709085556937) (lf 123709085556937)) (node (lf 958549) (lf 8781442887394336833544) (lf 958549) (lf 958549))) (node (node (lf 5435957257) (lf 1026940568519524363) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 1026937269984591924) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 1130485979237498892) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619))) (node (node (lf 10268876937) (lf 7822338305145354944536) (lf 10268876937) (lf 10268876937)) (node (lf 17114325167) (lf 9372062984415078187066) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 134701180813348) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 7674638252865355120666) (lf 3440941) (lf 3440941))) (node (node (lf 15235063971) (lf 954873077803057192) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 981896876067078220) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 138003608223812) (lf 61030211084331) (lf 61030211084331)) (node (lf 3490145) (lf 1044936280029069354) (lf 3490145) (lf 3490145)))) (node (node (node (lf 106507) (lf 116553870114827) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 9371927868729675431980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14295916739) (lf 1117018059967381604) (lf 14295916739) (lf 14295916739)) (node (lf 140754200461496) (lf 936823495189987336) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10134659219) (lf 15301959780) (lf 10134659219) (lf 10134659219)) (node (lf 104465954128022) (lf 15033172020) (lf 104465954128022) (lf 104465954128022)) (node (lf 6510321741) (lf 1130488178797658132) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 828753600833699860) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 981868288764755992) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119024) (lf 125357211287616) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 107598678076773038304034852) (lf 1130525563401519142) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506491) (lf 828755800930730020) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565667) (lf 119853881704488) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132727140427) (lf 1117004865827848268) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676909) (lf 1130534363252768862) (lf 15906676909) (lf 15906676909)) (node (lf 3457387) (lf 936845485422542896) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1044957171689521246) (lf 1597573)) (node (lf 26940786663433) (lf 17046683688) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464460) (lf 9371972926716181774420) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1144045712428351662) (lf 675614716802023432) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7527046280383705464964) (lf 1144016568389681163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 9372062976718496792620) (lf 12819226791) (lf 12819226791)) (node (lf 1098999269653364884) (lf 1130484879457419272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105565) (lf 666609716570521612) (lf 2105565) (lf 2105565))) (node (node (lf 10268876933) (lf 8043555118842196099096) (lf 10268876933) (lf 10268876933)) (node (lf 1126004372998078634) (lf 109963645616186) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12913288357382577569822) (lf 1130507970141470742) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3408153) (lf 1044916484390453268) (lf 3408153) (lf 3408153))) (node (node (lf 1302679) (lf 864785690750451752) (lf 1302679) (lf 1302679)) (node (lf 97926681079912863791333380) (lf 981894677043822664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 1130514568956166192) (lf 16040927463) (lf 16040927463)) (node (lf 3244363) (lf 8781695104366632828964) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 83569997447179) (lf 1044949469739286608) (lf 4630683653)) (node (lf 102816082665643) (lf 8412580083304722071596) (lf 102816082665643) (lf 102816082665643)) (node (lf 1827023) (lf 8486529214475047567450) (lf 1827023) (lf 1827023)) (node (lf 2007267) (lf 747672310840082440) (lf 2007267) (lf 2007267))) (node (node (lf 1302667) (lf 1144026463994478599) (lf 1302667) (lf 1302667)) (node (lf 106114751766673) (lf 13422362676) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287234073) (lf 134699301765128) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445881521099197104318) (lf 828753600296828940) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 13745439023113) (lf 102264782405656) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115691405471) (lf 9371927876426256826426) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843297) (lf 1130517866014703642) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 936831191771381782) (lf 3309863) (lf 3309863))) (node (node (lf 1843345) (lf 136347495333928) (lf 1843345) (lf 1843345)) (node (lf 57729259970569) (lf 136352864600136) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 138004280049768) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391835) (lf 936839987327434790) (lf 3391835) (lf 3391835)))) (node (node (node (lf 79790579942186610048679940) (lf 837764092583575563) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318390292645) (lf 8265096202707324796972) (lf 97318390292645) (lf 97318390292645)) (node (lf 1008921229322191048) (lf 9371972933313251541088) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007253) (lf 999900281473581064) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 14630469643) (lf 11879456909) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 1117009263874179124) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 1130496974353940492) (lf 122610245001371) (lf 122610245001371)) (node (lf 3416479) (lf 7453340366678639755276) (lf 3416479) (lf 3416479))) (node (node (lf 828746454143238280) (lf 112160387203096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028272) (lf 112163071557696) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 1130534359360454692) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 7674701303260138422298) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 1008918473160097832) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 8412724216084984234060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609002) (lf 138002265997386) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391845) (lf 8560199070791429079082) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1155211) (lf 425995) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 123156845821996) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 9372063007504822370404) (lf 1728659) (lf 1728659)) (node (lf 1040507) (lf 999873890375893000) (lf 1040507) (lf 1040507))) (node (node (lf 10403111059) (lf 868363) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 15301640244) (lf 12953526425) (lf 12953526425)) (node (lf 14832853197) (lf 1130500273425743892) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 828755799856988180) (lf 3162383) (lf 3162383))) (node (node (lf 1810587) (lf 8486511163792654336024) (lf 1810587) (lf 1810587)) (node (lf 5570650179) (lf 1116998268758081600) (lf 5570650179) (lf 5570650179)) (node (lf 130307766132901) (lf 138001058709546) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277119) (lf 792723698934480932) (lf 3277119) (lf 3277119))) (node (node (lf 1026915284114751620) (lf 1035951066443415592) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 9372062994310682837068) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324327) (lf 828739306377019400) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244399) (lf 8781695110963702595632) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 127555697705028) (lf 286725)) (node (lf 10846892702916925472774) (lf 125351439925288) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 100344827939107644646129676) (lf 9150566961834990714964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13503584176538450182190) (lf 6124985639985762959368) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 9887652990688889487364) (lf 918836583665713163) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468971) (lf 125355869110316) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 16643981418) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 5534689831825006821388) (lf 2056411) (lf 2056411))) (node (node (lf 1220629) (lf 17046683659) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 1144040757645852724) (lf 1531963) (lf 1531963)) (node (lf 14832804045) (lf 1130525562193559572) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 7674638249566820237332) (lf 3326223) (lf 3326223))) (node (node (lf 1810581) (lf 125354526933016) (lf 1810581) (lf 1810581)) (node (lf 14161633475) (lf 112163608428616) (lf 14161633475) (lf 14161633475)) (node (lf 1099008067021611172) (lf 138000118513706) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3440961) (lf 101166076166180) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3441021) (lf 936859778536783940) (lf 1597587)) (node (lf 57727112224777) (lf 1026915279751774252) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449747535) (lf 1117009263874359380) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 6493992579054663139336) (lf 974947) (lf 974947))) (node (node (lf 385035) (lf 954873077803057163) (lf 385035) (lf 385035)) (node (lf 26941189365801) (lf 12482723892) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967005335) (lf 1130493675550572552) (lf 14967005335) (lf 14967005335)) (node (lf 2089087) (lf 7453160222693544607756) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 9150359763266782461976) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 112162668904506) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1103509462121775126) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 747680007421476886) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 1026915279751708712) (lf 14966579355) (lf 14966579355)) (node (lf 15503843529) (lf 8486511190180933402696) (lf 15503843529) (lf 15503843529)) (node (lf 16040911015) (lf 1130525564072607792) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 792724799788285990) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 94560953106443) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654346) (lf 109962706092076) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388905489) (lf 9150621008329054142554) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056371) (lf 7674611221371986198536) (lf 2056371) (lf 2056371))) (node (node (lf 1695919) (lf 116555346771979) (lf 1695919) (lf 1695919)) (node (lf 105564995944592) (lf 1008918473160097844) (lf 105564995944592) (lf 105564995944592)) (node (lf 1794139) (lf 74775045799944) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 7453250294686092181516) (lf 17249018081) (lf 17249018081))) (node (node (lf 1261056275853262856) (lf 105563317338136) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 140200686117039) (lf 125356808634426) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401323098192) (lf 1130496975964553252) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162411) (lf 7453232287984164061210) (lf 3162411) (lf 3162411))) (node (node (lf 1335331) (lf 1008908577555300392) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 8412670172889455689804) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 138001460691006) (lf 136904835915977) (lf 136904835915977)) (node (lf 3277151) (lf 8781695105466144456742) (lf 3277151) (lf 3277151)))) (node (node (node (lf 110511187370117) (lf 94567328989228) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125901) (lf 9150539918246993887276) (lf 130303739125901) (lf 130303739125901)) (node (lf 1008921229187940496) (lf 1117015860944126048) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 66528440295513) (lf 909801896486141960) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1450129) (lf 1026943867054456843) (lf 1450129) (lf 1450129)) (node (lf 12819308711) (lf 119853881704500) (lf 12819308711) (lf 12819308711)) (node (lf 9224362949183415074970) (lf 909804098395127820) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 7674521155976508391444) (lf 3211529) (lf 3211529))) (node (node (lf 10404369013426501148682) (lf 8486457120597125791768) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12953575601) (lf 8412697187890150195264) (lf 12953575601) (lf 12953575601)) (node (lf 1876069) (lf 134702523793446) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 8560226083593100328986) (lf 3424565) (lf 3424565))) (node (node (lf 29140078338083) (lf 1008922871206674472) (lf 29140078338083) (lf 29140078338083)) (node (lf 120410416439491) (lf 9371954907919625748556) (lf 120410416439491) (lf 120410416439491)) (node (lf 7315742821) (lf 1130525566220091472) (lf 7315742821) (lf 7315742821)) (node (lf 3359079) (lf 999900284157935664) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3375481) (lf 999910180299456586) (lf 286739)) (node (lf 11745419427) (lf 126450951569448) (lf 11745419427) (lf 11745419427)) (node (lf 121509793849485) (lf 1008922871877861460) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773452495) (lf 666607517547266056) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 112709673787525) (lf 981886982677020730) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702699) (lf 9150620983040286703660) (lf 11879702699) (lf 11879702699)) (node (lf 51132995510293) (lf 138000521404464) (lf 51132995510293) (lf 51132995510293)) (node (lf 893021) (lf 6272559594774731063308) (lf 893021) (lf 893021))) (node (node (lf 46732801155093) (lf 1026904284635398168) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909034) (lf 16643981364) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825498701915) (lf 1130488178931875862) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277077) (lf 909808493555908628) (lf 3277077) (lf 3277077))) (node (node (lf 2080595991) (lf 10201415704) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021443) (lf 8412670170690432434248) (lf 55531042021443) (lf 55531042021443)) (node (lf 65428391780391) (lf 1130534359763107882) (lf 65428391780391) (lf 65428391780391)) (node (lf 3547567) (lf 1044936279626416164) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3359103) (lf 1044949469739221060) (lf 872488965)) (node (lf 58827831877675) (lf 1144008871808237612) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027448523) (lf 9372062998708729348180) (lf 14027448523) (lf 14027448523)) (node (lf 1007699) (lf 738665111585325064) (lf 1007699) (lf 1007699))) (node (node (lf 647199) (lf 981896874993221643) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 12885426228) (lf 35737416605713) (lf 35737416605713)) (node (lf 53332287332425) (lf 1130496974085505032) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529086) (lf 7010456379322219577356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1252017190694215686) (lf 1008889885857579032) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 69823216705583) (lf 8412670162993851039802) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 1103475377529241626) (lf 17114587355) (lf 17114587355)) (node (lf 3326235) (lf 7674638250666331865110) (lf 3326235) (lf 3326235))) (node (node (lf 1581215) (lf 1116987273641295912) (lf 1581215) (lf 1581215)) (node (lf 126457663258818) (lf 9371954905720602493000) (lf 126457663258818) (lf 126457663258818)) (node (lf 57731273498665) (lf 138001461477438) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 101166210383910) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 126453166161960) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 8265060173910305767468) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858317001) (lf 1144034160576118874) (lf 114912858317001) (lf 114912858317001)) (node (lf 1126034062429536434) (lf 7674638242969750470664) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 3288473613) (lf 14228217940) (lf 3288473613) (lf 3288473613)) (node (lf 1532083) (lf 1144026463994478644) (lf 1532083) (lf 1532083)) (node (lf 104576584825608357357961290) (lf 1130534357481406472) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3187075) (lf 792710506137124876) (lf 3187075) (lf 3187075))) (node (node (lf 10268893321) (lf 8412616101106624823320) (lf 10268893321) (lf 10268893321)) (node (lf 17114325179) (lf 1144016568390074426) (lf 17114325179) (lf 17114325179)) (node (lf 17248821457) (lf 134702523777060) (lf 17248821457) (lf 17248821457)) (node (lf 3309867) (lf 7674611231267590848538) (lf 3309867) (lf 3309867))) (node (node (lf 11208532131) (lf 1026926274868150312) (lf 11208532131) (lf 11208532131)) (node (lf 127557309112456) (lf 9371900864724097204300) (lf 127557309112456) (lf 127557309112456)) (node (lf 136355080093896) (lf 1130534361105285182) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375457) (lf 8560081977201117233194) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109961364447364) (lf 1144008871808172043) (lf 109961364447364) (lf 109961364447364)) (node (lf 792728653582860428) (lf 981879283881033772) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107586579) (lf 9372063005305799114848) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988130267224) (lf 1071931485487398920) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1543675923) (lf 125353654567012) (lf 1543675923) (lf 1543675923)) (node (lf 12013854871) (lf 1026943867054456884) (lf 12013854871) (lf 12013854871)) (node (lf 6241869909) (lf 1103509461450686476) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 6493992585651732906004) (lf 3326217) (lf 3326217))) (node (node (lf 14698143899) (lf 9371900836136794882072) (lf 14698143899) (lf 14698143899)) (node (lf 141300197695665) (lf 123158187999296) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678076773038304280612) (lf 1130517866820010022) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 747687704002871332) (lf 3359035) (lf 3359035))) (node (node (lf 55528894341157) (lf 1117009263874179112) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 9150621000632472748108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693613) (lf 134705744511064) (lf 7315693613) (lf 7315693613)) (node (lf 3359083) (lf 7674701315354766327856) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1071971072872398928) (lf 1138821)) (node (lf 26940786663461) (lf 136347495776296) (lf 26940786663461) (lf 26940786663461)) (node (lf 990906280989769868) (lf 1026937270387376212) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 131407076245678) (lf 6493929528659879837704) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11610988677) (lf 12482723851) (lf 11610988677) (lf 11610988677)) (node (lf 11745452199) (lf 1144008871808679980) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 138004682154094) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056413) (lf 666609715228344332) (lf 2056413) (lf 2056413))) (node (node (lf 10268876947) (lf 7084324427007554584600) (lf 10268876947) (lf 10268876947)) (node (lf 105015911276715) (lf 105565599039546) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 1130500273559961622) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 8191291198819703324692) (lf 3277079) (lf 3277079))) (node (node (lf 6375596055) (lf 139648178307096) (lf 6375596055) (lf 6375596055)) (node (lf 55531042086981) (lf 9150539933640156676168) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777123) (lf 1130507971886301232) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342661) (lf 936838888352776228) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1044957166320730180) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 837764095804915756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695947) (lf 123159932829786) (lf 1695947) (lf 1695947)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 13690830855) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 981894675969933364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972287513) (lf 138001058430984) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153061709118554334) (lf 8781343810401557757964) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1237139) (lf 7822257240352062128152) (lf 1237139) (lf 1237139)) (node (lf 11732696719070832476190) (lf 9371900854828492554298) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 17114587343) (lf 1130507970409906202) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 909809593067536406) (lf 3211559) (lf 3211559))) (node (node (lf 1581209) (lf 119852807651368) (lf 1581209) (lf 1581209)) (node (lf 44535120437257) (lf 9371981927318366765128) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 12349038680) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277145) (lf 999900283486847014) (lf 3277145) (lf 3277145)))) (node (node (node (lf 22541666230281) (lf 139646432772107) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532859376786292772) (lf 9150503889449974857772) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 114912724066449) (lf 1026943867457142880) (lf 114912724066449) (lf 114912724066449)) (node (lf 958517) (lf 101164197117960) (lf 958517) (lf 958517))) (node (node (lf 5436219409) (lf 1035947770391609434) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 1035944469373550644) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825607806998102042) (lf 1130488178260787212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3285391) (lf 936849886958714892) (lf 3285391) (lf 3285391))) (node (node (lf 12416393365) (lf 8265060162915189489688) (lf 12416393365) (lf 12416393365)) (node (lf 17114325151) (lf 109964048269376) (lf 17114325151) (lf 17114325151)) (node (lf 7181475939) (lf 1130514568150859812) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 792718202718519322) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 1008916274136809512) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 119860458373196) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801067) (lf 134705744511044) (lf 61030076801067) (lf 61030076801067)) (node (lf 3514795) (lf 1071957877793341482) (lf 3514795) (lf 3514795)))) (node (node (node (lf 221195) (lf 119852807651339) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 8412724198492798189612) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 1144039658134257764) (lf 14295916691) (lf 14295916691)) (node (lf 136905574121656) (lf 8191291192222633558024) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10403094675) (lf 126453166194790) (lf 10403094675) (lf 10403094675)) (node (lf 101167016493206) (lf 1117015860944044084) (lf 101167016493206) (lf 101167016493206)) (node (lf 6241820749) (lf 1130493676355878932) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 7674593213570546450452) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539877081226) (lf 119856968712216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 9371972915721065496640) (lf 1597507) (lf 1597507)) (node (lf 130307766132963) (lf 1103509463195516966) (lf 130307766132963) (lf 130307766132963)) (node (lf 3522875) (lf 765702102512386084) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565637) (lf 14630469672) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928820162635) (lf 1144026463994724428) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906480301) (lf 1103512766159634536) (lf 15906480301) (lf 15906480301)) (node (lf 3506539) (lf 8560226095687728234544) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1071978769453793374) (lf 1204363)) (node (lf 57727649128487) (lf 864785690750517292) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062970472298815628) (lf 1035944469642133588) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 974965) (lf 693629113969360904) (lf 974965) (lf 974965))) (node (node (lf 139275) (lf 1144016569262653498) (lf 139275) (lf 139275)) (node (lf 16040452263) (lf 954865381221548084) (lf 16040452263) (lf 16040452263)) (node (lf 134154714497172) (lf 1130485978969063432) (lf 134154714497172) (lf 134154714497172)) (node (lf 2007277) (lf 8191020978444014092300) (lf 2007277) (lf 2007277))) (node (node (lf 14295441557) (lf 8264916047727113371672) (lf 14295441557) (lf 14295441557)) (node (lf 1126004372998078618) (lf 7822338323837052616762) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321435) (lf 1130514567211335702) (lf 15101321435) (lf 15101321435)) (node (lf 3424537) (lf 7453178242589612261398) (lf 3424537) (lf 3424537))) (node (node (lf 1564831) (lf 918828887084204072) (lf 1564831) (lf 1564831)) (node (lf 97926681115941660810297348) (lf 119860189937736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777063) (lf 1103496269726875696) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 828755801064947750) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630814725) (lf 83572212711448) (lf 8560289163674697580624) (lf 4630814725)) (node (lf 102815948431523) (lf 864785693569187884) (lf 102815948431523) (lf 102815948431523)) (node (lf 1958095) (lf 1026940568922259546) (lf 1958095) (lf 1958095)) (node (lf 2007251) (lf 8560036922513145774088) (lf 2007251) (lf 2007251))) (node (node (lf 1433739) (lf 1144026463994478603) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 1117002666804314164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769369) (lf 137997836648456) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148555359906676926) (lf 7453232280287582666764) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 48929945346069) (lf 9150422813661565763608) (lf 48929945346069) (lf 48929945346069)) (node (lf 140200686117051) (lf 8412724206189379584058) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690018385) (lf 137999044771866) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 8191291199919214952470) (lf 3326247) (lf 3326247))) (node (node (lf 1843393) (lf 139646432870440) (lf 1843393) (lf 1843393)) (node (lf 57730333810761) (lf 139651399532616) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282128667113555558440) (lf 138004682702958) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440987) (lf 91265371242534) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760533807327459983364) (lf 864785690750451723) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 8412670155297269645356) (lf 97318390292621) (lf 97318390292621)) (node (lf 8265082710607389065360) (lf 126458870415456) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523817079) (lf 1044936277747367944) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 14630871130) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1144030862041055284) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120410684874907) (lf 1103478675124649996) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 8191264172823892541452) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 9150503878454858579992) (lf 1269787) (lf 1269787)) (node (lf 21475369022) (lf 9150503900445091135552) (lf 21475369022) (lf 21475369022)) (node (lf 15369789603) (lf 1130496976098770982) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 936833390257668122) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 112157300195368) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8486511192379956658252) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261412394) (lf 1130525565817438282) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3424613) (lf 1044928579018358826) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1269899) (lf 1138740) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 15435907174) (lf 14698569923) (lf 14698569923)) (node (lf 1007723) (lf 1044909887320686600) (lf 1007723) (lf 1007723))) (node (node (lf 14161207443) (lf 1138794) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 1117018059967332404) (lf 16711688377) (lf 16711688377)) (node (lf 1810651) (lf 1130507970007253012) (lf 1810651) (lf 1810651)) (node (lf 3211535) (lf 7674611227969055965204) (lf 3211535) (lf 3211535))) (node (node (lf 10403094669) (lf 1008889886529028120) (lf 10403094669) (lf 10403094669)) (node (lf 6644392003) (lf 136352327729216) (lf 6644392003) (lf 6644392003)) (node (lf 1099008067021611234) (lf 1130507971483648042) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3309887) (lf 7674638258362913259556) (lf 3309887) (lf 3309887))) (node (node (lf 125355399856260) (lf 123152416636968) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140421) (lf 8265123246295321624660) (lf 51132727140421) (lf 51132727140421)) (node (lf 61030076833871) (lf 630578719186059272) (lf 61030076833871) (lf 61030076833871)) (node (lf 3260783) (lf 936853188446388286) (lf 3260783) (lf 3260783)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 130854232637508) (lf 548869)) (node (lf 88859811084653856798556166) (lf 15301640232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 9371927890719907987540) (lf 121510062301387) (lf 121510062301387)) (node (lf 13503516619794991923246) (lf 6493920521460625080328) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9887797105876965343236) (lf 918836587893719098) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 51133264076869) (lf 17046683754) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056379) (lf 5682263784414951669772) (lf 2056379) (lf 2056379))) (node (node (lf 29138736029715) (lf 774702701744554008) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638576115739) (lf 868404) (lf 34638576115739) (lf 34638576115739)) (node (lf 1810645) (lf 1103509461987557396) (lf 1810645) (lf 1810645)) (node (lf 3178773) (lf 792714904183635988) (lf 3178773) (lf 3178773))) (node (node (lf 1810573) (lf 9371972893730832941080) (lf 1810573) (lf 1810573)) (node (lf 15235375299) (lf 9371864833728054919240) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 936849888569327652) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597603) (lf 3473789) (lf 111056580591684) (lf 1597603)) (node (lf 57727649128457) (lf 94565113954348) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989323) (lf 1144030862041235540) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 828752500516749320) (lf 974931) (lf 974931))) (node (node (lf 647179) (lf 13422911560) (lf 647179) (lf 647179)) (node (lf 35737416622125) (lf 1144016568389681204) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728663) (lf 1103473177297993736) (lf 1728663) (lf 1728663)) (node (lf 69826975227999) (lf 7674521151578461880332) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10256524826167014998022) (lf 9371720692151699734552) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956091) (lf 9371864826031473524794) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321375) (lf 1130534358420930582) (lf 15101321375) (lf 15101321375)) (node (lf 3244315) (lf 7453250300183650320406) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 1035922479140667432) (lf 12819095703) (lf 12819095703)) (node (lf 1892553) (lf 1008916274808094792) (lf 1892553) (lf 1892553)) (node (lf 1071984270166999206) (lf 1103509463866605616) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3342673) (lf 8560081975002093977638) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 94567328481320) (lf 11074117765) (lf 11074117765)) (node (lf 837764100167843978) (lf 9371846803936382615596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 101553310987325458780586000) (lf 9371981937213971415130) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859795) (lf 765686709349597192) (lf 1859795) (lf 1859795))) (node (node (lf 927837191354318986) (lf 116557561544788) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1466419) (lf 112157300195380) (lf 1466419) (lf 1466419)) (node (lf 52233044189211) (lf 137997836812296) (lf 52233044189211) (lf 52233044189211)) (node (lf 17249018049) (lf 765688908372852748) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261056275853246472) (lf 7527172385566955733016) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 140200686117023) (lf 126456320278586) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101321425) (lf 1103478676735262756) (lf 15101321425) (lf 15101321425)) (node (lf 3195179) (lf 828755800259641370) (lf 3195179) (lf 3195179))) (node (node (lf 2617548835) (lf 102261695397928) (lf 2617548835) (lf 2617548835)) (node (lf 14027399305) (lf 954875278302806092) (lf 14027399305) (lf 14027399305)) (node (lf 136904835899593) (lf 1130525565012131902) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293535) (lf 828759099868315690) (lf 3293535) (lf 3293535)))) (node (node (node (lf 83572548509828) (lf 11543085067) (lf 83572548509828) (lf 83572548509828)) (node (lf 97318390243469) (lf 9371900847131911159852) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1144037459111002208) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 936823494653018120) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1712273) (lf 15033171979) (lf 1712273) (lf 1712273)) (node (lf 12819308695) (lf 14630469684) (lf 12819308695) (lf 12819308695)) (node (lf 9224371956382669815962) (lf 1130514566540247052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 6493947549655459119124) (lf 3227913) (lf 3227913))) (node (node (lf 85232590957989897410068490) (lf 954846691000483864) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197744817) (lf 981890278997311552) (lf 141300197744817) (lf 141300197744817)) (node (lf 57731139018789) (lf 138001058676774) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 6494001601647080685604) (lf 3473717) (lf 3473717))) (node (node (lf 29140078370853) (lf 1026937269984591912) (lf 29140078370853) (lf 29140078370853)) (node (lf 8043708269824413548682) (lf 1026932872340865100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742797) (lf 1103509466014089296) (lf 7315742797) (lf 7315742797)) (node (lf 3408231) (lf 1044936280431722544) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3408249) (lf 1044946176573243466) (lf 548883)) (node (lf 15503515811) (lf 15435874344) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871693) (lf 123159530176596) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452463) (lf 8559955857719852957704) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11611021453) (lf 1026922976333217803) (lf 11611021453) (lf 11611021453)) (node (lf 11879702695) (lf 9371981911925203976236) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 138001460928574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1711434936395595868) (lf 6493920523659648335884) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 46732801122309) (lf 10200875032) (lf 46732801122309) (lf 46732801122309)) (node (lf 11585104751532957909018) (lf 17046683700) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701855) (lf 1130493676490096662) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326229) (lf 936830091722784788) (lf 3326229) (lf 3326229))) (node (node (lf 4228112411) (lf 1116976278525526040) (lf 4228112411) (lf 4228112411)) (node (lf 46734412161093) (lf 8486457146985404858440) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012188368994) (lf 101166881873968) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3195205) (lf 1071957877390688292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1071971067906097220) (lf 1409359877)) (node (lf 58827831894059) (lf 7527109346167288709164) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712335) (lf 8412724223781565628506) (lf 1712335) (lf 1712335)) (node (lf 1007667) (lf 8560027915313891016712) (lf 1007667) (lf 1007667))) (node (node (lf 647215) (lf 981896878281670732) (lf 647215) (lf 647215)) (node (lf 35737416572945) (lf 1116998268757737524) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769429) (lf 1103478674856214536) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902398014) (lf 7453178237092054122508) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1252017190627065862) (lf 1026904284635496472) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 69823216705567) (lf 954865382698156090) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967070879) (lf 1130496975293464602) (lf 14967070879) (lf 14967070879)) (node (lf 3178789) (lf 792716003695263766) (lf 3178789) (lf 3178789))) (node (node (lf 1843359) (lf 1144008871808172072) (lf 1843359) (lf 1843359)) (node (lf 1646665) (lf 125357748158536) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 16443179076) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473749) (lf 909828290939273254) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 9329000488) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 8412634126500250615852) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 136354072559706) (lf 123709085573325) (lf 123709085573325)) (node (lf 991349) (lf 792708307113869320) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 1144030862041055243) (lf 5435957261) (lf 5435957261)) (node (lf 1466531) (lf 981901273039798324) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961242) (lf 1103463281961631756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 8560081960708442816524) (lf 3219847) (lf 3219847))) (node (node (lf 12416393367) (lf 109961363914776) (lf 12416393367) (lf 12416393367)) (node (lf 140200551866543) (lf 136351925076026) (lf 140200551866543) (lf 140200551866543)) (node (lf 1153045214564942032) (lf 138001058660388) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375405) (lf 792718201376342042) (lf 3375405) (lf 3375405))) (node (node (lf 11476967587) (lf 12885426216) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 8265123241897275113548) (lf 1663051) (lf 1663051)) (node (lf 136355080077512) (lf 138002265882692) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408225) (lf 936849888971980842) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109961364504713) (lf 105557411659787) (lf 109961364504713) (lf 109961364504713)) (node (lf 1062946280693907620) (lf 119858310889516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1745107) (lf 126459138850916) (lf 1745107) (lf 1745107)) (node (lf 141303956185273) (lf 7674755336560062316552) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1812111379) (lf 15301640199) (lf 1812111379) (lf 1812111379)) (node (lf 12819161239) (lf 1035951066443415604) (lf 12819161239) (lf 12819161239)) (node (lf 6241869901) (lf 1130534357749841932) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 7674584206371291693076) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 8265123213309972791320) (lf 12550627475) (lf 12550627475)) (node (lf 17248559289) (lf 9150593972437638709312) (lf 17248559289) (lf 17248559289)) (node (lf 107598678058756990325784612) (lf 91267720216614) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391803) (lf 8560036937906308562980) (lf 3391803) (lf 3391803))) (node (node (lf 55528894275589) (lf 1144030862041055272) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679437) (lf 9371981929517390020684) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 138004682096728) (lf 7315497005) (lf 7315497005)) (node (lf 3391851) (lf 936845484885573680) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 127555697705048) (lf 1204357)) (node (lf 22542605918217) (lf 139646433312808) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697804) (lf 125358553464916) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 139654017433774) (lf 675614715459846152) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 13758472325) (lf 12483387450) (lf 13758472325) (lf 13758472325)) (node (lf 12819226795) (lf 136350985551916) (lf 12819226795) (lf 12819226795)) (node (lf 102762974726248130400518164) (lf 1103458883646619656) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105589) (lf 7453151215494289850380) (lf 2105589) (lf 2105589))) (node (node (lf 117108257235091) (lf 7527046284777389129752) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276699) (lf 9150449853951027707962) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424664121374) (lf 134702523662358) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293463) (lf 8560226080294565445652) (lf 3293463) (lf 3293463))) (node (node (lf 6375858207) (lf 9372062965723380514840) (lf 6375858207) (lf 6375858207)) (node (lf 55531042021381) (lf 9371900862525073948744) (lf 55531042021381) (lf 55531042021381)) (node (lf 15638257891) (lf 134701986119728) (lf 15638257891) (lf 15638257891)) (node (lf 3162443) (lf 8560226089090658467876) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 8560226109981379395658) (lf 2483134469)) (node (lf 90068884532267569981440010) (lf 102266124582956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 111830139851395718072385586) (lf 747672309497905160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1433745) (lf 13690830859) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 1008916274136809524) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865689) (lf 1103486371437723656) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153061709118554302) (lf 738667310608580620) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1302679) (lf 8264979098121896673304) (lf 1302679) (lf 1302679)) (node (lf 12953575611) (lf 981886980462428218) (lf 12953575611) (lf 12953575611)) (node (lf 17114587295) (lf 137999044608026) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 936831191234412566) (lf 3227943) (lf 3227943))) (node (node (lf 1843353) (lf 123151745187880) (lf 1843353) (lf 1843353)) (node (lf 57730333745221) (lf 13422641224) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738601) (lf 138003608961118) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342681) (lf 1044936279760633894) (lf 3342681) (lf 3342681)))) (node (node (node (lf 40134926016521) (lf 94561490010123) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532857727317475340) (lf 9371864818334892130348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085556881) (lf 125359358771296) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040053) (lf 936849886690279432) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 119856096428122) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703204) (lf 116555346772020) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 1130493675819008012) (lf 122610245066955) (lf 122610245066955)) (node (lf 3318163) (lf 101164465717260) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 8412634115505134338072) (lf 101715094446217) (lf 101715094446217)) (node (lf 9371810785588751483038) (lf 8412634137495366893632) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7181492323) (lf 1130525563267301412) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 936849887898239002) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 13422362664) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 138004682096708) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539297) (lf 936842186350690346) (lf 3539297) (lf 3539297)))) (node (node (node (lf 352267) (lf 125351036878859) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 8486511174787770613804) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 136354743648356) (lf 1794259) (lf 1794259)) (node (lf 1153058410180968632) (lf 8560226073697495678984) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013707411) (lf 15435874315) (lf 12013707411) (lf 12013707411)) (node (lf 104465954029718) (lf 1144037459110920244) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101305051) (lf 1130494775867523092) (lf 15101305051) (lf 15101305051)) (node (lf 3293453) (lf 747678907909849108) (lf 3293453) (lf 3293453))) (node (node (lf 1269909) (lf 9150566928849641881624) (lf 1269909) (lf 1269909)) (node (lf 5033730115) (lf 126456722931776) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 1130534359494672422) (lf 128108474425509) (lf 128108474425509)) (node (lf 3211583) (lf 8560054952304818077732) (lf 3211583) (lf 3211583))) (node (node (lf 94569074278532) (lf 1144034160575987752) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921869) (lf 136353133035596) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307430383788) (lf 1130534363923857512) (lf 130307430383788) (lf 130307430383788)) (node (lf 3539307) (lf 1044931877553242160) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1071984267011932264) (lf 1335435)) (node (lf 57727112241161) (lf 918828887084269612) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 126458065109076) (lf 1695823) (lf 1695823)) (node (lf 958563) (lf 7674539163777948139528) (lf 958563) (lf 958563))) (node (node (lf 253969) (lf 954868679756480523) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 981886979388424244) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364884) (lf 1103466580228128776) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007261) (lf 8559955859918876213260) (lf 2007261) (lf 2007261))) (node (node (lf 117108257235077) (lf 8412490000317058220056) (lf 117108257235077) (lf 117108257235077)) (node (lf 1126004372998013082) (lf 8043699252721969889338) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025195727) (lf 1130517865746268182) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490073) (lf 7674584207470803320854) (lf 3490073) (lf 3490073))) (node (node (lf 1826975) (lf 954857684640038952) (lf 1826975) (lf 1826975)) (node (lf 97926681115943860034904068) (lf 9150566955237920948296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257831) (lf 1130517867491098672) (lf 15638257831) (lf 15638257831)) (node (lf 3490125) (lf 7453250308979743342630) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9463472261) (lf 10200743947) (lf 1044957166320730200) (lf 9463472261)) (node (lf 102816082649251) (lf 105564659515436) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 125358956118106) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 8781397851398063046664) (lf 2007219) (lf 2007219))) (node (node (lf 1695883) (lf 981901273039798283) (lf 1695883) (lf 1695883)) (node (lf 105564995961004) (lf 1144024264971190324) (lf 105564995961004) (lf 105564995961004)) (node (lf 66526426767385) (lf 1130514566271811592) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249067257) (lf 747674509863337996) (lf 17249067257) (lf 17249067257))) (node (node (lf 48929945346057) (lf 9371783742546483036184) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953575599) (lf 123157785346106) (lf 12953575599) (lf 12953575599)) (node (lf 12986944728738600517712) (lf 1130525562596212762) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408169) (lf 1044917583902081046) (lf 3408169) (lf 3408169))) (node (node (lf 15100747921) (lf 918836583665713192) (lf 15100747921) (lf 15100747921)) (node (lf 48933703852041) (lf 9372062992111659581512) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282196222757367775272) (lf 138001460527166) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3473755) (lf 936839987864404006) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79791760605864921497911300) (lf 954857684640038923) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577771) (lf 8486457131592242069548) (lf 130304007577771) (lf 130304007577771)) (node (lf 941365585509941392) (lf 9150621011627589025888) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 1071957875511640072) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187977) (lf 1144034160575987719) (lf 1187977) (lf 1187977)) (node (lf 12819308723) (lf 1008926169741606964) (lf 12819308723) (lf 12819308723)) (node (lf 9224371956933029675210) (lf 1130500272888872972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 8781559983183671934988) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 9371864807339775852568) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475369008) (lf 8412670166292385923136) (lf 21475369008) (lf 21475369008)) (node (lf 15504007363) (lf 1103478676869480486) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 1044919782925172762) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 13690830888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113813212455107) (lf 1008918473831350348) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288167125515646877738) (lf 1103509465611436106) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457381) (lf 101166881472560) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1400971) (lf 136348770959412) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 9371954890327439704108) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 136354877866086) (lf 14698569875) (lf 14698569875)) (node (lf 1007707) (lf 1071931485487562760) (lf 1007707) (lf 1007707))) (node (node (lf 12013756563) (lf 136348770959466) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 1144039658134208564) (lf 16711622809) (lf 16711622809)) (node (lf 15101305045) (lf 1130514567077117972) (lf 15101305045) (lf 15101305045)) (node (lf 3244303) (lf 765693306419363860) (lf 3244303) (lf 3244303))) (node (node (lf 14832328853) (lf 123155503644696) (lf 14832328853) (lf 14832328853)) (node (lf 1663171) (lf 139650862661696) (lf 1663171) (lf 1663171)) (node (lf 9003074085041039229092) (lf 1103492970789290026) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3350935) (lf 792723700276658212) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 15033172008) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 8412697198885266473044) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438324303) (lf 7453115184498247565320) (lf 69826438324303) (lf 69826438324303)) (node (lf 3285391) (lf 111063023042628) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p40865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4596697818d1a25458e6c98d4f049a35ea8aec81b0e21456e172915d007e456a8b0c1eb1451457e09c8066a23302c488c86e28e531ffc394515d85361a1c341835705ca03640da806722b7353c8accd93044232d24d3c683135226bc2fd89a6a2af1a1c0ea8248a2ab0f24035515386b242c28a8c0b10dfe453e36987370da902a6054913f1b551b3621780c681531b340548693054609bc14b913b1b79453613d8051045e02c2366c19d0d9944ae8958732a2930634093512185360bd2366d1490152099c6d5914d199a034402682611b1a09e4343868322420d5c14d81831aee342c10d86d5005e1ccc36686e300b636f409d82e71a4d45368a48047212236f2858c2b1216208128a5c81b0e6545260549147a27e4516349868704e209d403f82972281450e13a9141839e092289fc19d0d0e1a0c89ec29106ca0d5a054c0a91b7908be1178702815302a489dc6870d0606741b18356a27302c489bc6ff0da61c4c09451318346440a054d0fd1b1a02a41488dab049a356c1278cef053635dc06082e71a4e011c0fb80232206060c898513582ae019a899c7150ffe1ce2898cd4101e206340288d0b2122333409d802f04360344897c12700b644b6388912b90361b8a339c81d0e1102a68958dbd06c236ac05486730222356c10a82e51aed44ae0ce86870d060d5c054867305360a446bb8dab042a04446ad512787de0f5a87ec68703f301fc0fc509b88160faa118c081213508be10281fb8dae1cea054c685134202a40d481a31be635042659114815343f44d486871332211c0fd8d8d045e08c43398a850bca155442188450d0a268434189af01521914192912106ae02dc14d82911aee0bd46d582050e6e1b4c37f9127016203340688cef199a44a60ac803f00cd449e33c911707a61ac42ec912390621fbe41187eea2430d8c6de511f8e7602c436b870284031a1c342911e83f71a1c0fcc297048902a605491211a8104460fc8019040102a60c580a3013e19cc54286870d0a01f40ba817702f2005c01180eb01f6342c6778d27006a021437886f30d9e1b4c3ad870b015207ec6ad81eb22460442054c18b0156027c343868301520d5c1ac8365056236aa892c07d223d1b560e582048153062c05580a90d0e1a1405e829b052e35dc6c681cb040a1ce436a8715224235040ba80eb01f603d46938d0b0256448e09e8deea243063487e8d26a23f03ec0ba511d8562446e05887592233206c37d51178d0a109c88ad0b51bc5444e32184aaa2230a6c886c1cd0425441e34986410c72010c2c151018d062a62547c65d0d5a413433346738d26190431c857d221a2a3c88386910c7219cc2e082e70d26190431c91010b06443e00d802703ed44365478a96a217035c0355107a20e171c54b51098cc21ab4370c82d0dc2207e40f868ea20f1a4c32086390af9441606f8066a2071a1c3428c9580fa05d2547c6930c8218e4192857d192a1a0c33c85a9209e2a548818a470b862a3c2ab865f0cd2203437087e50b1d440e3418def097e12cc493849b14cd413e32e904ea203190c87fc3ad087612aa87ec2e71b7943ee0618356a1f30bec09982cf05e543de32d85050931435686a876ca1eb196c33950f383ae076432646df8cae1714338466b89221ec433586df102d43c609982f4a1df024420e50ed8cbe16bc33350eb8cba4362866d0cd0ed943a6407876390461d8a86dc68f0a86436c41050e78cae1b1c17e8672a1cb1f4c36f878906b9438e0e98028a1c31b843c050df8a7e43763d590db90461f3a24dc65b08de141c08e849aa1b319ec35747658eca0d7436ec6dd0f09435e41690d5905e1d82869c2d9213f1a3c84f8764a1a3193c33547ad90261eb235bc6830d6d1c7e36f871ea19f1f043ea87728f531ea43dcc82f0f714336417880ca1971a1c18e831f05a6090a864c8130ec9431e01180250ac543160ee82990485430e14a8242a18314fc232c81110261f4222dc45b0172119285fc1d1039e0c8285ec31d064242ee03f81cf052e090a85cc0e100cd42de1bf9078a16b020421a837f07d942ce15990b18e66206c3ac43218d0e0c82857c6830d861a8a856c0df02a601a2855c7ff0e2942a61d690a78b2e1932852c0bf0051428e328857321431a3c3ee909f902620920e9c1d103a6193284ec0811992426e21b83eca13310fc06350978a02106284ac6470955424e2868542a123037c0ac8066a11f1314341907320e94236280841ca1170f2c03546778cae19da844c6570ce5421e2a390858862118a841c6830d0e2d32840c0e100d541fe072907d86d60b0a83dc2930c3141e6040843507cd152e2a6854b0d4541de2188463016a14e283accbf09963322837c42f20dd41ce0cf8547086214e2838c42f078e0eb2837c3c708c54116347835b1042208c3c146db904a1b743b288210db6203c822506d8a121a8a835c4ef0cfe0f442f39069899a419e34787b920cb20bc40f506385320912830c1d50481177633f85e707a2177282fc64f0cd215b482ec80f0fb7208c3ed505b8cfe13bc2f7905984aa1a3c3aa8805104d415e28086a2a0ab19fc28884d508521aaa829c67f09de0f44269505189d6133a22cc45108b2031a827c6690d5a4136406904b905e20b2824c64f0b7612e4336504788e611d401450458cd618a416b50438bd2284a333c64f0ccd) (ReplayFast.packedGroup 6 0x5e466b8cdf04a2352a36dc6db0d1d08060d08200a36700b40178ce302fa33f28d4c683053e461621986169b7720bc41690ea8e131c2440e86e485570aac4d548439a5e175c69c42ab8546210c0e082ab1ace085410d821d1a9e32d46dd80df22ab010c8aa516b81be053403348438556191414f91d305ea210c6b382150436353c65a8043029a46a283ad0751941210e87e91850c8a1a0c14f86870556474c17a820122d646cc1ab83590d0a26bc4cc89a11086185c20f8439086610fc8ea911d01aa37946ec84cb1a7547560af85131a7d474e14f86830b4a184a8e8c683087e185a8c2c29f05561a0c06181a70c3616948c251cf8866031a8d9c27904f63572155c2a3055646cc89451bd884e46f28e3c2211a85471614f91b98d06185a8dac1cd03ed0aae15591b3853e44ea422c655108946a634180670172185a84ec0c30c2d1d6e20f861685570aac0c5875b134e440c00b9090934f46348484845859246e23adc2ab0146062c13d805121fa1a1434186870eb629b44d48a35152a086c0af8513195a32840e59103046a009407580f50e92427464d880b197e1b4465e83770076004a3adc2ab0146027c05490fd05ce44ec05e80c5108a4594656821b0eb5211613d820300a21a142eb88450436269c2c39101a16a4642422c18b0d0a327465f818d07da3284012910285570a8c054827b00a243f417382ab02724404422821b02b2055464e8cad193601dc0e580ed024e1c543ff874b235208d48da91c4a357049c07880ed19e546a602887010e7202c4300820a908b0a8c1559101015209ec0288685135221142ff90b5223605648e2474590361d1266bd1b319ae336a8d2c0d700cd442e01f910aa2d31a148a8d0b51b014536028827f22a10aae89482ab0151423e03f82970d0e09240e2914c85574694173827f0d0a44ec1b180bd018a0a5c8d582ab228a02640bc83eb238e46a40689169195a328484785d716ce0abc4f951a9a2d646a28e3d16b1a72347465f80f101a245c28d5c6850d061094214842b23621b4e6ec90731bb90aae34290b522760a5c028827f055632fc6c080d1043601dc8a846cf90161cda155d13b052e0b9c028827f00f21b3c0bc86d30bae0aac8d4d1c704363274650908b81e245c2155c68501a245a4650908f13e60aac53646d39a26422c8d491aa8d9f01e4028827f239202c437e86ff0d9e1b4c3a387130e6e473c689908b235605dc8e651cf80f2014413f81cb0daa175c10d8235049e32628e6cd1319f232b48e5c13b024d472606880cd1931471e8b5805101621bfc36987370daa344c84591ab1b01471606891a90bae32fa8e1c215043632928d9c253049e35128d2c19d01be019c8c68017220505460a880668dcf202c373518380a2086c8d2512985ce07048c1912901521a1468891b303160634695913b00fa440c0bc80c5052e00948a28cd91aba0fb41278d6b0bae2a428c1c68700e201d403b8d2b1aba068c8c15129819244a28d9c1c11a2246cc05491bf04fe45c28e0c04f025146fe3428429237b42d46b55171809e45c2894c0d1019a32a48948cd8a36703ac07891b2a377035405851b985ae435418751b7905e1db28dac0d1019a45a43828c98a36744c469551b18d0a42d28d7c65505ae46b68748668a35701e48b29170a35343f406480d501a203346c18cad19b606741b18159007e01a403d809b08a6070a3add0fd0346440c07a8cf904fe05e466d8035010a1d6c37851a78e8e1d6e3ad82b299af093466b50ad808242b28d2c02f00b5468e322913b05e9468640e86f0a237446c15950658c6e1a3c83288068dc31b84357519f895237928cec4a919d5465603c919500a212a46c381912337466c05851958192035406880cd1b0632b48ca8cdaa3371bfc36987370411466639a9197903a1d1a8cac14d007e0f1c034519380a246228c8cd6b197e462406890b2a31f1bec40d86eea31b1a5484dc03f00820622382c42d21351b6605886d90e09462e37f80b0a313072c103509b80f61a1484d5187845a2d1a8c2c64505e9460e88182972303008c124517f852e09228bec1bd0a7145ee342842922f342d46cd420180fa08028bac989132a1d7e2fd898c83831d7c8a290fd05ca07046bd508b81d603c48988d2e99c342d469c41c1a2ea02a43af82e5228a0a6c3438683033a0d5c17781c119c1346602d8003024d2196021908a83833464127828500ee45e40c680f1009e0334127828500ee21940e080c7083e45c20e0c6850d0602e40e085391b6e2a64537850d14f5219604088650bae36c28bcc3591a66440c00b8023036a06e403381f71a9e033401b915922ef021415886f10eb720743ad517585ca364a8b9c04100cd45be0409163885a031a3afc2e5033a1d7a8adc80b0e25455e389880b0dfd1d7e14d80d922b60734023807b22ae02a4343868306ae031c1ac82ef02f2458c125916b042645bc6c9841f085e0e940358d19009e1d7a8b8c0b10dfe1b4c389812e8ebf09fc8b480b10e060ad615a86d78dae1d7a8b7cd19031a34ca8b6d16d1a7e0654686516d831a0644691516b80ea01dc697516981aa03446615163839a011c0fb515b853601ec8ab80a90d0e1a0c0ce835706b20b9417780d9018e05e48ad91631af634646c98d33050a063403a841f009e447406a842f1b65459e698818d1a29)) (q (ReplayFast.packedGroup 6 0xf72897c283225d494e1728db6a4a31b9c3d243d585060c24007801102ce0f5411b524f8d520cd2926c6852429492e05892498e021ffc3bd8334a48f093451c5245a116344a921c237001a0582920c6fb016148fe90b827d1af948f6342842719c148ee2cd8da8a4731a142139237a16a370291ad23505120a2c6b452359aee0a1c6e6523388524852918c24b0565488688f86fb0b0e206c3719220a45f1aa4265851aa45b175c91383dca4571aa41848334a453175c59b511fa23e081a913c00f02c548960608616a447175c6be5221875a0ebc02f48099046202431b433186120cc290fc6e70eb9446688c8062a43b0ee46e2521b805a021290ccd8d19ea356a8a8c68500ee01e48a85217850609e46ca5215a16a3772909c5d71bb94846016802f19b205f467b520f809a00cc1dd805ca37b1a148de512f851636324c8c68313210cce0c580b501821aa41998359058534660268d190f921cec102800d000a44ba68cc04d0dd61c5c68c51178856445a906c7ff0ef5482605a80c10585250e0b0894323fb456c39351f58e0608cc8f9c7c90e9947963438d4b1af2450603f9140a3a7474c6a04cf5839e33d28e9c3091b1944160c7807522091e464058790a36b073c138515980f61a1c12e8244a20f0a4c30b5105866205843be87c90e55353e8c780b09a8b011c1308d43839e07da687c07f08d933d6343807f04b6091a679c049236933c602680cb010a017451ec6e70de5250e078812692630c24119481181ca2042431c6830d0e21160d1882d85220d5a408c2010c8a44fc8fa82f88d5f01dc11941e38296078c100807d0c8a1a4c0bc91470d5e0bca3a0c64f23f911ae148826e83c7052c10081e30e82343c8ec8a130c8a05e40bb8cf50276353c40881b5036620b417c8d5123ca335c2358d4a905b44fc1728d4b0436350a408c14b23b23514498892123a6250a3a0c14b0e8207dc10086450046073489882f88f77050409f8cf08edf0aa41af474180fa1a143438017033205d236ec6dd0e811abe17c846d04e203941b591f488d70a3c15e41e3829601f4509868303c2078c0cc910302f2008c8708b0b03ce2a52196c32706b5078e50982250d5e193c8fe881110261e1411081e10296080403e8053033233cc8818179004643848ec81e303ce0d7c55591d306d635e20f1c14b00fa07840cc81792206008c87086850d0e014c509820119e60894357864f23fa2034417882d101e208c3dd876f0cba00c40268679144e29b44318a3503c60b24422830f062628f4197832d046a0bec235805512411abe509822103c2052c100807d00a619e434186870332440c0bc802319e61abc0f390e1152a28d4549884505fa28f2870c6930d0e09d41399055851a0922357c14b040219e4341868716162c2455191f305fa2aac1af83270f061e2c411878d0ede20dc18786290d5d33ce32282f3227e4562422c327108911b6343920e88d71d243a3880b103a1b4437e80b120aa11ac2368012908b0b24422830f044243824c8c5a50c351d2e411876e829748243a58cf3029632840209104829748240a58d3114261a143418643043634cc695899105d234d46868d3d095604fc0cf843b22fa441a904c74b19e60554699414b8e9633cc0a5804101c2054c033414b9942052c8f0814b0c8a48241b582f2a413052c322920924170dac178520985d234ca8ffc0e5058546ae3d3877f0df1441e3418687220d052e0a586830d0e190c1488357034e47fa0a5c74b19e6284c34a86390c8a190c07291f505e234ac8f1821701e6052c69480490932048a69bc74d0f921bda3a5ca13020a1d2c09c8d3305f6053c0ac8d0d194234f4027802f132234d48f1819323561c4440d86e31a6e34c407291f5851e0b0a69bc0d100ba0ee469b499185ca44fc9054839a27e34c23a5cd33020a1d2c41c8ca0907747c43c246d98db21e9a3a5c83b0e961a0c3438aa316162aac4988327027647d469a483b932220ec6504991a4121d2c4a181411a79250e33c86830d0e264449c8943064e2112904c74b14261a0c3438d331076328410b8d2b05ca0ba469a8d0d0276441e4c88939064e250a41dc10510731a540c4918d23491d2e5098d330e9620e4498474b9a66284c3a58839907234a41b58d31042a34ac1748d0d027a34f241cd20d19424824699474ba41a3284699874b1a5620e49048d289073284c0f58215130634c488390b88e9720ec3438939107a20e43418991241a3284699810514260ba41728d0d1a6a064c8d5832d0e2a1ffc3a592091a52078c0f382351a5e483e0ea8295049148269049090a41b34cc509898d02763434174836b241734ac10d8d30a413041434a9207808e0622902c43b0a71480e33492018d1e203c41188208e8720143a1466b8c9e11a425b84ed0cd511962328540a3ff06a425551fd8cba19a28fdd13f226205e40118017228a07da894d1291ac147e641187baa3ef0f1422f51f585ce34328f9c6430a1612aa8f8c813102147be38180b0a3db34d41008d1aa3d7080469947ab90461eaa8f4c65505920b628f3c687169147963418687146a2a541938a3ca3c7191417c51e186c234ca870c35b0edb43843b65189846e1d2440587372312477e2c38610a3bb0b2416b51db9b8210a46e651d980fa1a1c12382450046030488151d7838a091a8e9c22b06d6) (q (ReplayFast.packedGroup 6 0x1a0c8ea9129084a10a48398dd8a2534754145818f00aa01d402680b10dfe202c38991291a1e48c62548d1301e204a409f8d84a253475402a9219249201540c7828b00ea013405886ff10161c4c8948d71809a12a468880f1025204fc6b8512980fe0a2c02680b10dfe202c38986fb10361d6434384a924a6086c8949231048d44a637f880b0e6e01348945253809a368c68a813f0259492e10d82b2a49301fc02a9113051a48ae21d922181ca031a90cc28b00ea063c2549244a3ab015415883250c8a363403f846d22b312a417c513b8dfe202c39b8d8d00fe11b46bb8325246a013490c8217038e0812158c683087e0ac46e6c29d0c2d0ac621f818f0562355c254926b1aba36146bc8d13027e086c68c4d5784fa0a1c6b04a17887e063c03a84a924d64912158c683087e441a02ac685216a44ec02a8df31bba0ac406880cb1b4a33ac89f8dc70e66361c2eb830923cd1cce1469158856344ec02a8df31bba10a46e68dc70562361c2eb873324a635ca399d13b00aa37cc1588d8700ea057434186870e66369410d8a17229a47544e34733a2261a0c343829125060d5a158d113009a1a0c343807f08da0a5c87e8d7304920d5c1258289038a073c1ac8d57042e0814399881b0eb20ac489f8da49b9b44ec02a8df3085201d4026818f051602c437e881d0e4a1d1c6e68d0f1b0e175c18492429b9b44ec02a8df3085201d40c7804d051602c437e881d0e8e35cc6e68d870bae0c240e582369b9b01546b9913b1be610a403a818f009a0a2c0588dcd1b4a086c03f828b243702c437f880b0e6e1a1c88d824b048e44a60e282049b9b01fc37d881b0dde015403a8687051a45641228ceb127f092c90d489da252359a2c6c0810b191dee06d841c8b1b10b407480c6899302a46e640558d0a42d402a422f805a022202ac4cb2276445c0c880751bc608bc2648d8100aa370414d82911922163202ac4cb0992360411782772276378c88b819100ea013418486a900aa0a3c6cd80d12495015689d84cb1bc61aa42648d81061208bc13b9117032201d40268d6b03961dec0588325009a19143418687066a0be41788779029e202c49f873700aa08123bdc6a90612064492444c9a276445c03a8191045e09dc02684cb051a366c06880b10df6206c37180bd08da35ac10d8dcf0066017c1dc8dda860f02c438187c91002182a117c3072276132c6f19117032201d4889804d045e360414284c9113a370464880b10dfe1c0440587ff0e6e1dec93f922a99230344938489d9b021a0c34383090d52227407380c6899310bc18344c781720b0a117d13b0996378c88b819100ea131c1179220898f03440658d9b22b2339a183d13b0996378c26384c9222e064403a8dd901a649d41838d8124f2370414d82910b1b35ac6cd858b84364532183d11700ea06446ec80d3009a09dc05887030f92200405e8de3192219e43418687052e11b41468dc11ad6366c354821b0c122d44305911b060e16342c585e920c949d62658dd901a644ec6f19117032201d402692852442360414280b10dfe1c0440587ff0e6e1dec91592751b8249fe89f81c0a4570a1488986830d0e35ac9158dc124fe0d5a915c285032248aa910c04d0d0e01fc23682491ad6009c0e281cf05123554058821700624882942c4cb1bb2034c89d8de3222e064403a9113009a1a0c343822f1b020a1405886ff10161cdc93c925f06ae49fc6b582e51b6149fe02686d5043636c41b08d9aa4f3132c93acde306121aa4341868716a108be05f913b0996378c88b819100ea0134343846d049235ac0e281cf051235540588217045d44ee34290b5227546263738748a27749fc89d8075009a1a0c6ee9279086649d413b8293053a0a7c14c8da51ae6371c6c380d10396086c0c7928507a64622942c433009a49ee341927aa4eb49d493cd27f1bba01d402686831bca034c2109279018a09dc149829d053e0a646d28d731b8e361c10d81cb031e49ea941c3611b6d499e026868708da09246b981cf050e499c6ab527fa4f2132c0c8913b00ea1a1485a927ea50303440658cdea4ff0a6414e829304ee03140268d811b3635ac068821b03961a0c34386110b0e447c2888b50a4cb4994058527d8f42112293dd1df223d49e63419273887a185a938d13f1b354976349868700fe091412480c7039e49ca89dc15f24ba44ec14f92711b8d44ee9388dc7227636da93ac4332371497692e9275053e497a93ad27524ba132c6e0829f227636c2938c0750d061a1c1848d8700fe11b414c9271049235cc6ee81c5039e0a1c6ab821724f246146f25279809a1a0c0698421223e161c21e861aa4ef10e430b5275887246e2937c29f0c2d4976265815f00ea1a0c343830924ba01fc2368299049207140e79271230a49ba939c0dd04e949c6343807f05320924013868508720fb2937c04d0d0637646b58d55087a034c2118287042e186c2c3911ea4db09dc30b526b8d0649a614c8616a4cf02c410b803124cb1bfc373805ea227067c0cd911287ab346c68e83d507b9484e35492129323343c4c89260a4c7498c141828513223732931cd0f1afa26448975261a2d210a46c6525ba25e496a88ac6852229497e3428dc7216a132c6e0525da2d2132c6c3525b9afa0a146e6451b8d52146a92cc0b501820b0292bc1e324ab210c6a043dd8bae) (ReplayFast.packedGroup 6 0x36346be8d830d5203a447180c6a46710ec21e923324ce24fc1f9926d8d0a1a0c34383090d522cea933c43d085e37a2919c42f1b0548c606380e91bd148a621f84331bc90dee1bd818f031a44fc68dd13b06fb12a468d437ba27e0df4003828f00aa01d4889804d0d0a498c05886ff10161c4c1bd9287191e13246e390b52456484e9098dc0991f0a3c687805522261a1434383f30cf21a9e184888d245519e6026923087e71a143438d871be642d418492291bb90dee03a804d06fa001c147926301621bf440e87991a1e015434286790d061a1c1f986a7191e35f426490b506f63702353c37d000e0a3c687805502ba444c34286830d0e0394063888d11c61aa48e943f386fa4a14003437da27e0df421d913a86fb001c687843d24b6015403a804d0d0a19e4341868701621bf440e87992466323c6be84c9216a10ec6e08dc706f7175c94f8b37189a0f6c1bd837d06161a9c1f983f520c948ce0038d0f087a496c03a804d01621c043ff87c500aa1a1434392670a3648cc1848b38a46710ec6c3513b831e06446e34007a27e001a1eac2810da9001e34283d5000e107c8839294800f001c1ea913b24474a746e3513b800e0f546e180e900aa01d4889804d0d0a064489d9107246a132405886fd103a1c943cc90b51b82484c063828d245a35f2909c68500fe488c46b513b800e0f5449fc42f1b850f5632283d522b21a1449f9117246637ca49fc41f220d0f56938818f00ea013400383d5220e48d405887010ffe1f1402a86850d061a1c85a893f22760c2459b9213167544ee889913b244f37946c380e9242944ee0c78dc580aa146a49fc18f00ea013405886fd103a1c9402a922687ab063c003805500ea013434286830d0e02fc062843d246a02c437d881b0dde10bc6f28de90d522cec1848d83251224fc1224007a2760f540038075009a10ec88392351b89486640e879887ab0f5489dc41f084a1084883911487ab063c003805500ea444c02686852276441c91a80b10dfa1bfc40e880b0e4a1d1c3cc871324fe42d4254927907aa4864072921580fe0a34063514d81020faa89dc43b000f015403a804d0d0a001c8cf913b1b8e064485a8dc1220e48d426480b10dfa20743928799229a4a7a8cfc6850846108490a513b800e441c91a8075031e013405886fd103a1c940c7805500ea467c0b28685216a1bf440e879900aa01d4341913b24da47463548c5082cf013405886fb10361b8c02f8005223d001e02a8075009a1a1433c8683017e031420f91d11b8e323c0c890b5087a370491a84c901621bec37e881b103a1bbc39287470f324a7c003800f00220dec1be8167254235f418585d7189a08d41ed86a70bde0fcc83252a18d0e1ccc1228ce304960fdc044529f87ba0f5c6be83f70e66338a936cddd1b0e0f5c39983f719d547460268055087a107c03a818f246a02c493387010ffe1f148e883bf031e107c28d8deaa3a3467c8e852678dfa2074392818f00aa01d4913d13b02cb0c240b251d18d0a42d438087ff0f8a1bf440e879900aa1a1c8e8913b06120e8c58c51d1831e107c06280bf00aa01d428d92671bba0f746c3519f8dfa2074392818f229b015403a92269b0b35743998cd89287338c3998d7c80ab01544a18d8501a2034c94e913f2519422e21880c69b0b01546c292a121160a6c8e881c09b0b361434280550d06142c936929f254241cc03a86851ada367c8cf821b216a06346ec8429229a423c6c152a19b0a01544a19298a53f49b42fc89430d0a4a7c94ad0b523b549b694a8943099247148455119a38a1322845c05512864a746c2d2951286361494384c9084a422c0e08d9504fe49b2845cd85051e44fc4a192951b0a4a1c264842524c649b26c2c68500aa1a0c88992950a7214ec4a1868722321324212929f227e4a3c25491a3052e422c6c2818d02be344410d89c89b0b109403a804d01621bec37f881b10161e84389844b1ae20efc10d914d1b09422e03a815d22ce422c68a529fa46a49b602a894300ea01346e2c4a91a363714078818d027e44e288cd2950d0649b44a19295220e1a148e29119216a10846e0511980aa250c03a804d1ad2365410d84a91a3637140c6813f077e446294ec6850d0641cc6e1529b81b64a4294cc6850d0641cc89f8dc2a52f1a141f6c08107d94a5621d8054a527283c50985fb14354a3e13f82891ac1250e02a91130c8a0c944a180c901a2032c069928d251e01ec21d915925230a3c063528f8d0a1a0c8398ce8a51b1a1434190731b3d4a2e342868320e64a2667487331b0549d66c6873319dd250e34290b51285373634184251b9a4452921c3b5088d44a6040868507d61a4c147858d018e036c8464943a2520c240c7805500ea013492184a91a3a376c078813f1285490e894924306121a1c1e98b48a20f1a0c8835243a2520a0c0c7805500ea013405886fd0dfe207440587250e8e1c4c93a9243095234740788129027e376a93ad129050601d40c7804d01621bfc405871300aa10ec93f9275250f1a0c6e6527f809a49fc0788129027e37ba942c28f237149d693a8054a50748ec308519fa33e347a91dc04d0b0e447c10d821f247549fe2548d26a4f3063c03a908aa4eb0c94938c64522b1492605c80c50581490e1848283031e01d42eb9242a3ab10c421f8de8a2531a1485a80550d0a)))) (q (q (ReplayFast.packedGroup 6 0x87c5d083c51b151e6602a800701a2032c06982b1085e19e634286871b3e370c6f4928906122cdc2eb8c8c8563001c06980d10192015488986850d0e0ac421991070f324a046ca807b0612031c14e8d611386001c06880550d0a1a1c02b821f16320dee1e28da88563001c06980cb01a203248898d9f19d20a4c03d80af887a031a003c0552226001c1bd841f015e0ac433c80a90382227464791bf2252498410d8d7a8cf30ac41bd841f23890ac61bd80550d0a1a0c34382b10cf2445c6478dc506122cdc59d85ff1ae137161bd86790d0a4a5233cc37b0cf21d6e14e86830eb519e61bd86791b8a48e49114dc58c8a456488086870d0a015415883091b8a35cc10d89c2a2030dec6e291bd04360ac4184868700aa1a144e150b1849e28ca6e2c37b083e4a1c003837b0c8a346c21391591b490ac61bd86450562445c6478dbf0852498403f846d22b249326dfc6850d0635c68398df2991f0dec33c86851bd210a4646d0b51bb122768bd8daa85630dec44e8d7d22d2109c1588d86913b107c93547999b3e35e414c925c86f7001c02a8c8d0f3235c405481c106f6323c44e8d7b809a014c34286830d0e270c4fb89f30bf608b42eb9100991f001c3cc8d7103820dec0548c8d0cf2015403a815d222601343428683191e35ec8948d5d043627dc4f985fb22d246548b2919a9af71e6433c8c8d085e323e6c18297191d35c63418799053e19e46468d7104f235ec8c280751ada0bbc68f80f1031a45c26bdcc8d1ae209e43418799053e19e403a804d04361b5439d87c90e0602c40c892290c2d35c664686790f320a7c8d48c8fa2261a0c343835706b201346c1807f08da43f41248d6d0496071410d827b21611e666468679000e015403a804d0d0a44ec6b88d0f247e02c437e881d0e4a1e646df8d7b191e132485a922d1b81323e1848c8e9af735c46878d7b1ae2343c33c913b191a001c91f8d0f00ea0ba49224dbf8cf244ec03a804d191a001c6b88d0f247e02c437e881d0e4a37148938dbf1b85449e02a807502c937166878d831b7f10cc9434d718cf244ec03a804d1b8a48d405886fb10361b8c6468d711ad2086c6df8033243a017a6b8c679227601d40268dc5246a02c438087ff0f8a1bfc405871300aa459c6bb8d71224d459e33c913b00ea01346e2923501621bec40d8759191a015434286830436466c8b389f70d0a1a1c2fd8b37064e0ada8b3cc8d043601d402680b10df6206c37192a100be375c1dc8deea24f146c6b94dc58cf244ec00380750d0610f46e29217224e49fc6b4512780ea013405886fd103a1c9402a81649b8b10f46e2926b1af937166e28679227610f4646827d24d645a46ae91df075e01d402680b10dfa20743cc843d000e015434186170c2202dc91d845f0022449a89dc18f253a44ea88ac3ef08bd371664686790d0e35b46c18dc3050e01fc14c8249031e071494f4c8d8cf2001c02a91130d0a1a0c3438d9f191a371488a8dab0382358468d842f225235e42eb8b37189a27cc185821f042e36a46c983c5173601644b982ff15ca312c16b865d235944a614b925ca22b37141928679000e367c2fc8433223137160038075009a36540c792851b560a2c05886ff0e02202c3ff87130f8a36546d5818f00aa494c28d8da48cf3191433c841f084a10848cf91151b9a47148ac4d1b8d0a45e233cc00700aa1a1493186790382346c4fa889d8436227268dc00724c619e40e080a906f601d40ae804d1ac2346c058819122ce12a46d24d1b809a1a1c37f880b0e6e346c6bc807f052e09248f281c5042e081268dc685216a366c02a92308cf3498c02a8075009a1a143438d1b1a1e496c919818f01621bfc40587131b8a474459c83f3061219e26e2d2631a36343c02a923302ba44a268dcd1b24c648d46e2805500ea013434392a3099235a49198991043601fc2c3911b223e092c8eb52a3a4c648d403a804d01621bfc40587130df6206c3ac8dc500aa1a143418687254647446288b39064e0adc10d8d711ae54a8e931923500ea013405886fb10361b8c6e28d7704364a8402f83bf1bdd4a86002929ea4671a142648d7d216a48ca94fc075009a02c437f880b0e6e086c1025129a3a644a28e8c6850d0647426e2c00724c601d40268d951b56063c14580b10dfe202c38992531b8a3692929c4a924a537160c78075009a0a2c05887010ffe1f146e25263a4c64a6621e91c4a4c7498c947c43d250d498e9318d1b831e063468d5263a50a10f400380750d06498c6b4926b04f649fc6be5263a50a09f49318683250a10f430886170532477c2cd83c11b154a1600380750d0636540c7843d24d64a1c6bc8d611aae49fe0e59282a4c70c2489451df80ea1a0c6ae821b23be059a919cdc12463175c624512980aa323e342868716712646342868318a231242fd8c428d4f36549368daa86f748d494780a8800f015488986850d06001c687828f06f6107c64789912372445c35384c9085244a407480c711c617fc46b46a7a22e015488986850d0e1a9c1f951298d0a1a0c6f28dd9225214e2647c41f084a1084943911486f70dec647818f227e4a6489d4c8fa27e0dec003828f1a1e015403a9113009a48cc8dc926301621bfc40587132426323c9189266a427370c26480e90b1a484c06352318d0a1a1c184926d111a48c2933c6850d06) (q (ReplayFast.packedGroup 6 0x1a0c343829106ae0d848f582f4824f1a140939237000e049c8f68d350d0a1a1c03e911302ea03d467e813b01d60ac41f981e300f204a46b48d0f1afa0fac2eb84c90eb61a9c0ca8dc70da710fc94346a7809a1a9c058412980f2001c09391ed1a6a1a14343807d222605d407a8cfd02760ac41f991b31b2a460c372881d0de204a40ca8dc7253a05e467183f7010d04a615881271b2a001c8f68d350d0a1a1c03e911302ea03d467e813b07e6460c371881b0e2203ac0268128824f1a1485a812688db10e49434127800e078c3bd81271a1e210c10087050ef6049c68788430d0a1a1c03e911302ea03d407582b107e60804897804d0d0611b468e8cff1b0204ec03b86a70162107c6e691170da51a9e026913688db1dec0938d0f10861a14343807d222605d407a80eb05620fcc100912f009a1a0c03c846d0162109c21484211be641cc6f4446d800e078c68786a7009a1bfc405871308da175c49f446d8dfe202c389804d11c5049e3bd82b1000e444c34a86850d061a4c3439235133201f4100817501ea049c0c980551a3a10ec29c907302f206dc68f841919a634841fb87bb12b5049e158877b246a2664342868700fa444c0ba80f507e60804093846d1a35049e3bd9235056226640938715084e10a42108dbf1bd11c568ec824b00f21a14343807d222605d407a80eb07e6080402680b10df61bfc40d880b0dde1b8c38987150eb248446888cf7010a04ec66c805b04c2471a3acc079009a02c437d881b0eb2092c9254715809a34548e58cfa824f1a14343807d222605d407a80eb0402049c38a4999800e35044218d311a7234ac03c84291332064c02a84a91a19266610d80d100fe013490d493fa39633e2353c6a71a4d22766cd8d790bae36aa3bdc43d250e1dea3ccc99b13320c9c4d7477b887a0ac43cc8d57000e34c469c8d2b01a2086c3bd84a91a1a34f40c9813f1a311dee003926b1a5e072c03c8d3101a21a0c02a8d3f247a4a0a236cd6b1a3a33fc10d813b1a310fce0bc928086f71a14343807d222605d407a82011af233e4689837b1ab90fae90b923f1af10dee09d91828563001c0f186850cf20ac4264837b0bae48da1bdc2b106f60a346be42b18cf2444c34a86850d260ac444e8d0f051e11b41f98843088202041f5877b2521227634290b50cf248d4158800703c6444c02686850d0e227403e820102ea11b407580f5051a1c5449f85d71a3a33fc017813b1bb604ac388881b0e0e044c2458dce927f08046c08d130326049a38acd271a16064c017813b127e37bc388881b0e0e044c2458dd6824f1a14343807d222605d407a80eb0402001c0f1804d00f210a42eb8cf91a2604ec09387150ffe1c0405880cb128705e466d489d800e444c3418d411a56210c03f8cf5051a48ac6948d3f042e1aa450d4843800e495a158c89d0562031433c8d0f07e6080432282f3018a41fa1f9c00703c6444c69d8d410b1a210a158c007113a250c02a80c5017e19e488986850d0e48d44f9820102ea008c07580f5049242d4158842f07e527ce2178d3a9287031405f800703c6444c34286870862475421b8d3b1bb205d42eb80230492360a44ec0c5017e19e400391130d0a1a1c21d80551286343c897889d040205d401180f50426161c687912f000e0154069841f03c601342cf83a513e601dc05886fb0e06206c3e486e310022c642eb924d0d52182a58cc0d3009a349c6858df7005e04ec1e0805c93e71a0c6c68d871b161aa41e08bbc9287001c21d80550cf248d406980c5017e444c3428687113a08040ba802301d603d412490b50563107c00381e3009a0ac403b80b10dfe202c389893f0bae34748e58cfe927f013469388e3a396342a158c41f018a02fc0268053056201e4058915723992276069841f018a02fc00381e3009a1a143438d41216a210c69c8cf50e66091403c8d2919aa092c058803107ee463c04447998402478a382c1931a4e3474353c5d71a2519e6341829324e511b603e922087e7001c06580d319d205e469d437b800e444c34286871a6a35f402bc07d00ad0ac600391130d0a1a1c69c8d8100af46040ba40558326065c69182011a7d001e889868500aa001c06480d101a60ac41f992811b3e01ec3828c9108da02a40e08d61085e44a46bc85d713e6015c10f837b173511b614f91ce87e744fc158c00701a6034402a82b108da0fcc94686a71b490fce02a8007056219e4069911307e60a3c49f92128cf311b4184911300aa001c06880cb01a60ac433c80c907e61a1c342888d085e4a421f9c46d00aa001c06880cb01a60ac433c868507e6338c2648d690e0a37042eb89f308da0ac42648055000e034406580d30cf2338c3828dc10bae1a1402b821f17360f146e543f388da08ac02a800701a2032c06982b10cf21a14341879924da41cc1f947998d0a1a1c02a846d06120ac46bb89c300aa001c06880cb01a60ac433c86850d0e015c10f8b19078a37da236c055000e034406580d3056219e434286830f324a049468d951b5635e403d8da508da1aa46b089f7000e034402a86850d06015c10f837b17411e668898055000e034406580d3056219e494589430f32343c1478d87085e499a3ccc00701963614069928b056249d4889805501a219e406486850d061e6491386a911c6031c14689f7000e0154342868300ae) (ReplayFast.packedGroup 6 0x1c043ff87c50a350dee15783591aae063c03a8007199a37cc0ac8679222e0dec0558cee86f7356c066825306f50abe03f80070d0e32c406f81590cf20abc264c019007e438412342af800e019c65842a18d2205441b98165000e0fac26482a1024e32a46ae8d7308da1b4c157926c854319140f1c19b05f1049e0a8816507d6132432282f90852049c06c807b02ca054415086850d0e031c28881e30612175c2368639855e2cda288c007195a10bc236412780a205441f581651aae063c03a91e30da6336c06681270161132600386850d261a1c6668d8d23a637cc33c84cb04de356c1268a3287d7001c6588d790e0a11b21bdcd771ab6014410a911c866301fc3498687228609120b2c33102ca0a64341909c86631a4c0a8816500fe0a6434382450492073c13a80d9015d059634181650467030c912416582a2355c0c78075000e059465f8d6b1b0201440e58309046600fc8488db0846736046cd86950d0a1a0c349868704e2339c12780cd146608cc51c8747103a1bf405885111bba41cc6ec8419145e0ffc6e7416582a21a1434183eb20e61bfc38286d309920592157c70506121a1434190731aae063c03a84cb1ae601441bd881d0dfa1cd43bb863901620abc0c783308c731a1434190731bd61a5431c86870c860f4c1e390ad1ba6127c682848b165d0dee03a872506f5059618486850d0641cc0a88d57031e01d40038687195241d46648051084e059440e86fd0e6a1ddc058870d16260abe15786d48e1b063c1ac83308da70c240a88d57031e01d434286930d0e09c438686d3049e03345198859146a132c1e98d730162072c8fa470d800e1a14343907521623262382c30901ce1a143419073000e1a4c34386431962369426585fd111a19e41378d4b1466094466f803f0136060c87b8cfb1b32368c2458b288dff1bfc2fe4703807e424237fc007134e32b21f5c15107d61bfc6ae83090e0600fc8488d668e0735846ae8d6d0d2a1a4c3438271083233641fb824f145d1bfe0a883eb1aae063c03a805108da1c1401f86ff0612072c388824b0e1a08cc848874d0f921c0c6d98713884246ea388c03f00f6037c34a86930826026a386d0911b251bfe6ab8d791b06035437f4705887e1a1434185390a76142c6ab86950d261a1c13884190e0a0c243868d9f19d2093c51a8a3307a228ba386c4210e1a337c06a9279233a334a386c4210612037c028818f00ea1a1c06783f7016249e451786fb049e094440d8d151a961e840a68043088e0ebc03447059aae35e466d8d83019a1bfe2108a1688db1324236437b83060dec68244c9807e17f40ac91a488db1a5434286930d0e09c420c846d06121b4c2648d9f1bca093c2658a328da71a4c13886850d0e337c67584cb1466335c2fe8679808642422fec64505e11326342868707ee28bc58f824f09963692236c69304e21a143228d7919b6361c6c184cb07ee292c66b804321220bc21f5cd57031e01d40038ca9198632b4658805101aa108418481cb01621bf440e87250e8e08cc1278c990306326c1bdc0ef02c107060cd84aa82a3191417c81370c8a0be41bd800719421a1c0e0807f051a09240a88d3286f70fac34381c100fe0a341248019000e0dec65c84c901c2031c91585fd24be26421bdc07507d61a1c0e0807f051a0914125873319ea063c2c5846d06f517f607083a500d50dee003837b197d162e07486cc88db070403f8687051a092400c80e1018e0e8c035437b800e33342148ca900a20dea0a8c0e102a10fae0e0843d051a46e20a8c01902a10dee0038ca91986329464c8287006e0fdc0678d4f01110bbe8c680668383191417c81c10cf2052c0a481e2829749540a542b18bae2d220f1c0070d0a1a1c65c8cbf199a0c242eb8b37095241d20b2c7250996001c0b28cb88383001c6568149a31a45aa093c7010ffe1f1409384a91b0d049e6c08d8d0852049c69741298292019a093d22f1af902ae01f91a481530a4c1614007824e44fc054800706f6049a054c127000e343c05582b102f2451405482ab23f6335a054c007024e0ac40e09113015601f414d86870d060d5c0dc80c7087e0bbc0548d15032a3692055c127000e0bbc68780a922da1b4c42140078d0a42d409391130d0a1a1c055807d02ea008c8bf86850d0e02ac03e911302ea005c0118129024e001c0f183eb113a05e48a282ab03ee335a1f9c7ff0e190fae0938201053e468a055c1290152027c0558127000e444c02686830d0e34ac698821b07d601fc87e82970492092c1ab81c522a50fae093868310860a7c939437b88da0702054d1b1024e02a415881c12532049a158d13f024d02a6093864501520ac410083f310c60d8417a42b181a2049c00388388153049c0548277056208048d142b18d0e049c889868304ee0d5c0038d2b04f6478469840a9824e444c3428687056201f40ba802322fe0dec0948127000e078c02680530d061a1c1f580a9113a10a48df85fd0bfe45a410d89cb045a46421f5c37b083e4714093437b8562049c1f5829706f601dc03c8d8086f7001c0f18129024e0ac41f58297053e2274054804d01621bec40d86e306f6175c2c58d6a87d708048d18126856304a40938325000e34c469c8d2b0562107c21491188563086c0038d3900f2049c02680b1211e1bfc8a78d2e8253049c00391130c8a))) (q (ReplayFast.packedGroup 6 0x19fc266456f8ca215ba2b8c6510ae1058603a8160840b0144102408980e6022211ac0770469058e03a8162810b01cc04243d980f20f62105c0510415081e028820684130144104412f809e04ba095c04f025504b6027812c87af01e41eb43db80f20f6a043c073010d022e039808a85b7195416d42d98caa0b6216ec65505b9124e3298492892f194c24b44958ca61252248c65309210b5e32a82d6846f01dc11b46698c9e19a2355c67b0d550c36340830c89a719fc26944cf8cfe133a3f2c67f20a10c4e340831286231a04188430f8d020c3a336c64f0cd9123e329848e8d5b19ec35646b18cf61ac22b9c6510ae515ae328856a8adb19442b6471d90261c723eec8130fb91d6e411875a8ea3208c3a840139016004a385c80b0e151f5640d92408f2f206c3fc478d90361e5a3c5c78d0f151dd63c687748ed71e343b547578f1a1d5a390c78d0e411f4e3ea87d28f831f543e047b18faa1ec23cfc7d50f3d1f7e40287f28f9720143f4479d900a1e723e4c8050fbd18de41786368f8b20bc3f647bb905e1f923bfc77f10051ede3bf87ea8f6b1dfc3e547a78efe1eda3ccc77f0f4d1e563bf87948f1f1f24400477d8ffe1f123bdc7ff0f691de640e878e8e632074398468f90561a3a3bbc8290d1d1d6e410868e8eb3209c34746d1904a1a3a31bc8070c6d004e368801287ab01441ea475581e2013c8a4474d8caa47723a3c07f21891cee03f90c28e6f038c837473381ce421a1f3c08107cd026e03d809a8aff19642bf43e981020fa2124c07f0491090603f8240848701fc121424580fe0912396c07f20c1091e03f82468d7b1a0c35e46bb8d061aea18ec68706391ad634186b48d731a0c35c46718cae19c2270c68509c1138e34284e289cb1a1427244df8d0a137a2bec6590af9161632c85848b0319642c045838cb2160a250c65b0941127632d849c8933196c24c449f8cb6127a33ac6570ce90c8e3438322863f1a1c18f431b8d0e0c6a273c68509cd059603f81648e4b010c840472381c6219238ac00719991c4e0038cc88e23001c663470d800e330a382c00719791c0e0038cb08e03001c65646ff800e326237ec00719711bee36086a28de317c435146d5807e45aa369c7670c7320143aa45fd8822152a28bc03f01ae457a288c53908ee1392264c7c90ef90cd6143818f06121b5419a873710161de2236d13f00690fae02190b88253010409441758dde015640d8722806b015410080350c8a0bca058c073019a094c01b8084806b0fac02a807d000e1a14343819902ea005c8488cbf197201e40bb81790402001c3428683196232748e48c99193609f40278193006a11b404286f1103a1bf438980b11986109c8398cc888db001c125824f23b232b21f5c05504021914179836b10210df6139837b81b60b0a0b2c68720a9052e0038cb4829307ac82f405580aa343c0a4928f029505260a48dad0292001c4d38cb8829319140b289a702920bca0b2c0551a1e4a3c0038cbf02ca3332177c15905e50ac614782c083c7066c06341518262040a093c0b10e021ffc3e2851480ab05440938d3900aa078c0a58d33000e0fac65041e39a621a1434190731a76001c65080df1a56014403c8d351aae0ac40f18713032634340a682ee83c71a1434190731a760354210819f000e328437d881b0f4234cc0ac81e285631a14341819f087e45f202ac1271a7201e40a88d351a56355c02a8d331a62001c65086830d261a1c33c83eb1a5234bc1378215049a1e6202acd3500aa34c40288d3f247a001c650869106b20dcc33c8d29042a1bfc3818cd4855f01fc831412782a201d40938dc11ad2365415891db055e4a7406a837b1b5a001c65c86791aa2085413d8051223609341f58d7c856335a46ca800719720abc94e82b11aa219e46d642b1887e01d4158837b831a0df2158c215038e0354210827b00a249ea157cd691b8e132c6d68d95000e32e433c8d51042a0fac6ca8d510d0a1a4c6be826f049a2682150c04300d5078e06f81c3231a14ec0f14127a4e2049a0f1c069075e112a0b2c0070d0e32b418482b0824f05940a88007024e32fc6f18ddd0d52078c1f58db083c7001c65f837b0cf236c2093c2a102ca05440038511055e049c0f18cc91b6e0fae06f807f0d0e056433c84c900cd078e2148d57031e191426586a90bfa0be40cd814f029201d400381e301b2070c0c1853b1936145c07787cb02c61dfc39641e38d0a1a0c46f8331239202dc05881c30e0214ec3ff87c50a2d049e0a88165055e0a8428886850d0e0fac0938d8708da0c242eb86390da5049e0a881650542144432284cb24da17f46ae81e3024d0fae0038cad20ea49b466442af87d60abc2fe45119aae063c0038645199a36ac6bb8df301be014488b84cb0bfa056433c82f91ab6066c0e382150386081429d873b0f921f1c28a42a182ca05446ab818f00ea001c348835906e60a8465f8d6b1b36377433c8051222e355410a86ff0e06339a1bdcd551b361a0c34986871b0209bc184924685431a440a8837302ca001c342868305420dec3828ca91ae6132c35488df0e061442382c37b055e01442888703000e41d466486a90d0a1a0c4fb8d452385144621482af00fe355c0c780750d261a1c19880b70a22056433c8275048e006403346ff84a6033488e4511800e41d466491c90162) (q (ReplayFast.packedGroup 6 0x137a8e2c6290cd1470e0ce8de4a37f197433350f58ab243d28dec4eb0a1a13328ddc5f5013209c28cac655232946e63638670a3671b4486482d69987330c02f51b19fa63b641278fe6a1eb170c2be50658d8e43d279bc5530ca24192753c08100fa13f42714ea39e6e3a9c1f88ea29e6f0fdc1fd8f36a35b37bc2a051a98f62123a8d3c07b003a005403e8123031110662848418a34b203c3b191e8a3471dac40c90d0a33f01ec03f827104da17cc8a9519d8f921d9a8cdc1050311465684f874ca323203c8c7c7630e9946362aa856c8a43020403e852109c546261e884cca30712c48c0c469092145ce040807d09f245ca8bfc4f30da145f61e885dea2f712448bcc2d922ef1dac3d9517388e213928b6c01522d7007c0fb51698d861ae28b3c2c304d916562ca864ca2cb1d643e4856aa2bf09c48acc0bd01660b0a8abc5590c99454e00a801f03f9453e69385da89cf020403e84770a5a139a8a4c6810eb5450e340911e91e723cc2f288fca27f118c20c513b8592434a89cc50d099d44de040807d226b11dc272512f817a02cc1604d4f9a9e1b42895cd87091d44a614a81d50425449e147910ca21319ec2f485fb2211447e2f4822d103e0c368db830ca23b076c0ee864ca23319340ee8320a22f47e43e78540a2270a1c0cb918aa20f04fc09651018a7a1462870c6610d59431607290c3833a031a85ec36b057d42e607290b1833e031a856c28d05814276217845ea1330a3484c4fd99fb20a347f8509984b609060e78240a11f037c4314dbb9b762032845d05d0cd1421e1d08028a10315542b850759bca031c03e8320a0df0fdc1f88e94a0c73a6c09f8e848f4f1e9c3765061887a1ad282ac0e701b23a62413c5d7104d414626583d69bef093c6fb504f8092048a6fbc0851a6e1aba6f9c46920d537be3e98776933300ec4cc4deb8bae18226f2c07f052e031a089c3b90916044c02e470981da03c474341138e12044a208c41108c1378e07f8c949bbb013c89c4ddb8abe19326ecc2790392093411a4dd7818a02e4109801900d5364e21a8d929ba7176c6e7c32504560c6a6e6c6250d55372e1ab831719210b1606d809a857f0b1405b82be9b8f43243c24dc5830a1a8a6e1c3371b830b3418d4dbf961a36de4dc85b715f536c682586aa9b5b154c2b64dab8a821f4c41a4da98d8e1a8a6d2c4ff0931368e32e866a9b3f171c3384d9b9ad612626ccc4710931365606e846086031b1c18090889b270dfc1d64d8d8fba1fc26c5c2db0c6615c26c3c7b10eed361628684eb0a81360e27c8d7a9b0317946894d7d8f561f6c2b58631091d35ee238849e9af30c9c1884d7789f602646b9c173031135c6237849c9adb1d643ef85de9ad7191c2be4d6989fe12823a7c7c50e9d1dc63b890c923d1358609982f29abb0c9418e4d5589fa35526adc7cf0a7d355e09984aa9aab05cc2704d518a1a13426a7c7ad0921352e32e90d09a830a5c1ab4d3f89f619643784d399a720b6269ec121093d34ee2ae855b005134e631490d09a6b110429f4d33895e107422085449a6305cc697c47709c1342e2768d0a9a5720ec1ae4d29837606bc0634d278fbe1d62691c32506b93486347862321a1347e40f82c9236e0c4a68ed2010ccd346e16483129a2b073c1214d1380f201dc6864d11a4024342687c7bd23e24342686c5550bbd342e23484d29a0b01ec06c80c699ff005c0fb4cfd89f6139267dd08d229933e602481fc99ef067c073908a99eb00cc06882270776017a678c52b19df11dc26f4ceb8bea106a674c1932381338e23b84f70a3a137a66fc0cf00720ffc0444827849a209a66cc19b06ca070a66bc19d0385335607482c099a7141c3514ccd8a4a153a664c2e3198f0e0c1c0c3810c99330e8958206997b061c65e8cbf86e21a8a65ec54b05860b14062809908c132e621783ac996b11bc24c42bd852203941b282bc996303a4161437b85220dea656c547038532a636085250d71329601683b507fe328602e8c9d947a021a64dc0e11933010489a4c91963e0d5a647c4eb0da132361b2829123fd2e8636186b6967714143514b2986120a0c02a87451652003411b4b298612063c0b04b1f859a0c8258cc36105220b0a525c1a914952c4e23790f6951f0bac326460784f616243034a4b853e4262519c2c9061928be3a690d50619285e1ff808693ef452c1ea445d885e1172135c26b0d4527ce1df8062934f09ec2c490b3040d26863ea927c9333122c089493fa17e07da498d1c123fa058a471c78f0c110c2e185906491bf44ac1ea489d8dce017a432d14b0409218e021806690b30a7c0574843878e0a8241cd0a10ae107fe01181fe905f1ee4266482b81f21932414d18900bd209e13c81c9234e08d2412c68f0f160d72411c1910fa920868968754903b1afc844481b8d82149435a415381be054c8b94805819a00dc129880490271ce4855812e90231b3c1ea480ba2b604ba403c0f1025d201603991769007014488f46e18cf61b8219ac0510669200603b89308fff034c92143dd80f20f7228dc42b0a351fe60398cf08fe719ec82747ed8d0e42f2117c073045d1fae00390748fd319ec547405f809a017a02dc04d00b50186026806080bb013402e4063809a018a2f0c67d0bc1177e33e85de8bb719f42ed45d98cfa176226ac67f09a9134633f84d0899b) (ReplayFast.packedGroup 6 0x9c1f65355895e12cc5d35353895e12cc5d450d7a1ae1ab29a8c4af1a214d3e86892fd901e1d8c3d592fca69b18d4248534b81ce118a92dd25b0cd945a619e9168a62719ec9895349901e19a29a3c80f0cd949ae3ad86d1101e43249358668a68b10e49a1d21107d94d062e092809b0f361c24a533fa1920b7299ec5fb17654cee2fd8c5ca67317ec60f53378bf62c0299ac5571ad94cce930880ea66311a48de532f88f619323d4c4691a161ea4247532d826a11ec081532b8a1a36ea994cdc706bd4c9e06a89a0829316dc0a447cd8f721f32992c01b03f936a632b8da8a64703040e150d59a3643543a645e18aae17ec2f05321839e160a98fc4530a9d4c7622a841ca6371dac16c531983ea160a98bc64f0ca62b6a98ac199018d4c4e3ad880f0e8135b633e8d6ca37f19ec3ad880f237d4c4625684af17614c3e14682c2a61b203c333530b892e45dc16e53098ca24be2983c65525f14c160ea829504914c0e2f28c56a603179460b52f98cfa179497c52ff960217ec58752fd89224bee31a82d89a3f1a0468f52f98aaa35b297bc67b25eb197468852f3a40219b2551c6810cfa2a8a978c4ad095e2af2977c67b0cfa2c2a976cafb0bca2c1a914c0d324511ca613e8728912f12f444b51df8b56477a6fbc0cd1bed4bae23b8d56a22701448895101884644024d3c21d134d4af62f292bc99b3039466c5283806e4a0a8c1c4ed230547462f291d0a3af196c8eb441181ba104250bc0cf142d4276074909ca18b0a448624d5189d63542652c0cf19492006141880087bb10a41ee451b832e146a3fcc02d0ff11fce32787f2a12713ac84952df89fa4b7a951c1a525454976284925ca5a30a4c83f50818bca4202158c0e1056134c627e8d30845f032c1174ce180ea1a1403c8ce0a5431b0c968472b834a1caa2ccc59925414ba635f8670a5cf1b1484452e58d7e1ada396c2950e594b8e27584f3115935ee6bd914ca5c318c426952df82e6138a96ec17309c2192c19052db80ea01dc68d52d9816e02e4121802707d1214647d885110f5344e21f8299018d214632a8d130cfa178c433875900e601dc31c825703ce2142689c67d0bc617cc4788d271a254b5e0f68256a5ab170433852d3859a0bc2968c3430d6d4b3e2d681e90bda36b2966c023002e07f2965ccc719714b2632582f4a58f10e4962c2990c2947b60e591eca58714b469752c18d821ae295fd00f203e175c7e952bd872a420295dd2bb18e217ac5f852bb8bce17945f452b9978217bc52c52b7930a256c1ca8968a56b038416152b38642096c3f652b189520bd2395c1010e554abe899812ca55b071c1438204a557158401452a98b36488a39dc1d50e75137608084dd19294a9e15f828d04e54a9635a8356a54710dc26d85388c27006c91646118c22031430952a18c761904323929fa1e64a761478212a53317ac2b551df8cbe154c8ef8668a52b13b4234848ea51b11a49464def9bde1512947c1f70b054a363d5848ea01b192c17c4fd1a03a40342eb8fd0a51703b48e0528981da33a20bac03b02e94a1e323849ea50b1414250528384a60222940c5590af949fe40a866ca4fb0db4351527b838e081293cc76b05b943a633490e905b1000e068821b04f61f546ee86e30006016a8c9c281232536ee6dd8740a4eb11bc6d252739cde0fec700527182e6486a8c0c4ed2301468e8d191e8a4db0ebc2e7526b8c520b62728c5550bca15b271ece511c79499e2e785cd0ab2160a931c2871a3149863b182dca4bf1974355525d8bea026420e525b901e495e3b182d6a4ab07ac3a651a5a34a19b22b9c1ed0bda15ca929c4f10a81493e1cd924d8ef21b92925c5f30d45491e10a82171c9d49168ce82d6a43f487c1595243843605047764e159c2a04f470352418ef20e62409c813041536c66d887cca47f0d6c91ec78b106d394610a8e50a47703b46ee523989fa1a8a91bd17723d148d610d82171ef148ce2f98584a25b44b4096523184f6200a90dc2cd063905d606781910996285c0ba921aa45f071c1448206a45b048c915c507093148a6223889d913a1e92913c7910f35489685283aca44710f41d6521d8b3e443290dc0ef02c51cae26c8c948e530c24127872902c2000c0068df68e531cac39491f30dea20040028084a42f065c145924e9bef09e46fb4807831a201a909c04f032a47ba908c479070e19328fac4db216d47b6140820aa3d7064c0974d2b89f60f8467848979a5619b2434c65f1952206c14f8869223e2d1c44b91eca23f0d3465448cd88b2153a434c65f10d231f44348ca910360a7c30688fd1a5121a6281881b0a4a1b0443484330a9d21a665486290c9e188c19288cd223e47f440d85f9216a47d403d886911ba47ac67588b8a3fb206c27b913723f9233640d8ca90cbe13a465a88cd0a43148440d91fd99c610e48fa51fb88720e1c1f451f59952206c14f8d28919b0a7c8fa84ed119a47b460f51f5853e310c46e91ed8c1a34a28f5c6230c4a0f442f391e58eb21f7c2ec51e38fbe1efa8f0c213003e031a8efc80f0fb615aa8eec6870d45476e2f78400a3af11bc32651d58d921a8a6c5c04100d91ece2e5867089270e4c3d984930c6218d42b8919d05b11ece3d787b30f921dac6c551d38c660b6a8e8c393239b15542b551cb8c4e18a48bd51c9868645a28e3c4771b26))))) (q (q (q (ReplayFast.packedGroup 6 0x51545648ae7160e522c58754b5a93a067418e54b3937216ec55d54b18b622c02979c64f25e552be2f78ac6a95b0c7418f807f294552ae03e807f063d476e3cf91daa95302cc05d81c2a94f528c01494a582de50aaa51c2d305aa00a2a50c07d00f60622a4fc55d03bd432e18f807f21952dae5bd8b6b20d62d72869c65521a552760c480d90385526e33f867d1895348640c8d20a93319b48f8925b0c5e1b429c6d38d0835525e20d80dd08c5090e1468242a1971b0c19e90cb063e525614c86b6a9270b341a6942f05f1524634382cd26c20d3418d87470c9952363259361069a0c6c14c948ca91f207c3dc9052a91b192c35c831b0d324c82a45c3d126e1522632c868705a615743264a57a912179c2f48a56a9132a542f78bf4a90f321c2f48a98a90b2fbc9d45455a8aa179c2f48a52a90712ec6f752fba5f6133aa40c49b12e951fe2ab85fb1ba64382a3ecc490bd229baa3dcc850bd22a5aa3cd4790bce17a452a5479952617bc5f953e784564f9aa3bc5c10ce951d6a2a85e717a94cfe2338635267d51ce192923fa47e1ab2a38c1e705ad4f562be93d50b0951be0ae822b0c3d51b62f48a7aa8d7141c65a54698be243d2a13c6590be250029b8c4eb0cfa207c3dc87590fbe14346a891bd02ba18c431385df0dc208aca13533fa6e2127a269c15d09a51d4e99f8752a8cf1954a2f4c4d8cf619fc626519b8caa1b443ac90c90c720b6c12b8083233551960ae9463859a0d3418e5461859a0d3418d53f58cfe4fd2a2fc75b28bb1e0c1af545b8b521602a2cc4f109d63002a2bc1ed2145366627c8d98a8ab2fc42f78a90a8a71afc35a545182ba4efaa27cc710bda2a42a26c6a10931512e3a09449a0be203c3199256a88f18a492254458f82510e2f58776a8830414250543f952a17b463a543da33a36b2a11c687284550960f3942497a313cc2758bd0934707b40f589a2a87707b4a0e5439a87213bc2758be2a87330dc2798bd6a86f43248e954358a1a4fdaa19c5610c9950c60f681eb135950be39d831aa8570c8418e829704852f66a1584eb09e62f62a16c64f1a2150ae5f284ef187150a61158d6c9a3b193c68e5427864a0c7aa12c65d2725119623290d0a8470b348eb542183d24e6a999d0d103c24cca5f7c65d0cbe2fbaa0fc1e713f150769ee908098bf0b341a4831a906731b49e08c5e8f7b14343de88331aa23576875815d1ab9506e1549044a833301c2778bcca82f195c34382cd0c994c869908242a82b19543ad54138cfa301c6098bcd18422e5c27585e70cbe12e49d44d4d83d63532845c5e521164732a08c2a306bd503e3e492cea35346a43f0499b83da07ac4cd50ef8a1243baa06d0a12399502e27693daa81313b427a8ac2a80f043424853218aba4c8236dd4050ca631345858a951912319c33f85ed03da12bc36d53f18ed64fc2a02c4ed09e230caa01c4ad0726123aa00c68720d94ffe27684f517b14ff63ee8784a7f717a43bb53f9906a4fde2fd86610d554fd6234912aa7e712bc9ed53f18c520b5a9f7c4ed09e22b7a9f6c4ed09ea13c45e753eb89da13c461c53e9821a4d3a9f3c15d063d4f960f6939aa36719548d949e783ce279a9f1c22b1a194f868bc8496a7674ecc3f053df859a370c19b82fd0e760bc24d7c1eb135d2bbe2578aeea7bb467416e53db8cf619749d453d98b6e27ba9ebc4fb02e61384323864b0fda160a9eac6490fd94f4e3c5876ea7a31e1438e8146a257194c89553cfa1a2203c3ed87632102123416e536781224d9c0c453cd9b8e0b729e5c2dd05b218d431484950ace19a2581cb110bf62c0a8e8c5b523a14ebe32f93aea79319f45248a5f0bce4f129e3c48b210110161ca85e70ca61ddc36892f90f3e1f74202825125794b7627e92dca4f349e434753c58eb21f7c9e053c383da0b729ddc5e527754f062ab85fb0bb1287e2f485e7143d4efe166833706392f9e5f385ed0bd629425f3ca830bde2f9a9dec1ed25794eee2f485e7149d4ed63f087e30ed61ec49da82daa77312bc9a753b7885a153a9a7d1cb269d4ed631a8494a7671ec424b53b183d636b29d7c5ab0cd14eb63b4876b0f621a3c3168494a7570d3435c53a98caa344299ac5e726694e9e1bf843507d14e962f2875aa747057426853a1859a4e7e1a5831aa73b07ac9cdc67d0aaa17949ccd0a10ad9479633e85550bca4792983c87b260e23c2239c505085a1264239847107d94e5e341864ca72b10b42315393a66643423f4d3370fd14e462da8abaa71f19ec6f7538d87da10b420e538b804a0fb269ec5051a794e263f887dd23994e1e327865115f94e1635f86b8a707499c2c25381851a09229bfc023004a092406283eca6af03040619356a6fb0a5c9bdc1a306ad4de6071806aa6ef1d2c68dc15d1a354dd6012801b024534ce2578d330cd94dce257866ca6e3041416c445588aa031a9b7c65d0cd54db632b86c50d454dae23c80288cd704343354d0d8bca343263dc65525f231ea9b4c63505ad06ae0d580c6a6cf06cc0915365820a05740c45363870e0fb29b0c34d0d7934ce28488170fa634ca9afc6c30d694d2633e85570cbe20249a4535d8d0244ee32a913aa19b0c9c3a090cd14654b863d887e08c4310e414c93568c3f4b8430f86210bbe478c26952e1903e35b43dc92e0a6b7419c685535983ba073c2bf53578492) (q (ReplayFast.packedGroup 6 0x52e498b82cd0d0e455ca31946102ba2f3428587cd281225dc8338ae924022ad2833d409143e52e48338c0c8f9b2b045598acf15ae1f345685157a8d60ef44c08d4307ea25dc98b9409143e52e416686870eee1d6c3d887c1101e43b455a8ae8a1db11a48ab849102ba04145cbd4d30fda50ac2c1801915c71a8452d4ab5a8122b0c55a838f21da44ac5cb8ae2943f287ca578a26a2af44e46858acd07a22c2a4bbd409158a2adc56f9499071e4fd21fad46b15b10ef66a183bd28d60fd4a4d943928f219544bb946328c205743bb87c10fa6290c5e6850b181a2f5c5cf8443095a14fa606c4690fc92f369d593610d320a649904a4397c62af461b905318c925dea3583f5293650e4a3c8655059a1ddc3d88c6914861cec4bb942b003208fc99086a1189e11a452d810529c6124252dc18901b2026a4bbd49b0eee1f04166815d063227a45eb8b9f0886520c4bb8a5782660be2521d4790caa526c3bb87c1059a1a1c190831b02ba0c944f48bd7173e537c1c784ad0ba2119c89549e9a272342c5fd83d119110fd6a4d943928f219546028c11184a2f2c1e89371185a518ca379460877b350c1de89e927da4efc52d8a4314ae0fd25dac33725a52e96234905294af12bc0ae8a5728ea19745d243f594b60fd2521cdc30e760cdc32a82cd148652649f68a5b25ee53ea521ca4305f127a61de89e914b7370c1668687292647249508535094a0a642e8861493d30ef49df946b1a8605746e1822b176a2e3c5c8865514b653bc5e68c071732309a1decd43077a0d34a49946128aa27a49f6865522ae12bc690876b238a203c33690d10b5218a460682d6a38b1eac3ad867f0c5a19f4a6c848ea2af19545218d210ed62fbc3ad8d11101e18a433682d70b5230360f085850b021a643a386b697df19fc33e8c32948712cc25b8133129527a6a49945528d653bc5c88a4313d21a6425493aa978312943264a438caa1a3c3ad876b101e290a4f4c2cd0d0e16a46b585d113d1290e8e28a430cd92ed65c894ef17862ff460694dd17330f4430f43bd859a350ca358b990bc60fd41de4b9788ce17421facc4d0caa4fb4347876b07ea16a45cb94fb095e344431386290cbe44ac16b81e10b0215645f7838f17692e5e9f6935325ed0fd662693ed0eb6203c1fa93130cda12bca7c43bd989a19545c88b9718562e4432a83bd14b64f6c1db8b8a97232e4427984eb17812e465e184ef17f92e26313912a8f7b534c3f6857e8ba319648ab43f5a7da31341fa8a5726e50fd69f693130e825264a3a880f095e4a321dec655077a296c95c83f509722e042f38b9087eb143432e90d1101a205c8f8904b0fa61ef4355853f0ba20fd45e34a5ba5ee12e45c08b8929162e421dec6551786296c5c58bfd181a53749ed83d10eee0ef48ed4b97989a4a3c52b8b9718261d6c25c9346a51f197498987412572537440691f10a1a1ef482586ab0ba229842f78bc69a1f2e042798b8a9733350c166928f28264fb400c942b02ba313432a946b28aa1a3c3ad94f70ed6203c2d494f50b0a35ac2ac81e117320b5c687862926a153de9f68c4d29ee4dce3ad94fb101e4dca626c67d189953ee9f68bad187253e425993f4a6ab34843b582d70c5e18a46884d0f940616ec5d64b99a7da19745cc949928ea12bc5d2cd0f22712e6633d865525ee207c25784b3096e4d545cc904b1aae2e9428593f6a9ef4fb49898741101e47e4a4c9475227311a489c5499a932179c2f48a4ca9332f7c2f78a78a8271954a3586590d0e53bca2a86cb0d4613a4347875b0ed6203ca7a855928264c4c4f4d49913d153765e185e7181952662d785b113a5504ea098c26a51f0b346a1946b0cb21a1c36586a309d253dc947857d0b52160c0f086590d0e1b2c35184e928aa0b34326846729ba195498994f9095e5262a7ccbe5071e2eb2a7bd4550caa5314a77868f0eb61dac40794d729eb160c2be81e10b5247168e282d6a9b32f4c1c78b9aa51f5364a694d439a864a3ca60c52d1a614a3e2f8928f1a861424a6a938d00f65304a3054f3a8fa1d6a5d5cbab12a153c625784b3096e252a5c7cc230bd2298a4f4cb8f0b7627a2a77c67f0cfa30026a1cd4329a614242f88583127e025c0248188a9db14242f894eb812e1072a74c93f0b05350e0b994d51a85539ea6c857ca9cb169c1d58616a9ab14242f8801b012e4e326a1d4d529b2350aa71c4ad17752eae25884b51755533e60984b9172d290ea6784b91485538625382f89a8717c42c18d4303ee0b4e169831aa9bf19546298c4b14e2442462254dda6a619b440787ab091e13c4a6dc4ed1869290e4e981e71485536603e94d78aba156ca5354d5866e1b2ca1354d38c921574a1554d189e213b461b54cf93ca079c52d54cd824652d2978c2a906b52af661b8469182126064c08abd15ea12b456d498193024bc425c8ab293032adc2598ad092a326044a884ad12d52e665cc84af097225225cccb99096625829ebc5f127ad44fe03d8081016602fc89f54cb80fa52b23d4c4ed0f515326a51831aa98f077c11f80c6a6df13ac6024b9992962eb45c58bab26de2e62a62c07d003e50aaa61c0e721dd5306990823f294d4a3e013801b0ab64a3a572cb0b0a1a2b92a5fc64f0eb51f361e884430f9952f68a694bb886e10e4a2954b98cfe19f457247cd89d614fc3e684d0a96f) (ReplayFast.packedGroup 6 0x53542f88d20a3b70bfc33a4c47981a2934623895c97cb25742ac8be5282d4426172831aa0cf17c42be4c47a8d619546a1945517fa05746234d43859a17c4a6a94c51a43535c2be4c47a8b231343bb87c11846312489c8c86981b20cca358c4715ca30344ae85c1149a19541668d2102ba419a690c67d28aa29263bb87c1149234845fc8ba518a134866908a66949319f43bb87c11492476c9464a499a424f2452483d114b1311e4ae85c70be2311c0b993d729a653a439994ec988f53544ae94270cde142460685c10b8e2934a3582cd188e05746a14c47988e1a345c7948728fa17a489c850d15161f049fc4c478cfa195488484f10eee1f046238a99251b13c489c8a6e988f195415f91db16fe286c6238bbca3b719f4278881f0f8a1ddc3e08bcd2272310a884c6551872298c690cc2b0cfa207c3e28bcd183d30e62758c02981b30e4419c17329a613f44ae946b059a505c419942b08fe0bfc606483382e6257416688330d32422261cc95d1a425154526865528d6308c61c815d059a419e833883328560bfc35090cb8032008ca665067a8d60b34419942b0d4200646a14d21949a51ac4ae94270cde308c2e38d209a870b34190942b0e76008c17a81332999348615f8a9116f2284c5db8c47855212b47f14c39989a13c43bb87c1190e13c489c8c48949b257432c8ae31499303600c94cc95c71afc166834d292651849d592e50e8e12949cb4a4d98d62b8c526865512ba318c6068bfd97fa4f52606c67b293225742e08c0d0eb6207c41887c5187234c428593f718b930e661a8be118ba0f449e04c0da8d6263e4c78c0e95c725745268ae329aa29342f894d329d12f762f893d4972f18447c14ae3a9a611dca0b4a4d82e62fbc0ae865512ba51ac571949915ca1ddc40f87c10f8a318c6078b97186a0b3432a868708d2414c5268bcd17ba17042e88be597ca2ff634c867097cb17046b54b9797ca2e9461c4ae382e625742f894d515c6318c32a807d29ae29ec635817317de51b440f87c5059a505c5e6847918ba529c2e0820f26b2169c18d829f29c92b8e0b994db1721290e27984f1158127a619e90ca931f13d45f0495d92ba04224b7c67b0cfa32224aec173059a50ac23b948891d711dc32648e9886e0fa2419c321063a0a5c99043bd89e62f22084c109077a2b9a248d2f715d50ef66a1810928d64c5c1de8af328d6303456c43bd9a860424a359317296e2bca1c4cad7161612bc97b4161821a460a084cd43077a25bc627949b28f21954a358ae50eee1f045718469021205841c484910962518c0ae905303ca2572248c38928d62b94a4d865528f21ddc3e0946514850e26a358ae529362b8c08481610caa0e24a4d94790eee1f044f4815d059a0c84115883309222952419c3d126624cd45fe4491859a526ca3c881f0f8a2fec5e683a717d90e26a358ae5293651e440f87c517c60f441d3883282c351e432a86d12192207c82587770f823194258898f02c20796099949282c332244f4850d021f057454982cd063a0c9486c86291a420b5a084cae308d251ac5728655293651e43bb87b127ea12440828109021e311c8338c0d08d21954a3c946b15ca526c36890c90eee1f041828be311d623a453e8a43071241ac0ae8191172e058416382d703ca1c9a833cc4715c619546068c649a43079c50a4c4795c651ac5728655293651e43bb87b108d2124408287c118d227a40ae82cd172d2ff61d38c8295c751ac614496f9a860ef4571896e8027072400987490d5d25bea358ae528ea25bc5cc84af28ea1954a358ae517fa0d34a30822b1a421dac624867d103e1b4468887c523e21894314866d0bb60b5c2d485f903c21adc619c6990b092ff6a3a84af0caa313436891f121922ff461986290cbe311c2ac9066986731349d44bfd8caa51d497b4243839e090a5ccd46b180525be5cc8c3928d62ff4a49813312de30c625b93e8973319545f78a69103e1f146198655059a2f341d38c3095c7350c1de8b9915c61954a358ae5181a4422833c66d20ce0b5a8e2c5590b01303633f946b15ca1964a31815d28aa1ddc3e08c0d0a165234a485109895e4424a2a82cd08d219fc32a877727ea1ec43e08491020a2e5c0ae8d0b07e237ba884d455095e19fc1d3948495c72b8c631949908d219fc32a946b15ca1ddc3e08be128ca414a6e9c50b0d712b8e166946b15ca19fc32a9499103e1f143bb87c118c611a46e983d120a60574190822b1ada1894319942b0032195436891f10cd2434c2d4810515c61ef26e9c2cd0caa29345f28bcd074e2f725e6d1090bf6155c6e94b999ab62f34a3587cd0cfe2b94a31946102ba08ac5cc8c22979b356c5c8946b0f9a19fc32a8ae5059a47141e891db0eee1f045e684bd12da4a3423394891aae50ac28593a2a51b414c0ae8321063a0e8c0d991c2979b195433f87770f820f44946815d179a414a946c2cd0caa0c8411593a90c4a35b28edc65526e147161668655184e197428686e1064a0c6c39d82f902664bdc25e89669ab751ac5e44b91a8d6303a572d3ed17211006234838f0886100494a83d10f562b946ad515788d20f44860c4ad08030e3c221848f08021e743d7506783c2516a5e6c627275107960f28012956b12e45c94977a18243423e6c7cd0bde179c53047cd978e17a452443bd9a860ef450f946b1302))) (q (ReplayFast.packedGroup 6 0x1f963f286271a22448e25e896896eb2dd4336511b8a1617e435e50ed81aa09fc88d505d865230a24fdc5ab0b6e27ea82dd3cf090e1224a0e4daba102301e24582dc94c317b42f28a60979f199c5bad05d23192b8e0dc80c695bf0e541c98b84905f08ac2ef4405905e1f62194c3290212315c1948c6315c64fb4194946b14f6194433e85e515ca1d643e48c0f15be10145f04adf95be4ef45e744058cfa1012571c32914f62b8c194850927da31ac5798b75196a303a5bac1ed186a179433e865109da207c3ac904b0f8a1f2484082cd072651fc5d48b71874e31725b2c2cd285e4b4a5abd3eb18252b1e01194a4956302040634a83a67631aa194d3df065122d60f688b494a316a43384a0589e22b624eec4f109d6301a4d7c50b119336ac86c41ff809207fa45ac9af14591ac69fc91230d610ca6571810927da31344648be706522f4445a8c3f18f22fa44ee8af91506195440f87b9059a23bc1158a0503ce0aa482d49dda916195457d48b596e22dd45ab8b65291619545544329821223245f38ae327da31343288ab1257a43b4194948b09d61944626881f0f721a3c3ab8a91296e0b34477822b1572284a194c4eb0ca2207c3dc868f0eae0ca45638a51059a23bc4ee822b15710ca6529865126e20f4c28684eb0ca2207c3e28d81159222d49f283290b52476c4ad50ed95c623240848be727da43b295ec10915c62324558865117ce2dfc5ad948b16f12ae60f682a904a92ac69f68a6f27da31249f68ae3119204245f38bd509e6194462687590f922b9ca0681ed0a0e4af455c440587a21012477c50d09d60c6c190832502ba1b8431387e491932b8c9f68c4d02120fbc9fd88c918f22dcc61f8a8511e223bc638850d09d62bec32a8d9f26e21f041e98329130a126ca108ab1182d0ca632a875b0f060d748d690db06be0ca419584bb264d432ea338ad29b9b1434329875b27ce20c46e648c9821214249fd8ae327da313432890ed281a13ac464849b219650e461150cb893613ac32890cb2873207c3dc913902ba5082865c65115b250e453148c995c64fb4284810927f643b4626940d0a1a13ac32888c9131a46b42588b131845232657193ed189a142408493fb21da5034a27850d09d6194446490cb124612c48d650cb890213ac3288d9f0f8244e40ae82cd219523264648b1314c5232628684eb0ca214241f7937100f20f4c65a875b0f0625a4464835d06520cac8d690db06be12ec15689a0a89f13ac3288945155a1b443d68cb502c22d82a06c65114de312457381ed281a25d4a4093d528734f942d491daa81b194465a93d5281a300a876c651189a314427590eca8430b3417f90f10e760c829a6c4b1021a1b4486987ad26994f9e28684eb0eb6207c41887b90f8a1ac489c85db064a4f9aa09c4f1281b043493c540982763cba9fdd44f0bd217945424db19b6215028cdc1ed23354fe62aa85daa66b2dd45448c41266a282a3a9c1ed0ea6095a9f6c1730cae11dc16691198d0e4464a1553e385fe42229f0c67d281915ce0f6857304ae1d5c3f153d78236025c0c44ae38cae2b8a9eac4f118714f2627884eb17fd4f0627884eb159d24260f48908933f126c4cf53bb895a0e4c94a53a38cfe19f45365373a48a4632390c7210fad4d4633f867d18794cd627590c0a6630a6497253218cfe19f462452b986ba4a3e6e382d8a51b1afc9729205887e1ae2865d0cb2855115600c8023024511362268454a307342c8f185d8a2f3126c5304d438b524ba2570c17329691ebe06f806e8f530f441ca92950f521ebc0ae87df27c60c824dacae1144250844da4be7a7762f9a5eec6512735257633e865321424af2419d20509551ef6022812287eb04349f0410982121ef41fa41098f7a2bcc3de8b07021205cc3de895d1066509c35f8bdd0cde17042e38611157612b45879337203120ce084883328d634c44ae817329a613f432c8687060211dc295864d09ca0b546a1504d8b8e4ba26cfc67d27f51006868904d0d5904262008d9f284e1afc0844b9589762e526cfd46b08021ef44ae8d9f15e52ade25a8ab69b3f2c1c5728ad915ce1afc6cf51578bf2142ca294d9fa8aa2b248ab8d9f157544fe14c8ba097fb193c97b4ab997fa2f22200c4010f7a2bca200c401157253542f881090b8e539c9ea50ed96fe286c54c90c1a7a61a3a55cc7bd28d62ae456c4d21886e4532200c40102112ac60ae913888031ef4a359179080217043de946b15e62b645878b07057e184499b8abb095a3fe45148aad055226e2200c4010be2142489f8d20880310043de8ab115892b0e3dc84ce956351ac20087bd158210043de8ac30ca651ac5728401189a1ef455884ad143e207c3bb87b90f620b348764ab18f7a2ac2200c7bd28d62bcc1f78401159e2ae632994b688030fbc5728ad907de287c20090c1157145e6363942715e62b2450f8ae515ce2aec56c8401895a1002860c3d10ca611a49b890c1157d350e1f4801b0246296a623c38f088612b4606d0df25291ef64ae93df0f792ff6615948b18052f962218b92949b04348bc91829493110ca4147bd8f7a257432c8ae28f7b3034524817312ba13f4a358bdd29a60b34a0b942b0f7a11fc00c8699299a296c0aa8676949330345f28c47181a293432a895d1a8651ac1668bfd02ba3134a2a8ae51491350e6068d429a43) (q (ReplayFast.packedGroup 6 0x5142f287ed118217942aa865d0292268c4f2905b27b523063288a7f16ae4af2248c65b08e205cc88c438995e60cee358849109d60e2446084bd095e246419d850d12f245e449049798cba19fc32885ed12f1246635888c1095e12f41c4849109d617942aa833b0cba14340a489a1133e51ac48c49a18cba179433f865112f307b437086d10eee0c9486487c1063a0b5c0ae8635099d2476864944105b923061c484910d62042448e833b27f62304286865d09d643444bc8631029226a2460c4eb0ca2230219dd46b0675265e4bc90d092fb11a44bcc80f101a47e48258d5d099d0e26a3586b10712259e2578ad88713124427586b10ca2247451385ed28d605141c4491da8d6179424886b10ca20cec27592f6923727a42b648c18bda4bda36dc4f113c51246a3586b1028a0cec3f684910db619742f6891b095e2304600491b8bda197432892f728b213c4460c5550292278a248c65114422b3c9e085ed095e12423f6cac702e611dc69884fd063a50ac272852f0a560d2400c802707d24d9c83a47579bb650cca5346db94da29642f284f127e51ac6a35810e8bff0d345b243d78e760be20b0d4c502c10cee087864f028a0ca419d8c4d13ba0f5c36d85e50d1e1d643b587c90bfe4d1c58745ff94e630dc57543d793ba193c5338c2715ba4f649f2433b821e193c0a28109185613c4257833b152a50fc95e8b0a8677043c0a28c2b095e13c40b983210456193c33e85e525f20f3c53092de821f24741948c690652043c54b416182e60c843f6942b0e7605cc19081dd063a0cec698852b0372531a087c10f20ba13c419481e50ca205144b783d302c20f5c625881f0f72514489c43d7865207940b0896f1b8608ac58688c103da194427887590f9242041cb838d0726207c3e2868f0eae155497c85db25ae09542ff80cd010e1bbc37c878d0f320f5c224850d21b50586278865112de2c4462986d10f5a05840da899687a705cc9df410fa0ba13c419481e50ca205144b783d3021e2a6c5158a9310d629c4a45881f0da2373452a87b90f5a17ec284913902c22a340ae8925059a0c7419087ed28564f5c563834b0e7607749b383ab298d043e166832903ca19440a2896f20ba13c440f87b90d1e1dac3ad883107a61ac46448b091896143408791388d631944194814512de079482e84f1103e1f143dc875b10620f4c645947f11821ac45eb8acb17da373489c88ef27ca17e40ae873b0b52169c0ee942a8d630ca482e81e5028a0f4c645865112de13c440f87c50eb620c4a3f87590f921ee4358815d22722ba462281ed21020e4c1d38b9e8d630ca40a2905d07a6322c56394c503ca25bc19087ed28561cec35848c189e21944a4587e592ba07b457446b18aaa1944278881f0f8a0c8411585db0eb620c418e832503ba0064a3f850926ce0d2ca6386b10a1a1b84314919b07562c0a358c3ab18890f4e194905d09e219440b984fd059a0c841e9822b15264be41e7913487a70ca40a2896f0ca2079482e84f10d1e1d5c0b9832104560f4c5848b7b157228521e9c173064250ac0ee80190e7608ac18e832506520794328814512de417427886d10f5a13f408483d30fca34c452d850b020a1ac42fc85fb11820e543708627092923063288acb17da4f942d485a68fcb53145638173063a0c84a15801903ba1cec3f684fd26ce0d2c69594c687a705cc58881ed18f625741e78bfb08ee33f2156c7510f050a9e23c8dda83cb17b42f28a92828b1f94084814514ea25f46048aed18aa17a433e864f298230bc2768469069a518ca3081e502ba08ac4bc891b0c4a19aa0a2c96712fa1f94084814509e212bc1538a25269e04340f2891e854f25f408487e5028a12bc27894c1054e2be49a7810d03ca260a153d351095e13c432785e9103e1f141a6949328c208ac68886250bb617e425486bc828b0514a6093c8828b297460a85e90cfa2d7c46188c10c9e367c368875b0e3e1f4c8f8878329822ffca31949328c20574092822b0c3e0f441e981e512c6432c25e8def06ba0ab41538541028a19b40cb83c1134125f63f2891d82120ca463b47e595ae2af4a6087e517de19444be8a79144629a42f284ed0eee1d6c36887b1101e43249e5810d03ca24724bec5ed0fca2b5c55e94c117de194488d8af1280a07b49aa84b703ca25f288dd4db0bda194436890c90fba2bcc61bc6510bda07b49e193c726a92b5e3f28c0e957b53043f28bef0652304461b8abd29a20d341948c6514fa15542f2865128c651840ae822b1237367c40f87c10f8a133c88d85da8fcb530408487e524fe2b5c9d184af09e228a49a7810d12364fec9a3491b83ca246a9a3c4af09e219449aa875b27ea159c9a3533b81aa112256bc7e524fe12bc27886510bda0d3495e946104562b5c58352bd83da4d5293fc7e509e253043288329293649fc5158a9314e2179436887ad02c20794492527f86525304a4d87e509e219442f6927f0da21eb4586816103ca264a93fc3292982313a61cc78d0ddd2b5e2f684af09e2194433e881f0f8a4fe42fc86bd14c3142c8d649e98f9249fa3f2d4c10fca41724b3d1690a6a0cf44f4816b00fa370c89f8ae28fcb0d345318c3929de298432881e528c651840ae822b103e1f143f285f927f22b5c4b381ed097a4d523f2c6510eee1f0435e850b0fca300a8c6d38927f1) (ReplayFast.packedGroup 6 0x13cc5244b5f83ce435253cca791c4e48d47b44b578592450a5a9c1e70e992c4605b80b506ad2c2e644822d16a52be61678af88c3702dc05c861a9613193c9a44ad788ee296a53ccad714f12c0e82090230d5240fa57cc2d100512bc614e82129297252c4a484bd1715252e25b84af1295100632e8400800701440014ae989e62ba2575c19f29392ba6221854492a32eac4a88b9518212b5e11082151c692a3672e8fe704363eda52cc47b14b129fe5468a7f299d2b1e59a874d15b92b0e04c8418957b04cc17b4aab8c960bc2549c6551a3d2a365df8c2d095a31b253fc4b3095e2eb253ccfa1246a3922539cbbd08862fe2538c50326d920ae07b882a94db02e406181c294d70b4417841ab836606aa534c19d06ad27f64fe8fa1043e3922530c50919d5296e27e84de931f46443a043bd931e13c41de4a5985a21932513c3091ea5288623f84e093fb08741138e34936b2b242218aba933f4ffca0c47dd9aaa4b7c23e83e8854f25bc4da82a71522058415381090fba308c25b81b713191f760b0899f054e4fec1eb8c4d0ca2042461187dd189213b434793d314251f763288aab16f62d9c0f686c50ce213b42d486d12146432460342a7a7f605844cf8555054e1f745148a990cba05244d548ef8cba1944845848726251f764cf83d7021223bc25b89fd0cba1f740db89328fbb07b482d87dc93fb2c3c5108c5091df267c2aa8c2b15b21974291c14913d50a9e1eb8109054e298c54b86510d8a19c42d48a2914de26ac276939c854f23bc0b093fb0aaa267c1eb8c4d059a19440848523054e13b43ac87c90fbe322c5868bcd03da31fc2b88393074e2eea291c6510d8a19c42d4852309da4f949cd81e91371148e2918487091250ec57348ef933e0b344778c2887af0b340b98321285627f411f83d6944b0f3c84b43df87be425a4cfc2cd133d0f7e67d83df0461288627687dc942b102435149fd835e04224d0c46909da12424cfd4c502120ca44d0834f133d27760f6944a935308ac4d4416182c226d632d8109059a35a42378177223126a61e785de9343042436094c506520c6ca4a899f8d82140c087854f0a5234a24cbc0391bed261e2aa85d892f310e4558497189de20922dac5b50b6e275a4b7c1bd02110586166816083bb13b427a8bd282c307749fd896f02c231344b8898712f22c1c643940b1891261e54c865d130d25e6328897903da4d54276905b130719746284979961e2b9c32e84ed1a3a16ac9c883a7160125c66158c2314c62b6432e81ed179e16ac2da8c1f074e2e4a0b0c96f27f60774328810910d24c840b0898712f225c44c18c48930f28a4537898389da4ea24bcd3210ca225c40f6905b275125c69908ae709da34420b0c109298a308c5318ad90aaa07b448d85b502c22e4a4b7c7ed02111f9633d867d184d1ea660184ef179107962db89ce83bb0b34328810903ba07943f6835112de526c3d48bf318960e5494a87ad17ce1b423d4c10903ba07943f6835112de04243f68be70fca1ea45fb41618a061b04292832902c223323f2ca710fca2f5a4b7c1dd03ca30a2490c6c119991fb628e8d3083cb042428186870bee4db20eec1dd03c91d5e54b81ed161907966428a970dc230a44b781e50ca20a9c276846922561d6464583930fbe2f345dd83a718fd0a9e3f68c4e83bb1fb408492e702221b1432b82a703b9148e32893e513690a9e0848547054d077608485030d0e153c0dd81af0a464d0c3ab94c5063a50ac19082e503ba531a477c68702121fb432b82a70a4641cc9a18109298a140c6948349063a1d5e0bc8414854f04240d781bb25ce044417f86c50a061a1c32b94c5263e153c3d9806f021e17f41a4831d063605dc11f804b054e529a370d11f02111aee29293aa8d631dac9b444919586207a232d23d0d59115e36286de87af531408481bb018e0f8428f92de86a30d4427684ef17950d4660284f517ad0ca61a8816b063905861a7831b05321aea0a2c34f292a0c6a087c457089e031a084c10f028a042462b4145821e0ca4084816118e611940a284eb09e230f41eb8c1488cb12bc25e8c150936260a0a2d46b02890f5e1668490828b0424194810f02c231cc0a28c1518ea197416683d7187a11a437043d7859a1fb20b0c2cd28d61194087810907ae05849e44465859a2484358810f02121a1ca6284650d1a13ac477865b092211bc24d8bd1188225c469e865d097a4344407880d0fde412ca3f8757187523be08781090fda4f22232c9210d62043c08483d70922126c47785e9151229ac48f865d0a1a12f423248ef8c9e19f447784bd12e2261c589948b12ad23be32792f50c9e4cd21ebc9210d62043c08487ed07ae17a452e8a8914d612bc234865d0dc314344cb43d78c9e19f44bc84af097a297460d8bff12c6367c32e850d02661f0437088ef064a0f5a4bcc64f25ea193c57f8a8926aa079c5054921a8d60512087c2cd021d246614580ef220913462ec91e309a1230633e84ef291d043ea35810e8abf511c2b643898c9a0cee2af92aa821f0e2419d88c114f207b42f6810f028a319c32e944b0b6e27f23eec5e50cfa19440f686d121921f746d548c186760e240a2810f0fda230448c85e50aaa19740a489a313ca417c25989fb074e275248cc5e50cfa19446098a7f16ae1b4486487dd186d230619d8389021e)))) (q (q (ReplayFast.packedGroup 6 0x196c32b8adb183227b40f58ca30222092c64b80cd010a0ad437b4dafa11e0f246ac4d178cae0c0c68b93c31965353632c86570cb606f46d78303091632cc4f68adb1832423c6a65481a902195c4c954818cb625a4257897f091636be32b81bd060636ba986c5ed261951f629781c0a8f3071ca3ac27b040d51be1e28dd4a8cf039413a53e181a644c2988c5e527c11b365d886cc98b330649888c58a8b712cca2d4ba397464c445c6545b89723022605c6570962043457a4bb18c7a067c0e04965981612f44b2497b895e12dc4bd49fb895e12dc4bf49d5a8b62ec4a3384b3095e12dc4878659036e27544fc83a713f5519e5d8865714312ec65d885b70b7251bc32b8bba9763516c32c8657176212cc63b4bb18cb2195ca33946f1761519ea2d84af096e519ca37c3a728c9519e32c894d036e2e8aa32c6590cae4fd2a2dc6590cb6516c60b86570cb616dc614545b8cb627aa268c5e707a213bc26854598b4e51461d385cea89f07ac4c74cd38cb6334aa25c38509ae0fb2986c1ed0abd35f66be930ca89308f4190544783d6157aa20c5f3221d50fe2f9857ea083410401450b9887e42e27d3c5370d713dbe23b8bce9c7b3dbc71e8e2e9edf3dbc10d82171f013dbe7b782211f4d3ea6142828104f23ea29b8c1cd19f1277632e85ed13b9497e286925ea44f141c9b8409b86ee0f64913839a807f00fc04d543b84be0afa202c4ed08d215541ca929907a21012a1cc2ff219542ce12980cd216550be2f88584a1af01fc14c90d684130a1c104524f80660ddc1fd924f2843032c02f52058c22481430a541d85320922a0cc22b02ba0c2418f8b32a81b50347c68fe7042a3edaa06d40d044608647d0540d9ef208747b4540b8cfa13ac30f540581ce153a9ffc01b00d54fd62d593f514314fe650489bb03da26b257ec1e703d22bf22d5d3f9140e16ac50753f98b6216dc63753f598ee16b463f53f38b7231da9f6c22700c5446e10d911aa7d743cc10953e783a633e29f2c0f102c51306374877b09814f7e016805ca7b348546e153d780ee01d475553cf8f2a1be29e5c04303fa07dc9e3c5f30af94a9e3388699254e0b0a9e1c0df0336070a9e0c0e30796118c885845b085a106a9dec5590b8215fa9dbc19b29394ea60208122a747037c0e145bd8b1248bc39e87b70b794e7614984c720f516662cc91270b054e6e1c38580a723147c9db84de8abf4e44312855ea7235124334521f81a2487c02f5389884211221c3c64709c213941c388e8a70f192c2555371a08e12626cac40b1b294da6362867095af14b456b5367a95a03ec014535994264d262f389dea68708ec0845163833201f40739162a66b061c35153298bea0afa932c04d24c9211e03f807b04da211a945c19525154c7e03f8295018d32861dc83fb1941044e0178112a62f0da435152aba5561e0a6e9c3251ba54be6068805ea5ef13c49dc52f589e61d6a570c4fd15c14af60b9831ca5571d2c947c2c9061d42868509298a50f192417a52838be64a1c2c1527f8b4a2bc2921c501263d298604c8a60930f17944c352358bca4fe28f1c5f5263147362f291cca37f17c42c1519b819a4a0a84ec3c5213943f635f90fc8dff13dc37f470189fa1c026f7c5f31bdd2d3633d8b4ca2f319549c34bd38d0e2f4a8a1c6c527c5184e1c2861286670a2c1994cbd81ba32f220bc2172485105620b86a1082944c61da803300b9446e39c86e900b600141035119a65247a2882c2bb0572031a87fc4ef0da143f635a829f0d7101a60208068a1b7183c35b50d781ce473a85cc29321710d1e1a38345018d43469478baaa19704cc0ad50a3990a179c5fb508184ea09cc15c8248a0eb01ec040841aa0bf01f404084e4a0bb04d487f505b826a0bd2820caf9265d40fe32582f28ecb0b241938764992301f403f80bb017a3244a654151a94600a408a816f08f6054204dc0d701351ca6066872894b713f452d502389da4fd27e5c0bd00513dd632482f29ea711a424a4cf183520d5a52dca5b09ca33c40d280c69a1f343c27884f517053b1e238847519293ade0ce8d409bef141ca50811d295137be2ae81f30afd376e07c81889b9b4d641244dab816e4c8a6cfc199192935760b881150311347e014816f2959344616690f099ff156c1c04cfd82de33ee08a8150999b07dc0e690f098f70c9c86b874c8e0708b412a46ff8a3a34ba155c70305561bfa5cfc1e7173d2d36340867d16992a9e3408aa698e708ac5194c55833a2c440e14c5380fa01fc1904c4b864e4bc2622cc45182213cc5e54c4589e213d45f14c4189e227ba510c685144130ee61d8fcb1d9a09447bf4c3b987609341298ec698773adc1278f74937f26fc27a89c0986f0bc452b830294432be4475470182e22882288c51109c50aae87e82ab049e1c0250bc039142d301e0e78246980319242be4bff834632525fdc02319fd2fce32791be97df41e45f6c55b0b0524d6257893497cf0a5c1244bd78bae08d25e9c02700461a1464a913101862f4694b8034979f0e141f347658eca0b5a5e6ce591fc6086c7d94aaf8caa4c5a4e8caaf13a2079c5204bbf826643c41798bad8536084a585c43b075905a60b4819b02052a6e5858a9a97570c9c1ae4b9fa5e2371c3a64b9589fa11fc0b88b9511d213925cac4fd14b613841f4817121492d9e57c864c9493) (q (ReplayFast.packedGroup 6 0x3a7c2de80df03b23a740cf88d108764a44747931f1d1a19e4a7141d99d0a076422e85870b7a330c7498ea10d52142c0c980df1d360bbc28c87c722023a641e393ff20e114662de91291d1a0764750842b19863a4c354878f0a3210d46f58e968a331e3c26485bd22523a3403b81d91d4210ac6618e930d520a2c0c9804f298e3a7c46880df25223a3c90b86091bd608b474b90ed06fe41c474c41d98b7a10f40ec927e88bb3a8421585bd19863a4c354828b0a163a140c98e9b05de11742178b371d31117621585bd19863a4c354828b298e3a7c46880df25224c7c30587fd0efa440428c8e990a760f1c22e82a11b5e50bc4d242ef8b7a330c06f80c10186076410983a7270e0bbc03745bd9d16531c74f80df0f6e3a84a6f8e8f298a0fac0378e89075e08642de54dfa98a531c74f821d01be01bc84783af1d1216f66d785bc8f6f3a2ca638e9f29be3a3c10e87b71d1a531484794e39d1209b412689aaa9bf0a4c06f94cd0585531e1e494c6a5a3331c1d6480787763a523dbc43d01be01fc8e182991d26031c0f1828703323a1474388070e2e07ec3db81c7040a085474892d11d1d531e06f94c690b323442c488591d411ede3db8e88801b064c0278813231645c4367800d0415204e004800b102553761059133100d421675080b7084a10ac2148e991d3a3a5c1d390b50a3a4212a6dccd1199e108ca4e8e9ca9b3168c32654d799863a2aa69c3c90b3e375c1d6472f81c2031a158c2171d220ba474541d9803e073474480df03aa006403583c91d3e07642c08daf134a4a4474a803d1d1a0714158824b03e21cbc3a2819d03323a4c4008e86856307340ea801901be01ac1e48e9f03b216046d782b1134b3a347448e8f04da093411189a4a99f0f2c03754cd86d63a42a65c0d300bd531e03794c582b23a42a57c0d50895522e0c98e8528970ba474850eb886e512a661c2e51d211ede33c8e908c0b136c85a45bf813e162410e91930e7a1dfc2df85d7295e3a5a2dfc3250b12234413d86070c0a10942158e991d3a16fc0e58e8d052e33da2dfc589043a09ec103873d0f6e16fc87588370f161b3c3ae835d056d269e2c48cc32915210e21a8589043a379474681cb2326269c8a5824d0dc63a2474a8cf5108637e2a57d0b5298a52bc74954c5832e063c74e84db1d0d52bea578e87031a0644a5bce8509523a72a57c4db1d3a065474294ad85ce3a42661c0010016330a0b3c0790842059aa53ce85294b418c68c4b378c1644043be87fc94ef4bc46e3947092c319f459b495192a2252e4a594f1097e12e44b04a5f94ee12bc52f54a1844e08847cc549d894643caa4ac5090839524e57c82f2966f19fc3408b36a9231424209506fa0de3c3a9c4d3891e220fec74c538987fe0fc474b489d81a622749c4548f80360eb2a46c7a324320f629c4c3f127112e1e3548b86a9170a2410f8166a913034c1df844b24a20172a42c1eb1401520e0668deca90346ac2244f8da252449c1394f6786060bca71ec40b274d37ae1428dea951b2a347c68fb7042e3972546ca8d043e08647134a8d9ed2089471a49fd93fa2a32719c219043e38c2711c5390a22031a4e6ce3d1c663d9c7118e3d1c663d9c712406981c601a24d8c9b113362732719ce3d0446089410c8e329c47087471151b981c201ba47cc4691183179c46048d191a20e9c8dc88530b6223e2468c8a711a246e2455d1ad09e613c445554478d0219f4449541988c20f32282c5f10a0a41d2468c5bb10a522c628186fa911b19fc340888c915f234445884eb115d234627784f311a146e68dc89028a231a1405f80bb010201f428851b9a83246e42d494a90ce219d434d81552941507e128824f1dd950662d4936912054c6e1a18ca8a3cb19448f2506d8bea41b2868c2c921a146e62d491b89ecf087c11382251ecd4c66284926d8be241d292bc07f00fa2c7a6d7ce890ace3a526a6c0bf0176020403e93690ce21a6c2884d1780fe01f41a6831e996f473484587e30c524c6a60cc68d176316dca2346fb8d061bea576c5f3263111ce92e847314c129d629686b488cb0c9c2328baa93ab0c9c9558baa8c7b0e548e640ed876a3752066c0cd13aa041453a863d01da30640ad40ed8c7a29d408280ed17620e8c576410b8fb6495c319856e81db03b4085863c81db03340ac8cb714ea04e44ea8ccb1a4a369c01780ed01a236ba31ec0cd13aa345c0ac82b50c7a332a576c69f01ca52846a6463d805e27540668a7515da32dc09c8d2501da18f46f380d31b5f0174371915d025518f631e84ab08764d2a6a6c63f218a4a4417c4cb794ea2bb406689d50c7a0ebc255843b1a2e056465b8ccb077e4d2c6f34d178cb2195c2e78db8996f196432b926c95db06dc0664a7582660332511c9b715da07a451149a39346507c53a4cab8c660b5a64fc6590cae1722605c3c50b9d1306260805c97170f2415ac6590cae173a066d48113aa033425b84bd056a2e2c60580df00de195c0de830318330f246dc4c0b8cb2196c60489e503d62b425c5c0df1b5e01ba15ad48113aa033425b84bf097a050432b865b1966332c18181bd1716042e32c8657074e1722066c141027a195c32d8d4d1816254456d810b1a2e0d6432d865715b6196460c89ed03d636bc6598ca306c60dac65b80cd02f2351464f941919550336657827d0cb2) (ReplayFast.packedGroup 6 0x162c21d84351d323a7474b83c102ce081c0c8819703963a1c7498e8d063242640e38e88a23723440c580af852602ba889c1d91bf2087c1128e8b224e3a226ebc06b1bae523a883ce8f1d121a9e14686a6a2030b0412587c6904f3a3c264843d086a3a8474b8213039a07547448e8d0446209a83ec12d1d3a108c19991271d1200c483e843d0a1e3a7c1e0822500be1bb43cc844b0a7a3a6a287c50f064541f6072818b23c104b60c5843b025a0a3c07291e0825b33446678e8f09525274742906320fa1b8c8ae8213053604b40c98e92a1db062c0729290a0e30ee474d4daf84f61b9c367907097371324225489d9d2a00cc1df821b113a3a5c37687990dc645741df821b1b263a545cd8e9d09523a1488380ad031a02847434cb19d0a064ca5349f78b3618523c7ce9f19623a3c219818b03b2039c6fc878f04363a2c14e859d23c11e3e74d84c9086636bc8768e8d0dc627dc745829d0f1d43b60ec8df91bd6168402f4deb87723a526d7c18b21ad32c674f843319a2333c0748293078a117c19a8e9101d232c493e85f505810cd622f850108c5027e6fc84c91d1e0a3c745821f05263a842c4828d1d1a464c39c877d241a0a44749809f041300140c584a91d3a1aa490b851b066a0c142628858813f3a1483184c91d1e0a3c74582911d26087c1498ea10b12027c1044ce983160ccc74c88d10992162c7474859992a3a1a2c6c0e910b11466002801f002a00844688e9f0b360f14912412b85c23a42075c42f1d3102860198333113a112474b83ef23e9001609a8e850a3203ac002841f087610d42178e9d1d2e3a640ca8079066645c2002c0170142001474c812b26f237e2095c58d1d1e132401280a1075a161c09a85191d36418c09590ab0dd2446c745859f1d3e0f0c9f6458d800a3a6401280a1075a00740c58ce901d2162c42c9084800b009405083ad0b0e04d428c83331d3607646fc8daf0256418c1df8e8f0e2e42ac2c681fb0dd23a2c02e8005041536be09a812b2156418c374907c814304d46d790ab0dd207646fc80a11d16163474784c91bd63a64831907d899216f26f5c3c520c63a7c9078e948b1b008c0c58ce9051e1632050c1d91bf236bc85586e90e2e07ec1d7851920e237ac74780a119d137ae1d781350a3237ac10f8e9f078a418c2de8e989bd737ac02f5071843626946f5c005040936be0ec8df9025704d474280eb20c604aa674c1351d0a013c28c80eb004a36bc149828f05220a347508e8b1d263a340c980771016462c1998e991bd60f1474f858923da07ec1e387171bf2418c6744deb875a161c8f5913323d936be00e818b244116362c68ea10b4a084a421d2650b4300cc74a45199b5e14644218ea08a3336bc13b80230b42092474682830a31168600e82771b5e009400b802319a2333ca51847b042616843264daf803a3a2c143827b1d263a3c6d790c49bbb008c1244daf9d160a2421e8ea0977352b48314ba7832e0b9c7494b9b875e14f42118799295d242e92894ae8eff06540cb8e85295a3a4a39ec53d0846522236cc04d0a7a108c19987d50f421ffc48583ef216e1314093450f99a2333ca4e8e9d1d3614f475081d51d1a009c00c850f075a0ebc74a8513216a11dc8794513884a110474b93891216175c1bb948c8a1f3a84746828500ee0ccc05c843507463a5c2eb850f00d637e2287c53d084a01341df8ba71036338c5dc8b9b0896144c36c42078b120a2410f82070e7a1e643bf850e8b1b10942148e990b1a3a5a66ac4250516462a59bce93032e3a740728b3697af014474680771d261b8c37387d522263a747488b379d26064c742818f1d0e03ec0c5814f06d60b8c0e1831b0a3a32524d2c21b25f1242e19984411d2e4e24210844690b30a4c8e747fd85d2418a3e3c28517ad1c26149861484134abc1044607877e3a6a2ded1311d29062e3fe8e990316108c30341d7850e00320c5c7fd1d320ccc0eb8e8b031616f40cd8199033a37e47428e870e123a4c03a82870f8e3772199c0d306651ff619987fd033a3a4a3fec7fd03363a123fec7c7031604b40eb8e8b01821c5c0fd87fd04363a3c83f8e908ffb075c745818b0182498c95683d501a23a247468e8f04b633523dbd11d0491181e0cf8e9c89930344199c1d91bf10ade13f82b683af512c0ec81d68647167c10941d79d0a37e43e381d685633a7c90e8e8883af0674749819f1d3a066474381d724fe3a843aa842b05161c5c30384c901a20cca0ebc19d1d26066474382b10186030405d81d703aa3a3419183090356242a158c1d91bf21f1c0c580c11bf21ff4886821322523a243db8e8d04420ac47508077050a3a3c742885919623a64a6d80d303321c246ee47fd8ffa167c74f48599bf23a44110836b1d1d210e14585188ffb37e405a80c1044e3a4483e8e8e8f6f3a2411287b71d3d1f1e0cd906286670ccc74747b7818603043c7c59d0c291a9e12d82c08c0f03c403a818b0d4d16fe46880c71bca09dc14d82911d1a3a2c74780770396216410380d124621cf42df877f0782181c74c85d710863a5a287c289043e107c21d842f086a182c74e8e991d2e0f0406981670a1e112a28cccc31d25078e07281e288bb10841bb83d885df0a7421e861483b3531c74f80df03b23a440ac86791d12088c747836b254e0c0a0ecc1d9289616f20ecce91298e))) (q (ReplayFast.packedGroup 6 0x3ac6f28e8d0bae016c88a83d8800b003474b8ea1085e062c054812b01d6379474685d701363a2c0e5805b013e09ec0ec8df9043600148c98735232e486411b830508be0fbc1ed84c502be2162095c09f01363a2c13d84c9001a3a5c03c81d91bf2016c10d88431bd63a6a075ce93015f064c0cb94b68153003474b80791d4210bc02d809f01363a2c13d81d91bf2086c264818b075e0f146d788431d3e1d743fd85890b7e0adc305832b1d250036750805b013e026c745827b03b237e410d84c901523a4c0068d93075e0f1474f8cb1134e12a40cb8e9c801b161c1d3809b013e3a840548e9300b63a2c13d81d91bf2086c264800d1d0a12a474d8e9d032e02bc74f83c3134d02be0548e9300b6027c264809b1d1609ec0068e85094e0dfc2178cd1199e42a41718e90815310bc02d81d91bf2027c04d8e8b0436062c6f285bf1d1a3a7c1e28d930b0e464c74a914b00661b8c83889a480b7027c04d8e8b04f607646fc821b0992062c20f80a91962418c7498de51d1a02bc74c80eb02563a842148e951d2e00cc6c9805b078a1b8c74f914b0b12464a057c0af1d3a027c04d8e8b04f613240ec8df9043602a46588e93084a10847508e970102292a095c18b01d63a842148e97210a45ba075c0af1d3a027c04d8e8b04f613240ec8df9043602a46588e930a32292a057c09f01363a2c13d84c903b237e410d80a919623a4c0c584230856109c74c8ea11d2e0a7c8b740a983b237e404f809b1d16086c0c584a91d3a108c21584271d323a8474b878f22de0a6474683d522961b8c0b3409b815e04ac74c80a9052a3a3414e8ea103b237e4075859f1d2a364c04d8e9681d702bc04f812b1d3207646fc8e9f044e0f044eb40af81520a74750809f02563a6414a8e8d00ee0a6c749827701d60ebc21284c903b237e405781d90b4237e2075c1d91bf2027c0548277052a3a340958e9900ee089c74f81d91bf2167c075812d1d3904ae054809f03b237e40958207044e0f1474f420784ee0a7475082951d1a0a6c7498207075e031426481d91bf2082419786e300c61ff4748432f80ee13240ec8df9009a062c3a2878d0f2e1f543048197031e1a941978e9d1d0e151c29c82372546131400883dd1d2d082613b829d1d420a54746829b1d26081c0ec8df9085210ac74b8e9d078a3a7c74a8cf50dc62ca43028e86840f07646fc84c9075e01dc0268e950066017c37186eb0dae0acc125822d1d220ba474281930faa10ac74e8547021227220fdc6e702cd04ae04f812b1d3e07646fc82271d2a0eec4eb416799ea3a52095ccd1199e167c65c838302560e02057d48b24c902a60548e99031610bc063802111a23a7c2cf83c5197102a604f82a3031602a474f88d1018e209c0ec8df91d3e0f0404f8227074a275a054c59f0a1e167c0c5843d23c1027e0ec8df91d1e027c74f80af1d3202a4745828f0b3e41f2054c0af1d323a3c0c58207015210942108ea11d2e0a4c55840a9841207ec746828100ee07646fc80af1d320ccc74780a9009a059c8c5420983f63a447478b19166d081e0fd8e8d03960a040ec8df91d2202bc74c83331d1e0134062841f087610d421e8e9d1d2e3a841038ba7032a3a12103c07723de47cc88041fb83b237e40fd8217220d07ee0578e9906663a3c054818b1d22082490a8207083e10ec21a843d1d123a7474b8ea1038e01e4917828903f6144c40142099d2202bc74c83331d1e02a404f8e9f03b237e4026818b1d1a01dc14091930d9e07ec19a8209018e107c21d91ef1d3a144e5d392131d0908267468081109a082474b43359d1a01dc19981d91bf2013414982911d423a4c59b8cd48413166c75085d7109d081e3538e8e815f3a3c0c5809f1d3e10bc1038e8b015e485474681cb0f1e3a8405482c3057e0a441258e9323da1cd439c91970efa1f1c4008e971d0e3a8485a8605098a146c74e4207851e167c8f040af813e3a7c21783c50f1e3a840c592151d1a0cd484e83ef015202bc2048e971d2a10a42eb837707b21e6c0b3c6cf23d902be6688ccf24fa3a42054c587013e3a7ca6680af1b2602a474c909d085e0afc19a8cea81535334987809f1d3e53340548ea10b0e02bc6c98e9703b237e47468e950137175c220842900660ed49c4809b0aca172a057c3af015e3a2c04f8e9f299a02a4750828903160f1474c8e9502ce48541038e8d1d3a01dc07542078316485474681d91bf200cc74c8333015e3a2c21282070102031c254829120c62f5c02e42079d32109419981d91bf2062c74b93890a260ddc2eb853b07b21e6c0e186e7027244c20b3c43b086a3a7474b807901d73a5474d83af03b237e43bf86d8815f161c0c5828f01d6478204fc8d1013e161c0578e8b21da03ae14781d91bf241f407540af813e23440c58589015e3a8204fc8d103b237e40c5911b013e087c8898e8b1d224a441728e9507763a547498ea1087610d421783a51d3a1af420a9389170d027e88d8ea111a207646fc818b04123a2c0b39215018e3a3404f829123263a4c39c914b241a1df4371820684130824468818b07564a42104c8d103b237e40c582091d160a3c2c5907d1d31082688d8ea111a207640c58167242a031c746809f0522464c7498739229648343be86e303b237e4103c80703b237e4031820920c5059e14488d103b237e40c580c519d2) (q (ReplayFast.packedGroup 6 0x3a5e2f28b78850f26142f2898c85070a1c1418f9c9d171474745897a9d2b45dc16d4e938c7e191432587b69d2314d4830411f8c921914325911d260a50742d34117822e047c014406381ce018a2c8c6610b213a3e27894028e0717a43814e8d8b6e513a656c19f19593a2e27b93909d13109499d4b9580462e52153c565054d05862b281608e53063c394445d87e2117265cc3c119710ade29d82b685df169417742aba28a0aaa743c07b25353a1606593de9cf700b4a104e3f829a4f0a6cac42d1b29324609e928a804300846484e338d8a490a294c6c10a5137e603993d69bd706848924db18d0610f434290b524de00d2477c5e511dd187e33f861e94b711dc52d4daf8bca4dca6bec65526a9353e33f934692bb17ac4ae4d198ca64eb25cac017172915ce2f6857299eb17b496b47538bda1d4a674c345227d311e2788c469923005464848eb8d0a23aa66ac5e5231933462769138999f0b3ca19408d811a4c72666c04921c501a60ab806899870124913904e997300c411294ca9963068c6f24c1185323452183c1970d520c1a5ebc6c50a9d0cee090811906752ee628085f108a6104a1e5c3cb24b92e9e2798395095e35f2266c53f099a11041e79490973704245c6c5f5280116fe36185be970f084c893855d0afd2cde0e7941c95c30b345704b29a2520c6a58cd2cf27fa1dba56fc4b124a5077e10781de9587140437d4ab18bea334a525c64f262527ce2fa91dc934f196492540638866018a4d0c15d0dfd260e2e2867492f7501422f854e92cb31fc2fd8c84926313ec2f883e30835233610a90b2913b056403745918aae17ec2c8486583ce07a457d48598ca2194c5c6484f8ac20922426c2990c31210e07281c2904f1afc9f1481185e60bd414d93ea900f154c1c148058ca6353a2dfc5bf0d71200e8798af08ffb0cdc3fdc2cd1ac11e6e32792028f2f0cf42df91688f1f0c9435e477f8266443c1978af919991df60f586ea8ebb14b4975473980720e649e780868dd719543ac868f0f921dac37546ed8bda07b43ed87630dd732ac2b646d98caa504a36bd1911a951a9e27886552699182e56f8b9307222f22294c5290c13183435a4607895604d484345bf8d860dcc85c86b68b7b399c1fb8e648b433a8c79a458b8d9247721cec2250ace0184926839c87cf10b41f3411381de044a2b7c42720a1146e02492068a331b44315856a8a2703e49b5450f8afa156c9c644cf8a1a36c2264c4eb0a1a445c267433583d60cd416e444b895e3472224c04300d9107e69d858087bb1f6c3b191d30ad90f6e0f582c9235d0f6632a9044874b0e947e28f9b042e3a0a1d2ce331c7e08947b84383872a4a621bac69b08390cd68ce856e866719b40a1871f102d0cbe024804302b50ade15b8982865732a41aa85250d82140c46642b790d230d2159c97b12c90ac604084372161016e02d8ecf1d72093476442378d320dca104c4532119081e5ea85eb187d07ee0d28c9483b30b346f1418b84fe20120b3ce7b1cfe1aa4731415f8da60b5a096c5f30b0504ae078893081d717d408440afa9a24dbc60840ad8d0e334a054c67f0ca62682050c5f51585027e32482f08137108c0cb87d480c70a7c861405b80b63f341288f8080b7094c1278f76800b036c12e90ac800700140728e8f000609f4749827b29ad000e00280e50006018c74580ad00b63a1400280c903b237e4747821b2949018e002905503b237e421184251d3a3a842d2812c8007000c7458cc30135000e02d81d91bf2418c05480af0006018c3768799000a016c7429055032a3a740c68e87015207646fc809f01423a5204fc00520aa07643038df880c7001482a80c903b237e430380628007027c747805b1d0a07640018df8815f016c7428005019207646fc80a31a3102a600281d91bf2086c057409b9d26026c7458e95000a02a4057c0e51d1d02a605480791d2e01dc746800520aa001406481d91bf20ed405786eb0dda1b5c3cc80eb1d3e089c22482b307de092c96c40eb83aa001405b8322815f001405b81d9015e37e2054c05b1d0a064c00280c9016e07646fc804d0faa1b8c054809f1d1e3a54057c00d19ea088415840a9a0aa001204fc0e50009026e02d8e851d26064c00280c903b237e4026809b24c6086c74780e91d32027c3ea86e30b79027e00280e91d32016c74280c903b237e400491c121563a543749130813707646fc906300b700140728e9b03b237e4002805b077e415202dc4a91d3a3a6c0ec8df91d1e512c7458005019236bc3d2805b1d32108c29e844a80b7039c002c0a9000a10ec3bf8e9c800b001474c81d91bf2027c04d8e8b043613240c580af1d263794746805b0b0e464c8a586e31d362ee44f9405b800a3a640ec8df9013e026c745821b0992016c74d9063077e2274031405b800a3a6402d809b1d16027c0ec8df909523a6c74e83bf0a7a36bc3d28b9a815f02bc054c0051d32016c04f809b1d1609ec0ec8df90436132474a8033076a003493286e300162192006c033076a532a002c05b013e026c745827b03b237e4264804d031610bc002878f11a2031c14c8e8d00ee00340fd918a801b0014217818b0f1e2344063829f01d5001621781d91bf2027c04d8e8b0436062c09580eb1bca3a3400288110f350016054842f000a161c1d68375001a3a5c750818b0256) (ReplayFast.packedGroup 6 0x48ae3c58b7489a71424269520384e2074c8cb51e5a23a091a804c2fb0b7d3ffe90286b69da31f643e29234837f06fc0634d838a6a031a23ac5071b06127c23a91329bff40246ff83f707e23b426ffcfff07fe3b4a2dec5bd24e60fc41ff8dfea0133b5480483fb2001458e29a8608a267367c0c4503597fe3e9c64a4d4f86a6480a031c06328a50c2e185846f24560c2a5bad41124992afe5ba8b0686fb0df413749f38b6a37b2185c30b1725216628086bb8a4a40d2185c9f30d7e195c18590690d762e6c6878baf10b22aec33885a90efa275a35dc30b0d7627ca4a3c395128d1aee35f86ba93e72eec5d789f3061653045d48b9d15764abc6a749f3a23e0c2a219c81b0a4a1b04490843312f521662f58b84861f27cc153430b97264a64341830b16360c3c35f865720da2ebc5d48a450bda13c4834913315750c2e18786bf061641a45c98b85157e47f45d493e3129e1a9c55d430f861e2eea290c09924ba29848b18188861f0c2c2968b1b17260c2c95684fb175e21648348521175213c4964862908ee4b0c26f8bb702ba0f3c2f291e5103e17e48db830ea59316d45c9830b175e4ab42908ba909e24d4c8348d1d255f17945db435b86b608ac15191ba8a4313ec29052ad97262ebc83492991a1e2e145dd860b26a62afc895862728594a668fe830aa4ab14b48e451a98bea36a25d3c4f5072a2e9c312862723524a628ced255233a4b3a74ac4ed08d2043474a9406a3df0924a0e82970d6d134e04c8a6103120f3c26946658602253a185cb930cca1afc52886650616455c5ce84ed175e291455d85ed03da41a437551578d7e195c341906c9a874f8c4a7466597262e742da866517751e3e2fa809904e519965d784ed20d22edc2f2879b25e621a49a9440587a24892185cb85173a2ebc1858bb71726350c1ca83d1080a455c912430b970a0c2c5c9430f8f1e0c3a185d2bb10b241a458d8baf173a2edc5dd855507a211a41ca84f522564c4446093090cca0c2a81ac063103540a632f879a9ebf40d481484cb1ebd2afe2f58bae948f291ca388abea0d319ec5de91ef298241a28f7c67f173943962969384956704342588ab305b141a63408b1a9bb714b42554d37a1ca1512675c23d0a12026469b838519d534de68f80290632376a400d2dd1aaa08f48f741c98cfe41a201bc03704a207240428d3710014aae072930ea54f083c2d345bd8b7a37f28d1c10d23454a8e2fa83e8a53717c42094ef18cfe1e6a776cef11c0e085c7764e13a8123c1a708ce13042a3842945c141027e3b8a93fc5c726d149ae19292bc934b452c37189a4a4c717cc66952518a3a471a87fc67f21fd493604c85f504e9492e2f98a70904320847424ba78bd62e9a850c5eb0aa6428227fc4ff0a9d490e1108e3a8f2f0cf4a558796a46f0a5c74952319636110c5924d87a2524b4a68ccd1905b218bc31a8d869b37171c33886990d36366a917c68d2615489e2ae81cd0afd48968e68d8d9b1a261a511c04100d5268e4d18a22a44301f498a52178d2e1a7c2a752139b7216d690985b5175e16ec503521397764fcc50c4f6f886a3dba907cc6926a6303a757c4db24192f3e03980791d5d135e26b8437179d48360ec9207863632528e9ca9905522dfa8e7c3ef07d146ae2eb845c88430aa454b408988420fdc22391ab0111410603b807300f23b127bac38120813a8e0e691d31bae3dd475181cd0086084c09881fd017a34ec9e54f759bae473c0e68bad0cf23dd49e551cf9bae473a08bc117093947d634291f4a4071b0486d51f58c9a47be23f847d00513ce625789ea9d47010c0fe85592795168675185a11e723a928e9cdd723a53ce61ff8f38a3a7010c03380b7221a473e0e685a3279507965b981e516f9470602181fc80c71b040315197808e07f2549c5eb152508d60e582810469464e3548904a323191c9d384dea31b171c33a518b9506318a8bbc43907d1451623f81029baf0f24a69859f004e375c05b8212a27f42542d34d1380fe344a411c07510452cee32d8b3aa2732c2c84a513383da465245ac8b5137a07a40f58a2ca26310949935125a83e000a890c4f70a3e138a88dc6b721721ae288bc2bf1fc14456074846292cb2594645511389ea0e549d98382a20f069421b9103004a4a5a880c6490b4d43de04c85f5271943ce0f592550b5a50f2876c35321b5438e87b8647237d149e0ae8526956f198428690d895671d8c6e9492992522acc55b8ad0925324a449684ad12552a7e33f8681153d2ace25d84b11565433e3289310a187433c6a850b39d220eb2858c64f24d542b606f82a0a13b1adc5788a56a133197c2d88668a10b0c9c41d507d9846179c5e44dd38f9e1e0c6e9835ca0e33e247f182151f65418e2ac812c9ba7374c2a04527a5560d720e0c5270381418614f835690770d7441d8740a0ab179c564505195b212d455d4fcd9692179c5924fc5a07e0a6c9644f71817a2be47b84f77878a4aa2213c0750996109c0934f71a242524a214c42922e13cd61d7805e81c7038ca6740638d72018c4904d3986ba1e0c3c2876323e234e2767d23723013b2628e8eb988ee12aa750d04b21c13a7e32488109d3b0b240f58dae978730ac2788c6a970731a42588c2892ab25545e18b810976254a4aac955170612c44a34955895a12d44aa4e9b990e179463c4e9996e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e6e5ea93798bce3122988cc630bce2f8290fc69b1ffd259e4b38af2a31309ec90f4c678d0219f44e34c218c8e4de469d4bdb88d246225e2cbc526222f6a4c5cc21096e262a630c67d0fca12bc6334aef984212bc6304ac595de2b52521ca4315a213d4562430788560c1a9c9c7c528fd4d9e25f84b912fd4cce32c85f1158549ce340867d169149be0f389d6a41f18b42474a358d0219f451a423184621ad20ecc1d905f147ee08d815aa3ab44a49f9512393d616c460f509d81fa0bca2d7d055160d10060148d3b070106ce0d98401296226e2195cfff06561ada200c3a7296606cea3581b286570a7417c41b38b5e100446881b319520d4c19541b38366448c9f6936724e627ac9f4890e8367448c2d78401074606cc2d5cca910360d4c30a41b38366078489193ed26ce47542d58d7c8367448c0d945aba0d616c49ac41b3880216bc09983a30b5623442d485810b0a19242ae90950d3214dc84e83530366031a8eac4010b5e1d741d185ab0b52419c9b18a6120ce1574a1791a3a9aa07da891c3a70b5d41ae63e85e717d5107e08c8121083d417667791fb14e92ad623d905c8b5f16bc20086830b5619642ac8a59156a11bc2ac85a9238a15f4a20926e9a1f079c5314ab591a210042d585a90ab215f43508d0f0cc61aec9079353156933be2968cee9a1f16ac2d485590afa419c20086a1086616ac2d48559238a07846874bfd8a064752508c2cd28fd27ee9d38ce293a726342f489228b4f27ec8918c0e8803100493a85a68b7713d45ea45a7880216ac32785a70b6216ec60f8b01190219ec4e985e30be217cc5f58a8b09ea079c6be9195096e2d1c4c481bd16522ddc192882493a719742d88b010b5616a44e98989096e043433591a32726310c5a381e109ee05cca17939a93a716bc2d885ab0c9e04cc7648c4308d21b5c5f589d30a1641ac63e49d38b5242542be46d7a16a2ee22ddc5a70b7616ac36b89d30be628442dd83a71726253c5de8a45096e0434a1249d38b4e16ec4e98a11874e2aea4e9c5ab0b5215642d386d70b760e9c5c9894f177a12dc086865d14211b5e2d385bb080216ac32783a702662e4c7648b9d08d24eb434c86a10be22edc5c2906b0a160eac4bd45a78802198c2d389eb13a6243c25b861125261b5c80c4a11a66615fa2d3c3a70b4d1b5e0de83028b4f274c48786d7296616ac2ac85a90afa419c2d349d3836e100236bc4b7097e274a2d3c5e313be286c4f584f527b51006a358a11080219e42008a111d4607842d3936717fa1b5c688927297fb169c9b3861125264062508c5ab0b5216142f185a726ce4fb45fe85ab0b5216142f185a726ce4fb4509867d142110062d3840128d64d9a9e1c5810b0a191ca265367a6ce3ce679c89fea6cf16c4985cc5d095e307a200d46b0b4e4c2c93994092786169c9e78401059a16ac46885a9021237bc0fa937326ce0be29e7c5a70802169c509867d281207849e193ed0b5623442d494050afa192417c93cf03ea04d469d530ba81207842d385ab11a216a498586d7021237bc0fa937302a14c2e2d3930b08030c94200530b8b5616a42d393c3280615f4a0481e127da178c98554098b5650242d485850be60422a04c5ab0b52169c9f68b4d0b0a50162f18bfd1421100650d92930801500e3248a56a7ff19248785373804a006c88785f326e54fce109828f04dd2ff62d88bfd19014f0e2d485a70b5e4f0c1e64a1197fa50b432f8a10a7bf0064011841ea787169c89493c3224e44349d985a727da46ec9ef53eda7ae16c460f84f118b94f7e0f085a702124f3e36b93cea787169c2d585a9278549ce2d889891602307c9398c5ca7af27fc27889ea8daf16c45a38b010dae32029e7d30b2087410c4d553c598fa17a454553c3a85e16042ae8213276702dc06284608b5f16bc4eb85b1176516be2dd85af141d169e1d385a6a61735f45fe89bc8b4f169c2d585a9258715649e345a78b5615649e18bfb221e169c237926f8cb223442d4857d0d261a8496145a78b4e4f0c331895103c252cc2d585591a1f16a42be90670bc635f49e78d0e8b4f4ecc3508cb507564f0c9d985ab0ab252cc0f085f10bc6193c2d493c50b4e49bc52b82c7059a2d3416b876b21921a3c98593cf8b76276e4ed89eaa78b234410881aaa78716a48e285aaa76716ac9d6c5590b5215f29c8c4b9241d4de608c849ca6e723442d48d3b0af94dbe09a82f8a6d71a0459a5355a93212bc3e65061834641829a6caf923ad045e323855d022d4d1e2248584a67742b40ad53278ab644e2863d0c710554c7e2f383d127894c766919270a5eb17ac97a4b29859a2ca298ac4f70d452ca65948a5696871a045a15313a07e4faa988c4f518114c3e23b947ca617343c36849d989da13d44ec49db89e213d44ed52f9816a02e429c52dd959a13cc57b52d986a6031a96bc3490696031a19dc5070c8e0cec24f52c984de465c13849778cba13ac2868976a587333424f52ad82362be2294c3a70b6906c62948d4f036106fe8e4843f254106c60d881be9b8f04940a1432d8e9a371c1964d318a1a34c461f514582e245122d5c6630b6a0e9c2d55299887e2b8a939c4f127d11836307860d018d40261a19008978b13cc2788bc498eb19ec33e8c74968719f45a1523588f20e220a4cbb70aaa05244eb45218a1214828d1c4b72345) (q (ReplayFast.packedGroup 6 0x3f765f78034933b198c4ce85cd24652676331899d0b9a06cc80b499d837a04240d9866305f6116c2e6903b0b9a3fdc7cc93830d42469c9ef82471fba0934a8590311d4e364c17490391f860fc410a899caa4b0cdc5f3552382663a9a928c4f724a1432e0da895097830bec86549b797820bca2dfc3430b7d26ce4db844b136554863618cd2aa3f13cc525539b93fe13cc4ef52838936253a08cc507025a0464941517f821228d4a2a864f14f645fc5295295a0fa4a549cd551d8be6157469d80952101546e2f38c86a5fb472c97e8666aa3318b497955178b864712070c0e104e954567c48e5904423f8aa89c5f304e9272e52592f30d02272a5f9c64f0eb62fcca88c67d17e9123e24787cd17e630aa907d20f0eb5543e894820d06f924b635181b70d9512fe49684bf096e2e4aa86cae5056544268949108aa1717342c055098d924c52471c4b325291c5e4718716aa0f13dc2705503aa0628da7d2c21f1f49478653d84f114c50ab61568a189223280448884b113d90ace15992f2908f02ec03f80b3017a02fc8f08067108d5396226841ca6cf531450951f59a7647d2423c8d100f6211a8ccd367079a0c2a814c0ab01c61052159d0290565459e55594e505f1368603f807b016602f48b3484780b627344234d6f81820d547ff4cc587aa08d68cc823488433684662821b1add0ab62108b7c84ab095415692f09da33b44728540b87a2502aa82c6990b050b1602382c4926b12f449a55038bde2c92a7ed4fd140d436e341911d23dd0d16361834521b524de25b8936aa030d847ff5425941e27fca1289eaa9ff17ac5e450a1872a4282a7ec5eb13bd53ee4d585ef13bd53e649185ef12b553de22983e6a1ef142487b54d7a9ae315a84bc10f212d53d664285e518ed53c6908841aa9d316a49cc54e7a1fa185241cc6511071187e1e8861e96971a0433e8b4a855f0abc0fc86b68e572ffc39586bca9cb129417386b8a9c717bc5fb45138052144c07984aaa9bf315c2f58be0a487490c4a74eeba24a3baa4c5d0291496262a9b3d36725e5536e59284f516612cf62788b3ca9932cfc2788b30a7ab4f5461a84ed181d28fe51f85ed16e53fae2f5868e9e073fac2458f028b4338142de813b0b412526a648a96928f25244a3894ca9af17b453d5395a72a106aa69cc2909da313aa68c19d2745533ea2d84f12315516e6159339a672308a91cc68524713166a668c7697472e8ca2d8c58a99b17ac5fb54cb92b617ac4c253158d0a4c529ccc6512731318633d8c6097072e0c4c954c7a98e248aa64c5ed18ed531e2f68984a9673fd47e082151f2d4cbe25382f4a46b1a543428693296600d262dcf1b18b639f2837c2171f7d39c62658e709e1b4cbc91a80289c0b4e248378f0c9c07380c10a8e04a98b179450354b793fe110c4ef533d89321a842c15243a48625fa923d33d176d490e221895a9edb3ecc09f8f209e4b3c949238e2d04363dfa792cfa524863db2709cf250436384a792cef702763c92a59c41d2299090e12d8242a22b10bc88a4d8d9b1a3942a58c02f005a000aa56ce431cda175c73254a79cf239bc2eb8e44a30f461c545533da67a2ef2a52c44317ed526603d80810829524e0738460a6a72eb417a534d8e8608a239fc73f04511c863908146a257194c3ac87c9072615ac318912a9e7f4d4c79f4ec982663b2279fcf3f17251ea634284fd134d16ee2dd87a8984334ec9a645058a0a3082890c173224234a2a46c65f0cba2bbaa45d24d0f1e0a343db548982e200a219dc33b28451466334880f23e21f6c28c547d80fe457e03d915e9bb711dc6ed544f8c621252a26c38f20d1512e27e8173070d134e8c0810509a54f2603f807b04e530be2aa93271ca12b5e83e875a930f4e9c56b453580ca012a142c535279213b461740139b02261c686828500255076a0e914f0d6d22be8b988aea88317a45144aa1953a13c4550543d8cfa193c9d252678be2499ca17492d897e253a495c92b095e24b2a19d2f11521246e2aa85e503d6246a8ebc55923ad50b692692ab0f1d4e06139938104e9046609081191a75462610d9188943b19f4979499b933626c40f48a1ca84b197c2254d838bd228fa398c5030d7516ae35d80bf0b5514de29b8d8283e31cc40f854218bce256a993c1e1135132860658ca09d4f156499348019d4e20025d3c4af174d0c3e284830e823f18fc08f4813814a204a6a6d2e91a994a9e2b092a69ae713f46b9541f81c22272656c0e719592e560128b94a46f156c8334bcf80ea2f3a8a7c315246d0596349827502ca09ca266c4eb099934ce2788d32919b09ec46646138cfa453a28cc6510a3116de0128612873b00c41ce43db8b6e0f6a267c4eb099d112e278844a93ef10f44fb513184fe44c2650c03919412e1e1478b868a1f17c428741138282044a409c0a3102535363428d4c81db0f0407646cd81ce1b328cac68123292ae62f68ab892bb13d44ae5413a95653224d4c78f13522982a08c1b32813258457292f292a70e4c1c88952a80b22bc979539183661e6a79fc663272112fe25984bf12d1316e09d8f3e9837306c2788c5a98132d349794535a79230221a3cba10a6a0d1aa01c33d1ffd4fce90a831a93f313c44fc53ed8d3209ba2ddc4ed0b754f6e47d8d8111e14bfe97f8b06858b099c16253cfa4e61d6a9d6d3011845) (ReplayFast.packedGroup 6 0x10cc24e81b507ba1d04407865d0cf6121422c85550a45127608a8bc5182e1d0440b87d318ae12742578540893b142c6988c5687bb277c0f58e5107ba25640868bc6890b13d4242448f93be3a340f58e51164512162f59414886710cc587445998c62fc45d38c22886704543318dbf022a06f4976946b1486292a0e0c44112ed05a658381eb1419045608a8559025a04540b4846f133905a608a951702d212fc09081c10cc605a418181150bfe4714a2a8433130e5042219c1151a9e27dc40d4367a96e275a0e0c115074e06cc0b484bf08b207020d3c4f509660e3c3334169822a0e9c0b48115034e05a4a2a81b306ce2d342198d871e7d10ce3278a4b0da21e6c8648629185612cc52389d686cf06dc0844169822a545c0b441c1a8aa0d9c0e04169822a51540d9843302d204243ae9410886710cc22ccd87077910cea2a8c0928aa27ec62692f2838319b440787ab2a32123a0d3cf3f02d3149440d84331aae1a842cd8d6a822b04840b481c10b5607042f981a7024219643318459025a36845f786490aba04541818b4705e204d45f38d3b0263025413941159b4204c408a445988b207040d38169093a169a22cc1c10be6069c090866308b212140968bef0c921574098830310220bc2098c12d0c92191c6d086830a6a1ff469d89a702620be43598d5690230d4c5f3837c890b11640e085f3034e05a409081b30cc61b2c3d4812d1b422fbc32089a7090a1ff6096855d0c92191c2f985351a7604c467d82f903022f9c13944598382069c090866324ae11641a69461219614d43f2c303161111660e08663024205a436586870be6196499a845904e51276096864724ae0b3429a8cfd1a750706a3581690366193c0849455093a07044c38ae512c21b443cd90c90c52197c5628a5f28e250920e0c169036619b48f88109038251548bf83bd25e635f40f38c66893b05a408481b3093a0ef43f2449d969a515424e45ab9bee04620d3cd1d034d11669558274834f069c33185cd2785069e0b4810928aa198c0d393832a161a64350855b08b22544099913888b34174a08420f826a20420e0ca43143e2a8c97941a7a8d6198c0b481b30ffa51540848b4d1e7e12720b4c5030b5649d40908663034e06dc0e085f30cb204b42ae81688383069c0db820f0242198c2f98503234e04b45f783030382027a0d3c1a70366515422c8b4d036e361c4c54459841e04843318021036e0c0c5b281c186920e8c69441a7841e048432c8663038211642f9812d0aba36845f7811502d30c0c0d34115825a157432486470be614d469d8115026205a44de4535812a046c29a4befaa1e475222cc1c103663a7a0e0c1210042083c1d7853b0366196433189fb17e6092c2f98bef036e04b4323855d0ab62d1c18181c123aa04d47c4900b2006027c014803d0692025422c8ed7202202260678088841f083c0db84be841f083c0d986630ffa3a7e5a6945525e6361e4fd85ba841f083c68ec5f30cc64e0a107c7ed0366198c5f9820f097d2fce62694550b764bca5c4cb2509de2ce214cc2cd069a1adc7ff829906352d1e18189da96130d346c394608ccf193c584880f0cce188c5c44b098f56483a4e5c6810cfa2cba4dec9bd05f1069e8ea89db013e069c4decbe7105a09ba430c34d16511fa61938b468fcb52349aa87e486cf4bcc31183668fcb31843cd43678cce203c68e8bf3289a1f92107d5232a1505fe06290fa82430484a8b817e83f3083c17c417fa8d606d40de85a71d3e05fc1a181f9037a0d9c3d481b5066e06cc24241f99d3e05fc1a18337064a17cc0da827504de02ac1159129037a169c0d9866d1e4a203c3a589c914662c1c3f489bc82ff3a7c8b982b902fe1b0c7ff417f9d3e17cc4e581b50b4e45cc74f85f3036606d40bf89cb03f20db43d484858cda203c3d583bd169a4bcc83e85af20d6218494a8fcd27d20b242428b091319272e32c8bfd2a123f720bfce9f22e617cc09086590d0e495c6e193bf1396432c002927d0b0a05fc1e4804aa2e73a7c2f9826f233e09d404a9129219604b4324936f2a39432e11e8d1f0ab604b20eccdeb03b13a7e0de8e9f036a06cc81cd2550b4e515408494089d3f06f40848b4d036a06cca2a83bd056530260848c0893b7191c3208e9e9397361c6e14121a8d604824cec559267904860908663037a432a090c6630ffa04822ccc1bf277e05ac9ec41218b320484455d2a1052606e416045998cc61ff42cc812106d64964924912f0a0e06e41b2929115561262430d07d25fa16ba2ccc6630b321ff62f993828b3351540d981bd02120ef4604449d877a4bca20fc2fb0ff907e62c185850b32027a090c41f0ab204b420f8861037a042433185590366196445593830d2607e40ef846f14b21274090873a915751544ce4861883e515432789cb254247240df8345037a06e42858109035a344c68280c71876511c4558860939751540de810913b606e40da806f036654544e549db883e06f408491c528aa06cc17d89cb037201bc2cf8f249397276c4e5499da2e6511ca0241df859e077a39dc3a9005107e60fc873b048e47940ed94e0883f267420f85f304de01fc08c441f8cc6267481c86c306863ffc05e85cd083d40e6331899d037a04245a694550366193c33685cd101e1d6c457841faa16191c20f849ca06319642bf86410d45))) (q (ReplayFast.packedGroup 6 0x2e743439057170a148c5db4ab38be61d1c5de8bb30cc20bf45aa82ff129e2aec32a8657156619bc5db92470aae119458d82cd23ba13a46a18ea705ce0c6c11586130bce2e345c24d43859a1d1c5de8657284623ac5c98b9d021a12c476b4ab38be60bfc9a38747177a2ecc33082fd16aa275c4538611248e119458d82cd221215f41d2855b233e04d417c832506ba48f487047478e8e2aea3cbc4c70e111d1e5598b1b0f2e2d5488f87468f2f0bf43cb47478d7e350c5d486bf15662c6c1a686b706161a0c93e8b9328c2498c3a39422a4fb13c408684b11ba647163b187ab23892ace35f88a715760b2493b8ba9104e253c93c946b16aa2e4c2788ab2a4f717049b4527985fa16fa93bd2e724ee0bf45aa5277a4ea229c93b8731177949de55d9143129e2e4c08690d082930c2c5de865d175e2aec9578148a41f17ec2f28810a3cb078415d51c585b218d4a0346d385521b4a4eec1b313b9373e6e790588da7079c38186d316a5432e8658b7283f3192c0fc51a994de0aa44fa50f9a1f2275a8cfc1f503e600a28ccc27b042a49ea466c1c7042a233413d820486eb1a641ba4aa98b5219d251dc5a926d126c60e388cd042a51d24cdc99b13622aa40f38a3aa2ff09cc13a828d256929762e0943e93cf29744f38ad2957f157c55f5173821209128b2c4a3215145860d9865d0f3544e62f2865117ba1d640f087df1351148e2778522a0af196482b50fb8caa49e26f1c4a303a5285618b8de2880f101c50a4eff9dfe43ec48a5125833a067c9c24ee194da186c9918618882f050420b813f1dc143ee15489229e53298c1548b609dff0aa44a2426984d20afa723ceff1c8e04ec79442558552095287cc76f14890dee9c0837b04dd131e06284c69087482442150eb843a393a070c0ab01c201ba874ca6d2695437e34c866f0b09415e2f89056a1bb1a6c0c4819927451fce0d987f296af21fc47f886b0caa2d5a47ec8d1010201fc95f88fe917322e42f388fc8e271aa438950cb940e0aa454250b1847a077a850c6110e2908e61678def03e617cc2e08bef293e0bd4178823d047204dc40e8356a13b539ca29505d977e0b34099943922164cec2f99380a0b744a45d6831a8097012c2c150478cb2191c320855b041d40fe91b8561207337bc01481f5285d083e57c820f00513dc609a8b651ee2084a805c5f30aba07cc2c14aed8c8e2bb48234fdda21610527e2c50d21be460277cc68509f646a276bced71b0925de7e289769daf43748c04ea1a13a1932644c2d12659320e63f8c8b189e2fdc2918c84824b04941794a9b99122a6c6418e9f8aae184a747cabd21f23584578859d1801232633088c89bef171c8ed4d839b062de2378c5090de1012e0258d3a9b0f194c32a8ad896f7194c32a8ad2962f2c5c3818b7a9a9f4fd42e48f809a630afc2da85cf1f01347632892f499fb31a467dc4f11851290e50084f113d9132623484c893e317b452149e583da1b6236dc6db13ca13b44f846db89d61b6a675c1eb17b928165028af298db2db42788b6098cf0aa45144c4183d245844d541e983d207b44dc4c09a72a116a5f9c5ed13552f1632b931305ed244e001912504a63be21a0c341121304dc17b49079212241c0f5891296cb0b4482d4b63a42241e25a3c27104ea073ca9245338a664722595cc6d09e230b2572cc6909e62fda49cc6810cfa24e256ec65109ea428256dcaf509e22b6a55acb6309e22dba551c67b26d51f863f0856a9317142c97547e18c5a262c3f04a5f98d252945dd4a4780f601f42848188948719ec4a6490983da24224c0c66313020e9c562494d83da19444a64a039882280a506c5ed28ad27de57b84f115b9266e2b2899a937b4cdc583499d80fe01ec138498b8f623a3a169c23d05a5261e5f3930505e125f65ee8b0692ef0d5c81f496387423dc24abc35d16c1254e28494ea929b1b44a1b9398928f4e2c64a46098d860cf4194814522d24a6435b45318a6218222c6d375271908ce119858d24ee028249bc1eb160d24ae49584b7097a2b4249ad3ef15b1238e0139324915724d449b8b2a89ff114c27f8da51ad243ac0c18414908f0e4c47148119b5a3a843ec4013879e004a24ac39509291ff616580128fd717ac333c3950a33193c28c86250c46459224ec49d15f518a64ab8963071e25322ffc953128d176e85886230c5e43a22d5c1db283915860128ab483bf15840ef42ab8d0a1a0c839803508da0aac0bc87ea8b3319ec412453589da25f2291c67d263d109e0c88426860f0a2c18343dd80fe33aa1cec3bb07390aeea3583dd0a4622ac15d92a1052616648e481b50a6e007c03d91a70d424e02291c3dd0d860d0c08a81b3036a06fc8e492a10d0606f41b981b908c206b468994610a460d1468280c7257609b400a94470bee4244a9091a709d2166c8cc452387ba04540d981b923924a840d68d1328c206fc0de81b50cc6172429180c7053a14d495d826f04da1a840c180ab139a319c92a84a12a1914d60de81b503661a0c2fb95212071148e00a8846861b08b4186449d8bd62b2222cd30d135510ce3f785da87bb06cc22c83dd0866123c5d88a1a891f17ac5fc445987ba045463c43dd886604543a0880f0fb606f41ee92bb093a1164a8f848e893b4aec62b951f17d1116659f8e8d13fd0f76a358115257606f43a0880f0fb6) (q (ReplayFast.packedGroup 6 0x4c6414a8369285a0264284919f1aba43da1b4c099126242d45304331813214242f9865906621904012801b12624974530854b070a1a1c1b44641866202642f9865924ba113c2a5914717a10cc614a8a6d14c219041f6925d052a14249368cad0e020cc2320c29514c217cc012801b070a530c0e180c1245a14821b4d22d22650cc68cf942c852b0264284833106d207d40f98a6124ba10b40da81b9035a441406391bb047619040c48295004a0e1491642958a120264198836903ea07cc14a8a6124ba10b40d69105237606e4063823b0c8206242bb865900524a5c4154641928e24c4a44446d8d0e4d5c88143698a1249342f98659197e190c320864511390a5619880990a1217cc6f7923720720a5400b908120620da468f43318102298214ac5090cb217cc0d68295237632fc882843508d90a5604c9237207207d46f785090cb217cc12d8331018a0a5c14a8bd10de20dbc5b243318cb20cc46e693171a3d28ce0f0922a8a4f1a64047946686b7149c08291e90ec21d8c8db878306b628ca293c5090132149c0c44a4d864e02645d587830ec61d2c8f49365251d29163298d189413113492e49e1889a028216dc2db276a1da42b889d78f62513a4aed3f5203d253e32a867d0c2618cc86949138ec647e497d48a78caa452244ec6590b061a4c3264493821a48bc249483b8c3601ba34ac0df113911e6362854f0d2a485c23c92e8906f3efc7f9821b1ce511e6954908908f23324255482f93c22b2c0f38a548adf0ddc1fd856f1872021a081c6470c92040a3fdc65116f51eee4898eea8f0334ec83345998222356411cc23927f112fe4e68a18847308e457e9431145508e65048afd150d052632c86830d861bc2090c1a91bc9046611c8bbb036608e45dd8149177a2aec25f8b1b059204640f0874d24b61dac40c866910d22ea479f84bd2505046625f8b1b047205245de812116aa2aec1858bbb114e04543c0859902324ccc79f866d245620623c0c11505921d3492d876b1032438c33488691e7d1666522926f157512fe0a48bbd061608e45dd88a7097e0454a3194c102de1eea25fc149177a0c2c32c9461059a12fc45886c10be6051468a44bf82922ef4a3081cf28c605bc166830b0d06229c20081f50211100632c8400824305245de830b04722eec32c86830d861bc409081e11576229c0da894f08e62c6c3a6876b103219b425e84bf24ea2ea2239c2cd0c11052611c8bbb029216645aa8abb04722eec3a0880f0ec647c432786590f0207843a68b1b0d0e11cc5c287fb17fa178c87f83d317391fee5d48473170a16645aa8abb04722eec3a0880f0ec61e040f0874d16362edc41787fb173920be2f38741101e1fbc8fc850d07a236ec8de8d51064a18c40ae882f063d1fee55d81e10e9a0f4c58d44738b322d5455d823917761d0440787630f0207843a68b1b0cb214242f8858b1752042423980991a662e4a3c0c23917761d0440a87cb0cba1a943c085510ab22ecc923858e8f0308e45dd8665a37e04522ccc23917761d0440c878b114e16643328325064e2c6c1669271063a05bc3c081150f7753542f88d3b0b051e061938b1b064a0b3418e816f06361a1c32c88a7039e43e40fa84008ccb08e441d8bba8b3308e40a48bba8b231a3c9f8879a847351ac5c98599175219945aa84f10b2208e45d7865120d24abc41246658b322ea427887810cca253c11c8baf0cae41a43638abb061e4abc086913b16351e068738b850b322ea45aa84f304722ebc2f585910ca241a44124665957608e45d789d705fe16645d49069093619d45c985a909e24abc3be45998cae1b142cc8239175e0c3c33247478a061a14671851d080e153a2ccc5990ccb49dc58d45998e8e439c5aa8239175e2e142f585030b222ef465a87ed0b7619442cc4591864a08e45d7859116360b34332894f1576275c0f587811726043416e87670fbe1eec18d8bb7045625746868b85079e29823ddd0e704722ebc55d89d703d619944a787811726043416e87670c722d5490d8a45157208ac938816b02de48323c0c239175e2aec4eb81eb2846154411c8baf20d24abc65a869b09d253a43384665859a0bfc6b045918e8e2ef419390e716a908e611c8325149a253c5598747177a358418082cd16aa0c9c58d42398e8e2ef4526894f156616449f1830128ee2d544eb8bb31a86198486c8831106e1d8c3c592f1148a08e455d8bad20ba344408291e916351646526894f156619945aa85910ff62c6a2c8c747177a16443c08baa8b2329344a78ab30e8e2ef43dd8abd0cea51dc10185a9176616445db4d438a161d1c5de869b0d8a2ea428691c7173919963328a4d95761d1c5de8a4d1636415c5d490e716aa4194192835d0f02412c6a185591766491c8705065a0ae2ea45268b1b059a1d1c5de946b172604342588ed7257a2e7282bcab325cd293655992e705922acc32b90691752415c5aa86c720ca2e4c08684f1149a434c5ce85e32471419682b906516a9415e3a3905717792ace3a38bbd15760bf417f8b55129e2acc58d9057864e51ac1648b93021a4ae2559cab30ab20bfc4a78abb20ae350c5d45057a4f62aca753c1e727992ace55d8ab305fa2d544eb8a4503ce0bfc4a790f90f061d8c16e8105021a35c45c94ab38be62ecc3a38abb0caa2ef432b8ab317521b1493b93151636) (ReplayFast.packedGroup 6 0x93c7b482fd1f71078e71a81390dce39ec53c80931de601240f18f6d094e48b20f1cef301e63db206bcebb01ae010c0208f691de6078c7db856707fe00e41208791073e122c7d9427f8272013a120c6f3142d078e09c800d079201ba06bc13901ad065638d8146824f10942118fb921723ed206bc00d00cd02d61ff8738809f01bc006c04f0019024e0a08fb28113035c7d9404f81ce3ec47d6804f01be38d49f086e322ba12a479080890eaa3eac7a192890125022604483bd017202d405b8d051d763a14371915d024e3c843aa8f43062e28540dc852d26f5049e175808881af0504049c1771de50226958800c809f037c71a84a91ed900360738fb11f6a003429e8fb2801b039c7d88fb50846013c0938faf06fe065475d80d701b638d47d0827f04f202247dc8f9d0f4a45dc373809318223eb453c800c832b3ed40738fb10846065437c87990112078a0cacfb5009e0dbc0938faf01ce3ec421181e306fe0ef413f80891f721e948bb86e707de39ec152822e824f039c7d88423024e1e943d186e70f2248648d0819503c703947d0419581ce3ec413e827f04f23eac0ca8ebb142e3eb20cacf9d01ce3ec406b8e35032a3edc65c8f6904c242ea0cac3bd01ce3ec42d48fad00660fc4006837708ba0e6c1108ed0824f0ef40738fb10192111c1fb8ebb01b652bc7d0404f809e036475d4089877a039ca578fb0809f039c7d88fb508460ef4064807301123c840278195024d02260738fb11f6a108c1de80c9017202dc05980df03c638d47d0804d005a02247d7837f068a208c7a182411216017a120ce35005a0ef40738fb1019202cc53c83dd1d0a1b948d08241010d0f7607d8d651ace129c7d98ccd02823bca1a2c3bd01ce3ec406487a1088e09061ff8fac811338d4016804d1f4201cc0738fb108460ef406480b707ee022422392290496093c3d08a791f3a208c04d82411e860c647d541278faa049c3d084c5088e0fbc1fb8344877b039c7d88fb3077e0dbe06f8e34868b42dc7d742fd98223e7214acd091a0e1a8a119c6570d7e2e6a0afd3fd259d02be50280af049604240af80af18da532411986d327ad0a169e9881884ab0b340b9927106420c94115825482bf0ef414a815f03660d14057824b02121a2c34682fd050a280c32e89b3261a263c4fc89e685fb0a540af81b3068a02bc125810906de1d04407876305fa281214ac29528d2156427493d50cb20d1428880af04960f7488783e307c22884219d34b29d90f8e057824b221e15642f8865909d214443cb8a2087bb0a542ac91be86e719643784345852a4f5427486c3068a14c429981b5234e2b8a14ac29527ad0dbe60d8c1913ed0bf6057868d17622d4c5214295852a057c5438c1914090a56057824b021253240a48bc302be02bc14a8c5d0b621d04407876316a6281214ac1491786533c057815f0d1a13c48918c1f0e8208cc407822d0aae10ca0afca0502be33f49ea86850cb21b1c37883bc82bf2a1c9ea84e90d0a057c6d48cfc82bf33f405781ed04960424a6482c9046608b40af8325145d057e0af82a305fa08da142c9c509e227020afc2c9015e07b40af87028467308c2788c62815f254411980af07ba0ef48f082950db60a12119d1e1077a0f7427483d304664a844c0836b126108ce1ee83d3077a47842fa829512a213a428882330d2e0dbc1b591bb249a24c498281cf03fa254c1b98c0b299e4fd46fa43738c7651621b7c0990bea06b41b78d2b22090dbe5a3837284670f741e98685077a47842fa923906de08cc32386492916074c4c38371237508ce1de8d2b09d20f748f083bd0bea48e41b7851107a608cc14a895114c20f8c9878a21220a254c8dd930528b2302ca67895c94c30ef453091e085630ac467b80a094872cf45964981836a469c2df4951a3c20ef41ee8ef927a90f761ee83bc926b1d741d3895091df06241158d1a87bb0f7449a8cfb11dd24d6477893523c11b6e34686da926b2d54278868d15b22ec49eb48ef87ba47845aa8b3711de2ad44c089351682290c56d4935926a2caa4c0cc65015e53045598adb059252146d74935956a13a45268ada91df0f748f088ef130231b2244ccb7239a12244f448ef96aa2cdc92b88ef03c249349ea92711a56431236dc93517621b6a477c68d0abe23bca60893491df1a342af8abf15ee2b444778b06930347845aa868d13022a845d889c493030f748f08b5501322cdc274868d130224d42af81e1166526061ee91e113021a0c5aa8b370d1a11dc53f942d03c22afc3ae892a94ff28cc2af81e10f1e493458d828d019a1eda4c0cb37210a2d546098a7f101e1d8c4c08a3315ed26063468489090e47a48ef898094ff19b49d78a7f074e2bba519c2c90cda496c519881896ab0cc45434b37836633f2599c78f163608ac0828b7503124ddc3c14b1ba49a0a8c88c4a43988a02bc6bb9271020a0c941ae87830ec60b740f58a4295672ccc2788b4087bb47849ea86850cae13a41de833122ae144455981731aee0b34a16832111c64b3428d83dd19992ace1de915715652bf62b681e128592aee0f981f523e92ae689281c2956713a463694c9156613c46358a4d15e52ace56c8a4d18552a1e60b84f118ad08ce4988293046524c69268b3723751e5e04b841a8c87044415f8f808c830e943cb89cc86d347fc8dd43318662)))) (q (q (ReplayFast.packedGroup 6 0x68407d8d4d07420e8c9b486990d8e19d432c91db05c623ac69d83e9011a070a017c02f0ce200dc1d0867526d2495c027813521be467c084404fa6d242549e38108805f00bc01b86710d361a64363936923b652a42be8647212a15743038deb0a3500ee6248c630a1a321a01bc67505fe00bc33886c7006e010c65683cc806f19d401783a31b364ba49b4803b006e413c1988b9525f23264a0c40378ce200bc01d86990d220e84251857d0c9219646f184a926d21a6c97480371066417c8a28aba807719c4348802f0cb200e66f181f6806f02ec0d28103005100be6198670801b3eb47d9804f075e00e4779803b1c6a00bc0068faf006e35946b38377091609047d8842f078a3edc1ce8f6900aa1b9474280611d7627f465e82c50bfa104202ac0391de63ecc2458037007638d40068faf06ee013c01783af0ef219cc1cc83fb1d7605e402a8998809f0a0c01dcfb3009e3ec40068faf00723bcc01b8fad00760ddc1d883f109160e643c9877b016a0f240948fb6816b00e47798fad001a3ebc0278fb107e23ecc24583b1016a3f745c040b5807235c2027c04f036e1cda027c3c7009d026e18c8be680ab03bc7a1400f898a0fb2006cfad001e026c7a180551f6a00e477980ef001a3aec7d9803713321c1c8ae8c910daa3c82007c0551f6a003475d83cf001e38f47d84055801a3aec067809900723bcc7d9800d1d76033c7d6848b0076102c7d883b107de026c7a180ef006e26643878795073e15940888039001a3aec06792851f5a3bcc04d8f4301de0fbc2058fb1081e35946b393350a9202bc01b8fb313320fcc37493e11c6a00ec1d8848b0e1e1e541cc8379073e1c1c02a850b079e358c7b485690ace3edc0e483c902c602d40c68f20819f3eb426b843700723bcc04d8f4301de003475d8fb3006e35946b389990e0e01540c3914d070e13140b1818d031e3c845478faa813700340bc8eba801f38d4069809a801b0f3c00680cf1f6a38d47d9800f0c0a3d0a007c0cb00723bcc0898fac801b003c1e3800c825306cc26140b5829a013a006cd671aca003405a8409086a152c23140cf9c6a032c04d40b5886a117a04dcfb31f5e00e47798e35005e00dc04d873d1f61026e7d98e35001a10b404d846100723bcc017803707de102c75d8fad07720a2a04dce350a763ecc01c8ef3005e00dc7d683b909161302044c3ef274d003e7d88fad001e0ec47d9400f9f623eb401b80391de63ecc50b86f30e16033c2458999001e02d201cc0891f5a00e406581531c6900e601c8fb2810f10bc8fb4039801a021c7908177025200e404d803707720a2c65083ef1f5e1bfc85b4129825238d2043c039006e062c37a808707de0fec7d790b7098a05dc7a1818d0255062e01b90ab04ed026e01b8279075e06447d6825f01360fbc2058ebb0072062c145ce850196327204dc1910136097e7d9819104f20f1c7d78e351f5a00dc650808883233eb412f82a51f6a3ecc7d8828b1e42108c29e803703221d5438c87b50a2a131426590b51f5d0a2e0068129051638d2152c15309523c847d880371c6a4f84371915d04ed0a2e01b8183194a3aea13cc27905073eb47d98e3504ff0ee408c4279801a288a13bc75504bf05dc7a14241a7c20fc41bb92410dc9062e1e38e348137003421684608113060c75d403781363ec401b8089012710bc9a540899ace026c7d882411c6a3ecc0a08ef30272359493a81770dfe151c7da854d1e86024c75d802d01964dd47d6856f1f5e101c1f34037848238d47d981411de605dc01b8fa1048238d47b6819b01363ec40c58451001a02246f28f9d04f2151c7da853b1f66050477980931d76032c02681391e861bfc2138faf0b6e53da044c09b1f62062c2a38fb508a614ec01b8fa1048238d40498ebb019601347d58aab04fa02220c5c00d0272026c7d880931d76090471a8f6d03363ecc0a08ef3006e3e8407981c302ee0d647a1825f1f561ca42178f9d2926435c5898fb9209e3da453c818a84bf090471a8fb302823bcc00681391eda066c0bb8f43030a070c0498ebb005a032c04d8fb1067e0d0c8b791351f5e41cc7da856f1f5900de1208e351eda066c04d8fb1001a00dc2298451242a323404d8fb10a8e3ed429d82411c6a024c75d80cb009a3eac555828301130224a8390b71e86109c7d74037848238d47b68fb302823bcc079819b01263aec065809b1f6204e40068cd902ee3eac7a1842f242a524c7ce8b13006e413c7b4424181363ec41e3827e8127145c049409b813604e4055809b0127024c0c18ef28127024c71a409b81363eb20f1c059023105d61e08118824f169c5c140d7819e5204043409b8272003404d83af076a01bc71a409b9d760ffc22080d703c6026c64682408137049c71a804d07fe04e464682770496337c37c87990ffe14ec42182b906e2092c66f86ef1f56049c6b28d67035a441404d82830516097c7dc86a31b8a42e421c817b1de63ed47d781751e85026e7d580cf00e600343ea809b0326063c7da8f211e8610dc07d8a5b05e20b346cf4277991a3eac0938e35009a033c039800d142e1bbc3c682c124b209dc14682930faa026c7ce8fb90326063c7da91ab1e423d0c7d780fb1d5d09067d5807d00fe0204a558f431f3a1054184888683c7035c71a8fa11d76078c1ff86f30f4a08bc8cd8e890496) (q (ReplayFast.packedGroup 6 0x2b2427a81c994961e6c4348b0e832351ac56c819112ce12dc76489328323061c0d08190836308ec19c831e83430cc41eb4191836619b440787ef0e962a94583867d09f6061ca358ad906620534514822d03220f3c2ef86250c66112c18989a115e50646583867d28d633bc6718b0f015e45820c3cafb1b6e064408c83a716024ebc57d818715e636dc0c88119074e2c042a9865f28d62b6443e880f102a1f6c3e583831592140435d8b0f137a163a0c8d46b15b212cc336880f0fb64744583418b864e2a920c3d46b15b213c425781b3160e4bb450e4163960e06cc845414d960e4bb419894408297319c4dc412b88d2134a094c509013223bc3c7410381a23764018882881f714049b640e188920382077c1e12779034e0fa8400819f0c9c3f940899b5a1f8c3b582d70c5e1baa033c4f50ccd018648f892f03ce243202dc111057e016c8658a85140e2bec0f380ce80b7018402d8c4100ce28a49fd855e80cf016c03080671882044415f8089155a319c067cd4f074e34c2044c05b00c24c32033c459137101860d9805b952e0afc15681110472353c7bc830300c223446df8d49129245e40f28a1900ce016c0d88c8b065a2d3c24d825529a5019e50c90592836465411583251b822d3a030cc77152e2c345be8a190dda1e0c3b7405b893602ba02ac6eb12f9013ea368c62807328045b78c6514fa2d043698af48023013c01f8039005e19641d78b650296003402a80cf002206cc9b9808901a626ec0338ec11bf60f5402d914b00521b8c015804900c235c4001810d13d9034e008804f001a00bc1d381b318fe162401c89fd043e397c1d187088113013c5b2803f00aa00449b9919f039e091c85d92d280cf013c5b2803f00aa00e41d3801126e6467c0d9802f135a003463f858900ce390472f83a3049e1c2472440678022013c006802f074e06cc63f858916ca00fc02a9373233e0ebc0338fd507461c243088fc70b7e0ab202dc1d101110046067804f001a00e41d78e5d00b6004476c80671fa5033e01c814b009e00fc02a8b650cb2011c69d93c7221e07dc57c8089a65e074a008c05b00723974027803f001a15941d78d451db240140168e7b0486493c37186e51fce403c8a5877904f6081400880890735016e02d8039029600fc32c80cf094e074a067c055074e00fc06781f5208e4f1a067c04f074e401401c89fd007e07dc15f924900921c246b88f0b203e4a84a2d848b202d016e027803913fa4a1c17b93c705790156027800d007201f403f807100f602044688ed91cba3f4c8078f5901960a0402d80551e66407c0c680f10851019e46f8e7a80b704cc01c804f001a01fc4688fd30502397403d8ed9019601f47ac8081201e0144017805511fa4afc254883d202e406c25e842680ab02fc05e83a70c29013e1d3803f0072052c88680bd039a030457891292222449c32c804f0afa1a642f982370d6e317c02a8977079a12ac3bf8cac80ab0bb4253864c809f00fc01c910d017a07348889129224e00bc1d78649208e3584023804903ea35c402781b318522c344c98a97021a000c77d824f1e01013e76c8e5d1e1646c43fc8141202d00fea178115005e28641d3803f285e045401c802f009e01542748cb506a1013e32c868508ee013c0338611074a4a7c02d406788ee1a1429680d3057e019c067935e81a72734401805a809f17e44b28a750a5a1a6435e857f009e15745d689cc80ab00fca178115005e034c2fc896500aa00bca17811501a625942fc803f0072273407786b705ca0d0c1568e491fce08947bc40ef805e50bc08a8965293600fc851869b0d8632d41568aaf0d1e1e2c1af8b7c81a700e406989cd05de016a069d42f022a00bc01f8039057e492438483a5170e4a843508cb51b0e320a02dc05b01a63a0c1108f9a81a7089c1118e30819f1b0c14e83432409016e7fd8e53044a3e0a02ad2a1057d013e15f8b8717420d84546403f805e50bc08a803f007237bca1f85f30c9215648ea804f00b609bc06d8a19151a019c2fc896500aa0b0c181829114ad019e54683a50c821844149836d2a01016e12e84be809f17cc6f7943f0ab2475408a951304e64e041468a19009e17e44b2805b0d8647fa02dc34d0d6d013e54683a50c8218441b69402807f01fc03d803f0be609ca01fc8d100f601fc897805b10d500e6027802f00720c0c0ac804e8073013c17d80390b0a1a8465a942f246600fc01781152a2e31fc2c0855d0c92013c85180df00ce326400b8aaf06c6033c18d8b4b037a44cc057925512ca207c54d904b0cc21aac2859190819f25bc123408d9c0a1eec52a404f807250bc08a802f011a16042c295172466157434c8af1253a2eb411b86b7009d023601c942f022a00bc2c09233011a503450c408d857e0d9404f4055868e4d7a01cd08f00aa3a8c1d380430cb2023469d8039278e36c40fb81d303a210f430a829f29c102360218ea3003e01fc8b585f322be4f2c17d93fe80730f1c32c802f00860e9c02a87811a764f1c2be86930d3200e43508cb507421a643508693008600a46f1854f015e2abc0f081d308ee31340468c83016b515432f9390811b02bc557945518fe06cc3ad880f0e8202bc5828aef1af900e601c86b480ab3a8c33c8b64809f25941568fe8806f38ec8758e7c805f00dc338869b005e11dc26f8eb91a5e) (ReplayFast.packedGroup 6 0x3ba095c503134d0476030919481df03bc0e081251392019c08e939b025604144dc834d28c24b949ac822b0bf2253c50941c180ce04749cd812b020a26e450c81b326b2176a077c11d143603bca7e8a070cf6019c09289c92736277c09581051372195442982cd21a61d6440f87770c6a1f7c82587b106de27ac509947f0676283a077c067024a2724084811d024a272450993490be6286c33d8067273604ac08289b90caa434c8b08759103e1b441638a190fbe412c864947f05ba03bc507412580ce04749cd812b020a26e434082c926b2434a08ec9b9024a2724095810523d21d8c3c1811d1432070436386bf139e2eac50d41c1824a047450c93e3024a047450c8657137204ac08289c905921a04033890f03822c4c4f580af1d9e27d4342906d2086434a0e0c06713fe12c458989ea823b272409581051372019c4ff92f7036627ac8d2811d097a243a092c12b020a26e403389ff0d0e03ac0928b9b1676195c4f580af27722862092c0670382049450c8233143626e4075812b020a27fc1668b1313d602bc18091cb1dae0bf44fa832508ee26bc6aa4301825604144dc806713fe12c4256890f023204cc17f811b1bee19d44c1896321e2281c2d4910d13e22fbc4d542fd859a04ac08289b900ce27fc938831d13ea0574275850d1b0a244c3e741259372273c095810500ce27fc33192f713d604744878303097a34e419282cd0366049419941c180ce03ac34385091b521b0c50c8a1b038227ac0578f391a96203c3d591f90601070603380eb0d0e14246d48a19025627fc08e890f097a0f4c08489f503824972095c12b0a0e1284095c067015e26e417e8a1913d60e744e78f390caa06cc336880f103247c43d591f90f160e7c98e89f50cfe1b449ac812b02110e7e50c81b30cda203c3b189b91392229c3a681e1073e0454a7e439f937228640d989c9139e28cc821439d93720bf450c806713d602bc61881b5121d0c0603383d3277e04244fa815d142604ac5d289de85fb0e7c18082fd073e1b1c1ce8a1b0cae019c05789eb137227fc487810d096200bc33886df140e340c2d48a0f0aa6444c4f889df20da26aa1cfc9b9139e0e7450d89eb00ce27fc1cf890f021a12c476b90d113ea2b844e4439f85fa0e7c50785c523b50e7e17e839f005e281a1cfc9b9073a286c33d806705fa02bc4f589ff077a0e7c4d58bf3188227941d286ea877b15944dc806713fe277ca7e8add0d4e0e962d491db121d0e7e4dc89cf10a6142404c8a4d031227240b581c92376317c8ff439d93d626e403389ff0d7e439c4e7927d104e243a17ec2fd104e286c17e806713fe27ac08c84ad073a27d4264850d02ba311c4ef94390a12442c0c4439d8232019c27e93e328720bfc34c910b0e6e404420e94b685fb243c17e89eb1372019c4ff86bf24fa273c429927885fb019c4ff89eb023212b44dc890f021a286c76b89f5015e19ec32b89b9261e0e7436392390bc60bf21cec9b900ce273c0e190d101b235cc4e4439b89de2f6a081c22102050e1e284879686f31a14236436f89ea12521b6c55914b90d8e2768f5286a306349f24347829a2c321a2c1a31429080645780ae833305e48a386870d0a367c00b864504020bcc84886fd004a2f4406280b9033200d44bc8715220e1c4a19cd07529c90c36325916685e318ec4ed410182021caa033c06705e249d44f581b7121e06f44e7834714360c340d98da313ea1fb484289c8861b04344dc4067837a273c93a89eb00ce26ac19c89b9068a286436282ff121e04341a38a1b14260d444e482c923d20c9c186876086a30a9ca138a06868f214c3984345837a198c0db8302867326e493a89eb13be019ca7d833914320bfc4878a3b13be53ec4d58853068a1cc450d4345821a13d433d894d148a281c1c7833f805e046219cc4f50366292c50d91fd10d24c843cd4067a4ea27ac2818339143206cc0338659066217cc37d89df143613d49ac8a4a80cf0ce450c81b324ea27ac503833f13be53f4033433f867228640d992751372281c0de8a1913d6284c33e94c50aaa44e457e8489090e27a219cd27513d6140c0de89cf0cae1b1417f890f1372284c0868339140e4d9c19f89df171a455c4e48a4d14350cfe08684f5072a291219cc67d0a060cc42f987a9269247742dd913b13910c4e1c7811885fb19543ad880f057a439c50c42f1a5ce2862176c4770cae1b1427b87471d150bae3278590858b179461742c1806226948cc42bd83661d0215cc7ab23f204aa152c5e722f90a7e35f82988527474c50d428b9dfe243a141d2d727e50a060f582a90dda1cfa13ccc8b064e2df213bc30326a509ce4928a2b021a299212fd1e51ca1095635f9417069a0b348b3402f8b8e00ba127d3870b364b2a123c8d510f222cc44884ef23290906330923e847339047e382211ee508de7f48f8f0442397a116c5ef0da1081611f8c5e83cb22d45058a8903ce2bfa030c90700c1072611d8a08830f06cc334414d960e51ac0c3896703662b640c88ae709da19fc327866d101e05343ad4187830e05360a69054830f0644573946b15b213b40c381c90be6079458781b30cba3bc20f2c1870cb222c20e4c1b328d62b640c88ae709da19fca2081c883230794583867d032216bc0d9946b15b22b2427a896725e50796583867d032216bc0d9946b15b2))) (q (ReplayFast.packedGroup 6 0x13bc45f4067a6d216a4538885100e601dc03384f528d6230c42f88a5072215ca033c8b70d8a195c478830f10ce225403a807721aa079c0334409821a0b3c42d888506e601cc03b810d0ea60b3c447437b94e221ec42886c510be0c3445484ef117e4e9c96f4379a6fe0de2195c65714e241b442888cb09ea22da186c373118a230c03980771b021d3c67a42cf8ee24b6a159d0e712010a6633c8c5a84ef198c0d9930d068d091e901826e84073cc472b813f202108068da8274832300a4a519448831f172c33a4185859e0b4439d412d8d4207f49e4412786aa3e9a08bcc411509027e09a82d1004609dc7b3408da8822c1a025d2f30c5e064201fc2171f2500e682680391a2e139c02583250686223498c8201117200fc451887f11322d5c2f9839c809700e405e804b28d2487c936404ba09a00e42738d17120600fe45c83a704022234468811503c21e6c32f8246807302d4a8b80390d860d0c9508fff053a00fc17d8abc807f00e492a80b50686545c3618fff19d235bc138803f254206fc38486830cb2027c350858326c606140a4817b266a32249d9808d0095027e01c83430d864a8405a95171ffe0a7418685bf24aa33a46e189611ade09c401f81bf0e124724285904d0d06196465a8aaf02921a8c08a945518d215d41d08a59272e0d1c57c81fb058e0b8c84d80af21a646b408289930812244201cc0b52a2e045c01c809f0b061a646b781271ffd027e05a9517022e413418180390d06196432382f1013e04dc9f58127816e070a01cc117016a545c8268325069a00e42f9900b17ce0dea01cc03f0b520c0c01c8b13015e049c0969273056504b64e9804f112e360a01cc2bf022a00e415681271ef213cc417412796960afc1568d8f031d045e05a95170266049c09686990b062ca408b9094825b02d4a8b81270d720a6408bc50b016a545c093812d0eba258401f904d074242d41e284a3082e045c55782030b0622742f185f1058e1a3c08a876b068e0b5c07781e7152d080e3ae8961007e16a4099904d0aa219241958a570d36080c94d811528aa31fc15687590eb61f2c3c185930c4e0d7c5b5412d825a17cc3248bef14ad049e09983a3016a545c826834d06a60d5430a81270742117c84a95052549117e3ae90b5069a258419286590d66128c86d811708be17cc805837a822f045c99e445f882e2abc0c781150be252420c7d47b055a117c82289d0824f02d41e2803e816b063c32c868303a6129c0c781cd016a0d0c167904d06a60bd4093830288db19b440788170ec61f4c2a083d787ae2bca0c7d04d28d62abc05780b506860d541a9834d064a0784236818f08ea258424a849903ea0c0c00894550b52170c159845e89331a0c32c8a59210d125650491a288eb1a0c32c84770a5a2a3c255446d816a0d4c093c3a3035502d63418659016a191c32485590ab6049c65a8d710d36333409a832a824f049c05a85590c9241340c786c3239212a4195418f83c2063c1a38109015e11b423a8487971e30c44e94475815e46544558d7c88db02bc5a58c2928f6465459f86d91279063e2ac855d03ea0c0c8234127816a15dc2ad85590aba19240998a571bb644345788ea30d6e0f3434d93b30a1e011c87b81f6816b11d400c8043009235c405a86c32542472492a8bc10a1641340f08659074e2bc41869397058e063c1a38127132630a474a8c4e831f0b1c05781b30b4e19b440788170ec61f4c16b854115e502d60248d7103ea0064341865914b2078482683af074e063c0d980b5060611b42d3848688db1a0c61b89b715e21af205ac3af209a1a0c32c8a5903ea01246b883a7031e06cc3ae813308da125417c82cd016911b65948d9e816b02bc0fa81e112c2535405a945508da4bca24ac01915e212620c7c2bf0092010c0238019055a12543ae818f14ae44348948af10182481c24cc6b70d36146a0c7c1330272192c1668d5703f630a40c78e4f1d9a3cbc4108f54831f1264781848b031d12660018ee31dce2084703418f9e9e392c7658f2b031e44b4742449586063f8c7ef8f011c92122c0a0896a890f19b44078763058e121a23ad04d074211d2244c2d7068d064616b8190890f0b5c0a64271837e1b0c3418659220a17cc99a827088eb1a0c32c8a5915f200a432681cd186e0be425291c885a70b4c084445f855a117a236c2eb1589117e3ac90450c722c5c5204273a9ea428c198947a811b06d487381090156423c0a9902908ea0aec0468273024e30ea22ec1cd232d11664c485ad1309112e8278bfb06624b32223c1eb03ce293a21ec1eb13090efe1df8118885b01bc03680b9291d0b6e27a81eb0bd60e5416d44298f5e1c42213d2cd209d108e0f593dc882f13a424c80ae8823431488d440f881e3854727440fa516384a204c40b082e102409e8e1088173bb4701822104363ba2204c4171c29101e7be8fa3043252ca1fdc9cd01dd0fde3e7854487e744949d143f19d224b421f3c39309250f8e347883907bb1dac65543d98c5e2b721ebc74d167d0f562f3867d09de0f442ee8de11a4d0f1e154805904521b743b743c1815e1d621ded4bb07d10e96198811482bf057c978433583d60b7419a89d70ed10e7e1998932873b19541ec91950d1e0a8c0f0877518e609ba19dc5c125850cce0f580ee860317948b042fd897612d460741c194f2) (q (ReplayFast.packedGroup 6 0x7d467f8d1e82db0e94004412f80e601dc2f480a704ad049644a880f0e964b6c0a6800881eb342c44540eb80ea01e44398d0b10e9029e0f380ee81470aa4077409d9a16232a04dc6511fd5018e27b936c80af01d403b88951af22282004c9010566018c004810900ad024617e811880cf0434607405780ae002403a809100ce216c4ea88568123002442e888300ea01dc048406780ae019c44a409190de43540f3884880cf0c9c03a807706221d2c3c18c4b0249015e02b800910da226c03a807711022d7c42a405780121afc02b94bb00ce02449c290fd055e0d546828df88123024402b90e521690246033800900ae026c6fc94bb00e206a429694bd01224b6204dc6bf055d019e35f8009055e015ca5d80670136136c0d28946813752ec35f8657270a068c91c894680cf015c03386a110a202bc04d84db03f603d4250409ba9761a0c32b807100e601dc9c2945321fa068c26e894702e23b0416f9211077a34f41c4861480af002435f807500f201dc02b82af1e95015e004805700cf1afc3418657030205f43518851094202ba02bc6bf00f201cc03b82af1d89002603c807300ee019c0b6809b01d605ec7628bcf00124e1487e8ddd17fd002602b806702f62f3c039807900ee3b1404d80091db62c44658400980f205ec0398067013a3b7c0cf816d01362f3c6f58ea501d63b746728009014e028c05280750d5251ac47088bd119e11a409788c10e2d027602b816d0136019c0bd8bcf00f201cc8308edb00f201cc5e78deb1d4a01dc762884d013a029c03c80730b0e16940eb8ebc833f019c03c807302f6026c8ab80771d8a3adc1678eda80af05b404d806702f62f3c03c807300ee3b1406280c300ad05ee04d816d02f6031406194bb08720d5c0cf823282f7026c0b6806702f637e414b8369216d0a5e06089468467019c6fc807300ee336c075809b02da195ca298233108a0d148dd8b62846701cc033807701d6514c04d82cf1d8505ee075809b02da1884a29817b1a82067e17680eb28a6026c0b6806700ea01e40398eb11d6a3ab4354946b052d05ee04d816d26ad03ae0cf816d0136019c0758d2100f201cc03b8ec5179e3254011843b0a721afc8f740eba2ae17d429c84370862106204dc06702da05ec119809b06fe43da04dc0eb00e201e4039807708323b145e7823d047605ac04d918513c23b6c76f907706d905ee033807900e605ec19582ff1da505ee0b690b700ce1a1c0bd8a6d00ce01cc03c8bcf00ee3b1418c8edb02d605b41bc417b979e195c35f946b015e21440bd86a286f301cc03c80771d8a49a429c8edf06db464c76e432ba16e05b6033807100ea01cc03b816d02e635cc5e78eab047a08ec1b68b9506f229b4a35807102e62f3c03a807700e63aac11d836d015e01c46b98173179e01d403b80731d5608f411d8b9506f221449ba88e906550de60d5811b07ca42921b6c4fd01d608cc1f081ab28d60cac0cf8cf721de388a195c4fd02e635cc38084e1209e192c13a90c5063905b6a3580af02da23ec198807900ee4c1a167c2cf114105b632b946b015e05b435f8851247105b6033807500e601dc450816d1d563adc1678eac82db2284033807900e601dc0b693a71d8a350476d82cf920a0c9c44a40678cae01d403c8077013205e403386bf06560db427e923904ca214443d8f4b015e3654a5d8f4d1af63d2408283fd059e22121b6c32b00ce1afc0bc8ce1013201d403c807706da0de46698265297a3d2a1bcc0af00ea01dc1bd8379115a222c549887486f301d403c867f06f2342a1bdc07500ee22a44448a9310e50de632887c106f2510c43843798f861dd43e0865125b6510c442436d8656019c35f817919c2026403a807906da223c47288d310ee4b8c96d88510ee6334c3e08d0b11850db6195806702f2026480586bf00ea01e403b94bd23de3d2a195c06702f2518a14bc89b11c2233c68587c30eea4b6c440406782f2019c03a807911ce241446d832b1aa21efc3e087df106a0b3490d8321064a09849ed8ab706da23da033c1790132239c45088b7120a0a5c08c844300ce0c94193921b11290a5e0bc88e709fa2414450808f012a01c403a8077052e22546bc87730fa651ac697852b261e232c28580c715be20fc17f813312c50a5e0bc809909fa02540388b95032211f49d384e480cf13f41bc808f012a01d403c80771ec23d347ad829700ce200421b81a91c450de66ca9134865701d403c80771142241444a88db218635e2186c119074e23da033c4f300ea01e403980771142241447d88950bce35e4201879f0ee5018e03180670d8a51ac19542eda6ae4dfc64a406780f201cc03b86870d0a33840338cdb06f2339a033cce117a61a14343809922a2026c1248035018a4532031c07300ee018c67091d91285018e15985030d8a0bb4538885100c606dc2a7806702ee060c5e784d711d236949ba40678a061b142a78d71116e13d4277851d117d018e176806708ae11442a3830d1ad229c442882ed10f622dc27a850300e2151c031807506f6227c46789d511110c360bb8183179e0c343ee914c861b23dc03a807300ee3aac5e7872d258e3aa475a8589078a3aca176c87b00ce06dc1f786c50cae29c42f884ff05da0c3418788f0861b102441f42ed861a217a033c87b0d8a29c4428806706e60bb4a3588b709ea) (ReplayFast.packedGroup 6 0x3cfa0c3c1df030e21a40c3865f03664c2c33641d783ae077e0c3865f03661d0464081b30cda1d041d38c2b096604620ecc1f523c604520ebc869030d06965889234834702bc3a682dd021a06dc49d419f85d6188c31791ae830b12e46074001800248ea0c0c001060d05ee000913082e30004932416d800245c20a7d231167d00462e18010825f3f2c1094125872a07ac2f582db0c6618d42b892e106dd03fe35f86830cae0fc2052d0e716d2314457386bf13ea03fc53781e7024a25d40528a51078d04a632b868325ce32a4292881b26d20b9c127847881ff3144573812512ea03fc61f86bf0d0651ac601927d025630d2092c82718a103fe628946b11ba03fc27486bb015d03fe57380a528d6300c1c980ff186a450c4ba84b50666124a07fc0a501fe16e407740ff98a22b9ca358c03014a12b41c9856501fe28348958a6f22ae081a07fc3930c561a243f040b5a3522da2052cc51014a313c08c80b515ce115c621904d187e27d446e911f167243cc42c8206816b439c61a946b18062da435f8ae7211249f417f8974814b029408c80b515ce23740d9911f201230d462489f512ea00e425e891b187d02d605a8ae70d861a0c0a481b5187e25d44fa8277183230c45378ab1180502d659c80eb05762f5461a84f311ba2b9c0f09195016a081a075c8dd0e61029634180eb01fe2b9c59c8119014a0adc3608129025e30fc0928ae6825f04540f0812e82532f5410385ef025629ba052cb3915ce04a4103811503c20294097c74d0ed620640c3412997aa30d4279919503c2045461f8125976203ba07fc0eb01fe2b9c59c8b6911ba04a40d9946b180628cc2578731186903fe0758ae716720464a348c430366197c334880f0ec61d340f080ff007103ae0978125066204bc092830b11ba0b34a30823b01d504be0978129836604a2097c1250cb217c4561810882532b9c537930d187d049608c8125223e06cc61f8c3517aa2e9c5cc4125a23e00e2080c14f05f103fe36086590d06199408a86490ab62ee49a2823081eb04a43b68b7481d70ca450440a5856e00e204ec11529aa14143324079821a471203bc0770436089c7e140779f4a3fda03ac1ff209d01ce10091c080e312d408c40578b5a4ec2005c1050251002615c925d0f9e34d2000c8fb00020024a35800a801300240008d810fe247c415e87f50f82015c03a807902e249d44fd816c80af000400481b300ea01e447d8d810fe21fd48f887c1057a061c3368b13001605c44678d0b096e0adc7648840801701e403b80af2611000647d80010012002c3f891f1057a2412005c009024a0d64000800b11ee01d403c88f1120a0af4407874b23f2015c34382cd0ba211dc46d8d0b23ae232a005c07900ee1784482400191e2002c47b8001101e1fbc3a8807900ee23ec43d812f0aae219c2ef85e7066222da005c001101e002c47880a500e6518c34182cd0ba2119c8fc807500f201c428584d909aa236a038c683059a174403891f90e964b0408482d315da0272039c683001204941ac866301d617441818aab260a01ca075c12506b203ac2d58e930d8236aa075c009024a0d64331830300e701d4039807701d5029632c868300ea01cc03b834d06a602942e887b705be03ae76081791e8d02961a98355069a1564052847701d50296004812506b2198c03a80770cca3b1c8a083031e8d027603a8079119621ec68592db11b649c444a400b8002203c341800b059a0d3452b80a5013a14b41779360813b47e403a8079013a236a052c65b08de5362005c001101e1d2c07a849b0cb21564005807100e601dc07580af08ee14b44758851075615f42cd8a750d7a1a6c1aa835305be453c26f80c71d824e9c6ca90ee801747f488f927501d5000634180090366061c336865f11ee05c40058001059a0e9c05291d71e7d0296004811911ca4124425400b8cc6366449a40018012061c32f88f701fe00040ef800b014a00240d9807900ee42d41918fda814b00240c3865f00f201dc0c28deb216a3c9c4098f9e801700240c3865f11ee01d403c807701820d4c10881d9030100069828001001603041a981d8801737ac98282491d26008c5ff82f880034c1407f8009030e197c0808245216a092c0058001014a01d403c8bcf1e823d1412e820b1ea21cd410a81f0820300240c3865f11ee01d403c83530c1e1af485a8f45102612a478e40ff82f603fc0e79305180e45045f382610182076485a8bce81ff00240c3865f11ee06cc341807100f201dc07f8697030a0ea485a8fdb2082165c2cd804702022d9a0c2c07500f201dc0c0d0b51e9503fe00481870cbe23dc341807500f201cc03b916301fe34b47558f4b04d6443c1f640ff801206cc0c3865f11ee458c341807900ee40d407f802508f642d41d38d7f21523f6a0bdc1710012061c32f88f7036619b434186630d361a7c876914102f640d452c8507074e15645d1417b8d3e00240c3865f11ee1a0c038807500f201cc03b8eab1e96011c206818516c505c60388730824b05c40928009057a061c434890482e303bc092800911ce412484c830c82db238468588ce824b228440787ef024a4f6a07ac87725b6223a075d1f90e9601d403c80eb02da4b6c07a416da3f21d2c44492db01d50496092880f0ea21a1c32c8071059a370c19b887b11f604bc433823d02da))))) (q (q (q (ReplayFast.packedGroup 6 0x3a62a9822b0d3e1a742fd85e50bbe2c3c5fc83cf03da106c12e8a9881af31c42fd8c78800b196463781b304863564115865b009618446fa945b0d3e1a740c3880f0fb61fbc0b4863d1a1a2fac1e78005083500b632d804b036618446fa945b03f636240168c7d0cb231bc32d804b28b606cc0c3880f0fb618f45f585d3036617540c3880f0fb615b40f087ef13520a9c8c3402d8366362432d804b0cb200b42fd85d318f22c3c0c3880f0fb6015c077402d8cbe06cc6498659160e31c40c3880f0f56121406b80e9005a2fc46958c49108e0e8c08c40e983662c1c9868d8918be0a3c6ba8cc507b62d22016c0c7005a036c67640d78c7e4e7c987832a805b031c39780e91996379c01680ed084a035a195c65918e23124276865b00962c1c32c81d71d362d2474680ee83f71a7c32c863f0cae196c03f8081017a02fc468913718a6324c6c48ddf0c2a23cc6fa85d711ea23fc4638b071126235c476865f059207ea188c4b100110c36193882485d7140c17540098a1a0022185c5ed13c903d608280f4860f53c487b42fd859a4e4a15ccdbd05721c52176c68714e20422175c68726d90b4e346805703d6491215cc2ff0f5d0ace4da8af2855f11a428684cc84e351ac02541fb88d207ea118c2bf1ef1067e1a68c3682031d6c344867d04622c1a025c187101e0abc05780150c9e067c15c8331009604c44e58ad680970ae40cf8331022a07840c3880f0ec606cc15780af020253041eb8261095e012a080c2b9033e0cc408a81e1030e203c3b181b3055e02bc138834d0572067c198811503e60acc1579461059a076458493430426040215cc19f055e005416994c105724aec15780af030e203c32793210eb50ae600a82af033e0b4ca30934329820b341948d17030e203c3d580af0c9e282418582b926420bac17693a518450bb63d587db2776474462442eb981e211c61a41858966061215cc015055e067c1698d1728c24d0c1668329141253040c3880f015e198c327935117460bac3ad9301057230fa175cc15057230f2169c66305a60bb41a381b3182e2dcc5a282eb18ad0bb616981b30cc649cc16d83471d2e17946118c6316920bae2578a3285b7061c40780af297d0b4e0c3880f036602bc32792bb05a61d6c28c86810cfa272c1ca8b2285a72d0c3ad419f8c9e0abc0578187101e04240cf82d327f61d6a169ca3504ee2d0a0cfc2af021249cc157864f015e061c407875b055e042433180af030e203c1a3819f0ec6077c3a681e10072499a15ecb5301dd077e0ef8a3685670abc1598109030e203c0578663057a0d1c167c187101e1eac0d9848725e618b44e5940712710af6057892b04ae229c45542b3855e169c00a866305660af40ec87e4857b0abc0578187101e1eac15994c1057a06cc15b92f2857b19fc316867d29de52e4a038972856f198c1a3828718624eb2159c2af002a02bc15b82bd0d120aca15ec187101e193c9e742b7856e0abc0c3880f0ec606cc0578331022a0784130804a856f0abc0c3880f0ec606cc05782b7066204540f0827184c209c215bc961055e005405782b3830e203c0d986630c9e1d6c1a392bb1d320a1c03c8a3316610abe28186bb052f140c0db91a684932584a79419f830e203c3b181b3022a0784124819e84e3193c3ad819f153d09862d7874d1f9907ee2768f36837f0cf4a558472829319fc248414582220fea00ad31b03f60054361834302920b340a281d91ffd0526361801503f6052408a81f323de4724285834328d63e9c13881b5117206fa0a4c149002907ee00a925503f61b844b0834325424c6c01c85f11626098417d8e8e84c302bc0d9866312964bcc243834684af013c2578b8e83f74c6c0fd424f8c9e48040c341fba4aa005408a86e10d0645b48878bfb239206d428581fb28aa06fc283851b184106fe00a811503c206cc057846d015e24ac8ca88aa825b1ae421f86b6802b06f40da946b04ae06fc00f8015025a469a0dfc257239206b495081b91a2606d40df8663217218348dd85c90576118412788630799095ea358187102e1f4c40787632392142c0da810904ae02bc2d3854084af268c1eb424f91c6488a124ca1f0e9a540a122c2c7091108d605790fa846708d48f642318366067a108c67f191d054609881510d0e0b342e8880f030e17cc6b585c11851054616683210456486c19294630262203c0c388310d0e0544057907d28b630ac35690e10c3a18943098c1c82a3492ca2d8c7f21c230b2098c2cd0cb204c4a2588ea826317cc0a881f5026205440fa8115046247e410886310466518c14f815d179630948298c04846708ac0a881f5022a006c83c82310d0e1844a2d823324962f2c61283d5180908ce83e94ef04890846115815103ea0454a7787ef0d0e08420a8c15124ae08cc69d8551059a53bc3f7868702de0c8411582118422492c05782490caa2b5a124cac1160e0a945674245815e361c3ad4151a4ae08cc69d855b0aba08c43318151013d08ce16692570d0e19648058f74846308c40fa906284631a1c16681ff0ab2495c32c8f0c84232f2c61282a5180907660ff8559059a495c343865903b23dd203bd0d30c6a201201bc077006d081e392858483ff07cc85841f18a06162a0efc5e91691075e0c3880f0366193c3ad8a4b0cfe31420c3d46b03ae061c0d9866d074e) (q (ReplayFast.packedGroup 6 0x1465f4171800a42ba0b4c00503a504b6002854a8207001435140b5800a1932052c005059a04248ee80990d965304183409d8032006c2b1405f971e1d6a02cc05921ce027202ccb6915ce017c04e914300b2476c2d480ef093602bc6758c4880bf01644ba80b500be029433d8655061617b4081812d0a0e07b43b7891d0f0904b602f824b016a14ec05281ed0eca04244e141038a7619ec05790c113c502d602c8c35013a017c125835926d216a405a86ed28b903d6240810d0469017e02f8059186a25d4a3580a50cf6300c35385e5189101a625d811880bf29bc052867b12ea016402f800502320274362850326d251ac2d48c03096a10a4351906d00d2178c07a912a80bf016404e80a508ae040c9b485a928d6017a081c0990bea38cc22983de81eb27644f140eb973e03ba066c32707390296052809c80b3016453780cd187e027492580eb24fe1b1496a861113220ae2066cc3f013a0cfc02c8a6f06622f549bc8059013a29bc19883af08b630d45ea8443014a19ec32a8a4912ea0bfca358c03095a404202cc059019a31441258359016a03bc0f3832d02122ce202cc0cd18a2092c04e8359228630fc4ba927f016a0afc077811903ce01641968b3905d61ebc712857b26d1033604e86a5014902c60f382a90caa373c822409d9892027462780b10662061c407864f0cfa2f542f3875b28d616ea04ec347189e09c4058824b189e02740c3880f0fde1d8c3ed880d0366193c6288c4d0cba2da446c8c49187e17942af8555239a07bc18082c509d22f542dd933f210a0e2c1fc87fd0c6d02c6627809d030e2da440c878b016a0d7a04ecc4f013a061c40787db036602c415d81e11ca23122058c0b1189e02740c3880f0fde1f6c0d982c5189102c6627809d0aca005462880cd15cd027661f80f5189e0054628864f03661d04407876302060c14573898f03c20aec04e80b1015e0922081cc3f01ea25bc59c40f5989e005462881b318920cc45ea85e7022a0784573898f16721d0440787ef101a412c5088c43000a17cc6278331022a0784573801518a206cc4c78b390d0e2ff461a8741102e1f4c5ea90f5023212e4574409b8bd619ec41c83dd013503b607a8b1a81d30e4c08c40dd90161c9a066ca6f13ba30fa058c0050a0217c453780ef0b162d4c59c407580f21f3a034c1eb07cd017e33d8bd518862b74601404d8bca2842002c04d00be001434f86590d2e195c34e815300ea0e9c034407597160012034d3f50199013632c8657056a16d4026800500ea01a402f869f0d2e1a7406640758232017c32c8657056a16d46ea83b11bcd017e32c865700be27cc15a805f800a0f2432b8ded0cb203a49fa404d8cb2195c2e786570cb2484a01ec3b1023100b64ca810d18550016077803d005a196432b8005009a329c0b494511995013632c8657044e086ca288d74800b001432c802d007a195c6af816928a2369a01ec02d000a196432b85c927ea332c6d38d750063086c077402d800a196432b869d005a17249fa91291996369c018803d1ab209bc11089aa807b001432c869d039a0cf2018c659049604440028da71ab209346c4402d807a00b401886590b3e16946658de71bea013407782211b723564076845d05ca0ba46ea8ced1b9234941ff819302f500f601680050b3e369a016c031000a1a7c32c869d007a367402f845d1b2e10740168cdc80bf001401e8caf1a8e0894077403d84ba00c4660869f0cb21a7407782231946117420e8c97197600b61ff81b3005900c601883a7007900c61958030807b5194018c42f030605c409683af006201d400283c51b4e356401e822101a2017c37186e522964684a3c8d750162362408182ef032e37d42eb8dde816335640028da7238603740588cec832f00141e28da7274e38f41f7919b19d9060e09683af00ea05c41e28d59000a369c2c3803103f6060c1608d7483070a6c36641718cae196466581710b9104b632c86570b9e332c0968dec806300c40b8c1710cb2195c6054171999637b41d3812d84860462066c0cd052900c609680750d2e1ae464f8ccb1bda090c30880051996369c6ac8dc91be237d40688221006209f40cb842b02e104b62188075000a00f464f8dd51996369c6ac80d10442039c399854708c20ebc1f7805f0dca46843bc919b19da36546ef837707321a7c34b869d1bda122c0c18294807b04b465d803d194505a6002821f043a32ba03ac0750cb2195c9fa83a702d101d60b483af0522001434f86590d2e196c34e83c528de332c6d3803306860a549b88d7502aa01d41259188868705a41e29482867b4b240884169856a04641958ccb048605a2195c6590cae16d2148c6590cae32cc1488c0b1b710a460028d9104bb089c077424387860ee46ea41699ba20eec6f6412d806600c46a9402d8cae2fda002c02d0c7e0014096920a81d303a46f6412d86ca00b2002c0050b3e00b41b580050cb2195c2948db881d3196432b8528805b18fc32b91ff05220a3c61b40058cb2195c2e486590cae4fd40748db906c2001434b812d1f4e00b2096c0e9000a05a46dc836103f61a5c882812d005905a632c86570b3103a60fd8697098e104432b865927ea0014016c6570c2225946fa40058cb6012c32c81b30c2237d4a2d802d0486356400280d7030e203c3ed87ef100e03a458381eb2525) (ReplayFast.packedGroup 6 0xa145b0424f83661d0440c878b06ee1dbc6c1424580b20cc4589865d14c619ac0db892283f7198c0fd422d8366058c331898f03f7078493341f183be0ddc59841dd82c605340d9874123e203bc327811528aa07844c781dd00b207c487f8a5283e30164a2a81b30e8247c432e867b0c9e1e6c87f8285171225bc5ad41dd829a06cc0b1811503c2263c3a091f10cf6193ca35804b164a536c1168a3682cb05940b185f1041205e437f416582c6198c93384770cc6058c0f0868503661d04407876324a209142e841638366004c0b281dd0e82203c8fc81bd02c607c49df83d302ba016462b8cd101f507c60b1816503ba06cc009814d168a1d04407874b0ec6263c00591e482c703bc0b281dd037a06cc3a0880f0ec6004c084816315f62d4c54241dd84e2004c63c417ba4d601620b2c66300b609c40b2817b00b217d40c3880f0e961d8c009866315f6002c0b181fb01f61b2c240837709da06dc15b417b830e20643c5880f0e961d8c0098afb16e6002c98e816282cb09c40098c7902ca4aec0d9801317d24214525816309ea03ea0b2c01316e5058e0098b44809713f40b9804a82170cc44fd404b8a3624fa009d46b009605940858163002619eca88401382ca093c2768059030e203c3ed810b0aca4aec0d9804b02f607c40ee856b0906123405782770ada0e341cb8163101a1fbc3b1864f052e004c32e8637058e2c940c388190f16203c3f7810b02e649c41908325069208ac89083cf1a1a0d745ac401384962c9c5fa88bb159a49c416c83490596004c890424f8216159495d824e83bb058c08585652576061c40c878b0c5615545918bf516b2458498e81dc82c7061c40787db03660e0c312862b02c507c60b281b3058a05ec0c3880f0fb606cc0858277057607840f88e5104c6370c59141f18216012c0d98187101e1f6c0b2817b23f207847288b2317ea4efc0ae81f117be33441e9805882f71a040b2817b04be19740b1810b16b6061c40c878b1755058e0c3880f072a12140b1425f8216012c0d9816504be2fd4162c4f50fd5097e085804b0366061c40787db02ca159495d86810ec6193c8e6863d0eb612348f48acc82f7042c2b292bb02f6061c40781bd160e02bc453417b830e203c3ed81b30216097a0b2c10b1792042ca7f818710321e2c8f8864f02ca0e241e992711a462d820b2c10b29fe012c0c3880f0c9e2a8c3ad8ad9176226fc0d98187101e012c5518d1d181e06f45b0810b29fe2b645d8908513dd042ea35804b0cc6059408582cd04ee1a1c2fa850901320c3c36587ed000a43da0b2d46b021609dc2fa93bf1b8608ec20f809907621482085c165030e203c3f7810b0d1a155413b814d03664c9c2af4165829a042c0d9868d0abe061c407874b0ec609dc00583a48217059408c814d030e203c3a58763036609dc0bd800b28d60e945978393021505ee0c3943d101d05960bd8b13009605340c3880f0e961d8c3ed81b304ee17d433185090132002c1628189036a05940f08e5106a606648414165836a142404c81890bea0d4c5e98164858b05340c3880f020a0ccc930417b962605340c3880f04ee17d42848099058a05ec082926103c21e3c11d83b124360d2c19c43b18a1205cc2c6417b859a1a1c5898509234e02640c388190f16203c8fc85f5031235dc0ae816b00b20724072817b07720a0c0e18d0b089e28920e4c16b039246ea162c277162605340c3880f0e961d8c00587ef0fb606cc49d82c5076249840868b2e87730a8c0bd835f16c10ec60c3880f0fde06cc13b814d0e961d8c00587db058a0e960f589c684ef09dc0c3880f0fb606cc6208e5115210e8e26f80588733193c3ad8a4b154d0dde240804b098a13b40eb433b86d24ea2076d19503c203b20a8c5f7067d04c632a881e81f70054031d46b182d00561cc946b002a018c60f855701f630a40d981870096197c40a945b0f96163a07dd46b00c6307c2e3829f1b0e30ac19883770745018e2f990f4802b0e64a3585f30d0e361c00a81510676307c0318c29030e203c198813080c704a407d806318560e8e5e4852300b10cee0ec833b185105461cc946b002a19f41d1833b181e046460f8391053e30aca2d8661074a25a425d84cf00b20cc40b98150874b0b3417f8bbe8747303c0578687185206cc0c381d900963cfc979880d1856516c365907d2096497c69f8058802b51ac92b82cd21ce30a40c381d9002a203c4068c1f0b9a30ac3f7904b28fe40fc83e43918be60b341c84399a8d6308a1c8c1f3047a527c6e18bee871706b40e4831a871343fc02c4129a5d2206c09483a11eee140c490438182ae362a1bfce1d099639921bdc0c71bca4cc21bcc6a104e90ddea2593c686df0164342827c80171d348f481e100150db6938805886d747f402c4005800a53c20f8c00503e10da600290c6848f00141234365800a45921b0c0051d41083e002820e86ab001491c4353800a24b21a2c00524210d0e00290a6867f0014458433d800a2ff2187c005061d0cae0028ac2861700147ba4307800a2e6a180c0050b150bbe002949c85830014a6c42b9800a165215ac00516cd0a5600293e6852300149f5427d800a41b2135c0050701097600288ea849300145104243800a20aa11ac005199d07ee002940083df00148ee41d3800a44720cbc005198d060e002826a82f7))) (q (ReplayFast.packedGroup 6 0xebe1cc80ee834f13ac27781a687470c041d1405d875e01720f8c3af03e104662228118874b0ed408c43998b6604621cbc5b902310e4e1d9811887230eec08c438f876e04621c6c3c302310e262568118870f131429c4383898a45321bdc4c519290166270805886ef138c02c436589ca01621b0c3e100b10d6628f805886ab14ac02c43538a5e01621a5c51d00b105ce0b98058868311f402c433988fe0162195c4fd00b10c6627c8058860311dc02c42fb8d0a016216dc5091499065e0cb8364839301f40e44283859a0a0a0ffc1ff072101fe03f837a85b304a41f942cf82522ae204fc683013d0b2e2f88386858b44d429c428398a60a0a15dc4ed1f890ade3529292855f0b441b042ad98a61822153c5650bfd0a5e277861e813b027405a4285955e0f0213cc8cd001909de5798b3f13464652139c52d00b109c62fa832a84c7110c08c41d7904a075a009c01318ed0986009899284bf004c13c425d80262b9212cc01318fd095e0098756849f004ca7142498026297a122c013299908b60098c588423004c156420f80262592104c01329e907ee009890283e3004c26141df80262df20eec013179507660098aca83af004c5ae41b380262fda0d3c01317c506960098c688347004c64541a180262d3a0c3c0131851061600990a282cb04349ae416380260a9ca138c76829f004c139414d8026321208ac013152d040618c937c819f1c0402c407381ae31ba02fc47100b1012e34382cd016900968c78b308047442c3928072803b2a2c1548b76802751ac0a6816304e2012c0578013003a0bec0118025059e00945a681a0807724ec3a68932804b1a1c08482cd1b864efc6298331047a05bc06981148047004c00e82fb0096169a00ec2710096061c4078163003a061463081190022005c01184fd0a220094198822d02290096057864f04ae1d6a011c163009600740c281190022068c1388c61030e203c3b180af0c9e008ca6a811503c207d4012402382c6012c138801d18c2061408c8011034600ec1d080228077061c4078763015e193c2ae866503c207cc012c3d7095e017a011c01d02c6012c0c281190022005c1388013025e42941a08539004604cc2d34023a70e0bd200bc023002e00947b8401d82c600ec00e81650346033a00ec2d1004a005c00e80230d0a11fc2e8820e819f09c45a6803b0096061c4078763015e058c327810100b209c45a6804b030e205c3e9880f23f202bc0b1864f00be06945fd84690cba045433285f10aa20abc4048af305922cfa01dc2710096061c407801306b2058c0d9814f00b205940d181a7019e041401d81e1022a1994a6a8a471a75069e62681a1830e203c3b180af0341068e009804b02c60424166839120b62ed20b2c04b02c600440b281d90211059602c801306b2012c0b18271036600ec0f081fb022900ee0a68187101e1d8c1eb874d16a200ec598414f802609c40258187101e1d8c057816301de0f4c0b285590022097408c81a3022a116c0f0814d04c2229c5928b31029e0e3c80041a38096058c33185f1066234ac60093830866069a0b2c3d3015e068c0b241a5a90e1d6a0b2cb4d030e2034825880f0ec602bc327814d02ca1d6c1679487278a262c9fb41a387a62d340c3880f0ec606863278101866204540f082610eb5033e5a680af0366193c02f934f011a0e6201dc4af030e2034825880f23f21eac8c0932b24be2464668401384e2012c0b180cf002617cc33186cb030e203c3b191f10c9e1ea41988059022a078401d80ad04220f5a01dc6630d961ea462682da8027033c0c3880f0ec6012c0b1827100260cc408a81e104c1004e33186cb030e2034825801303b203ec166803b0bce0c1c3d4906b17f22f84a1a80588077321c3d48059007614d2067c663009603bc08081a1068e360c067810903bd033e0c388190f1606cc62580cf219a174c54841a1836604040258a4b021751ac05741018096061c407876304e2058c077864f290e04040eb875b162602ba080d487030e203c327811503c2040408a81e125ba07c45ec409f81721a1c0d2404b82c6012c2f881a10412020c085809f04e203bc3318187101e1d441a381a3037a0a4a0d1d4871532079c12c41a18096058c5898271013e042ca4386630c9e0774a6a81a124ce2d340f08187101e1d8c3ad8ac703462c3a0eec04b02c6198c933818710321e2c0258163162609c404f810b290e03bc331916d221e2fec0fb8d3b15f207341248059037a30dc1bb832514ce4bc45b041d78c5e19f454a947125dd042e025833102c5012e0b181d70216027c13881d702c604540f08663009607741a381f1830e203c40c878b0ec61d345bf931d16a1012e1388163013e075c0c3880f0ec604540f08a2d0e9a012c51c41dd8cc60d1c0c3880f0ec6075c0b1811501de51c416386c904ba15e41aa41d7813e09c4a35899f17f2027c138951b03ad069e2bb916d221e09220b2ca9116a62d2204fc1630cc6059408a81dd0be606f40f981f528fa07c408c81a70d0e0b340ec830b0802548c04f41a782c604540f081b3029a263c3a0880f0ec6098459281a728d62cc20f8c1dd02c6059408a8663074e17cc0de947d03e208b61d0919e83e306dc04f41dd83ba05960b181650dae058c198814d02ca016458985f10a0606cc3a080ef045a07c41808245049e) (q (ReplayFast.packedGroup 6 0x53433e807b029e207c86990fb00ee412c3e282c703c201c4a3f951704b102a637081a2814b3e241df8e2681433d9481e84cb206d020e7058f13071a3c5a040cf7d077e389202dce6f099639d2010c02100b6179c0a64021865619fc2748507155e207c3dc802100b6061c1cd814c80b714240d940218a060cac01080830345008628481b30a120614285805b0102141c010832a80fb0c4c054402180fa00840c340818a06069202dc50300b600e4009405b89d20cac33f869b0d720c9435080090aca077c02d8347073a0682010c313204500260a780a1030e194c04084ed0cfe0b34004831d064a00149df81df04224112004c009059a1a1c13580ce801305bc0ae80a1030e00140048021010201ec2a885591a7605340a7820f014a460c1e782ca819f05bc0b5815d0142061c32980810cfe0014004802100f61a1c067837312de1b2c0a780d3079e0b2c014820502f2425a067c15d014b053404080a1030e11a432988c1036502861a380a1014e02ea050c0bb01422c4c12740a1800a1a1c05280a0815b19fc32a868f0d620522050c0811626028427781b2814302b400486cb010219fc6b4810521f60d1a03dc0a100f6031c06781a3000a01ec063815080f71a1c19e807a81a713b49ad40cf800a033c2fb8080819f033c0ec80bb000a004c0b080cf0cf6140c2f681ed01a613b493a81dc81a743ec18c8105091612840ee40cf829a13bc00980bb01a607a406740d3872a49d40c340cf8aaa19ec2f68838818f1a6400281628177001408a40b3816203ba040c173010100863438021014b0cf4084408180121a1c19580a5010202cc05d80bd017e00841bb833d1c45029605086870656040c052854900b1029605080a5000a192c190942b047e34a2052c32b06b2031a050c005021101f61c4818680f7001402d4009800a0cfc084400580f6004c002814d28c651840ae817304560294004869b0a0e4eac28580a0801301ec0098005029a518c0ae817328c208ac05280090d0e040c03e85f926c2142ca3580a080130294002946302e605741a6807b002605342aa869900124eaa050c5e50141029600282cd055a1a1c2fa850904e20292054c38920450286054829703b901f600286c100f6004c0a685e50aaa19440b981a70c25002635b850b0bf20ed2002c14d00f6004c03e80a1062e00240de810102e605ac0ae8687004219441a4946b000a06cc47c8186800b140c0de85f5013246ec0029097098e003a050d46b059a0c6c115823b00f6004c00481bd00fa05cc10480cf029a05ac0ae80210ca2230405084ed030d02862aa86511ada0f3c0d9810f0141033e234818680fb486ca3580090d0e01f42fa8099025a423203ec32500fa19fc00481bd00f6004c328822d019e034c0ee897116c1034e004807b045a01f433f81bd002619441ca84ed03ad033e00481bd036e098403d832500fa004c1668321045605342aa80cf0fe21fdc3d6878b01a60d8c0c340d3868e04344ab40cf854a06ca03ec0090a0601f4063c30100b101f600481bd0042031c0dd807c818f140c18f831d0476192c694835900b101f60048359024201f2004c009019e17d418386cb06e2267406340cf80120cac0b9817100120cac0b980210d9607bc067831f063a08ec132864b05aa06241b2805911d210dc00d81ab28d6048a067c009065605cc343807d047a099418a8189033a033c1bb8365058a0d0419c80d2819f0d1447483e9019e034e536811b214901f60b98b1e801301ec009814d0aaa01f412281a7001219440d983d1059a50a4190407d80120c1c36581fb01a500260d2807b0026002403e81a30cf613ac328944480fb00240ae81a3033e0532004d46b059a01f40d181b3060e1b2c19b838b030e13ac1c48008833f0f446a88ba5172105c60d881b9060205c402c40d38a1202640d685f5036206e492e844d1811031e0d68173036206e415880c706c20dda041c50d034901ee0cf80d3068e19540a6867d0662053c0f981b309de1a3c3c5807b03be51ac04181f58d520d7203dc07b034507ce1a385f3036613bc1e886550cfa43fc3bb881f21921f043e285d90bba18c4319822b20a60b5c0ae81e1063e11ac1be41bf86420c7c0d48dca833f01ec069868706560e144d385490d95034e03d81bd01a605cc1958385036206e40b8c35306aa388a069cdc3277e0cc40a6814f036608ac0ae8296812b078c077407b8be602540b8832b00f645a204ac5f3067e0d1c198814f077201ec04a80d3059a4eaca309361065208ac0cf82590a4e18320cfc5f9034e195474f814c81a717cc19f80d32686317a069c1f503e60ee403d80950d0e034c2ac82cd0615034e0f98213059a067a04ac5f3016602f44ce91690585020e6f9818680f706fc0a6830307a20cc42f9833f034e19f40a780d3010601ec04a808f069e0924201879d28d60a121a7c33f0a6e4d0c1a783a12825034e1818331070617cc19f80d307750c0e19881b281a7402c2f9868728fa0c0c166946320c605bc069430390c20c0a1ddc5f31bfe116c87a8b08877305cca314385865605cc1bb80cf00b2020432383850be6467c2c1437782e60cac1bb43b789ea01c41898496854f0a9c3144383886e0e0a1dac4d103650ece7408e711c41094e76a8fe104a63e1a18cc65107c5017e02f8319093d0ec62d4936927e9) (ReplayFast.packedGroup 6 0x724166831b184605740b9907d179208aca054059818e14ec0578b610f121f4c849854306020cac28580cf00b205744ea8b3080732b64002801105fe24cc01c8065096240840638065007214ec0578aad000a004417f893309620c9c2a287cf23f22a94166831d02ba33440b9403980220b9c00280c700ca14ec352801102760bfc01c817318a900e600280c700ca14ec06e801105fe24cc53680388277031c06e80650a7603c4499814900720cac1808aeb00b100e629d86a50a1a00e409d4149818e29b209dc0c71e2a3cf409d94d11ce903c600282ff00210376002801102920044078806502860b9c0828f3b15b20aec0bb80dd1ec503c6032814d01e2050e2588ad881e3031c08280650a7602bc0a1850d057614fc5b087d70f162eac54e8177243503760c680f101ba0d420a1c14d02ee0414032853b015e40847b185450fa21c740a180f106a21c9c8ad91ea829b0014008814985fe24ca09ac7210a8904b60638cd68227004407e8fc1044a088c71c8c9b080d03f60088219042e085473b8c9b1fe90196579800500361b1403286df24fe03bc56c8afb0762001458086c50d4a140c2a7850b163228a45838611137a4fdc6f4883104fa1f6c31e8ac880cb2b64002801105fe019204ad3690009019649980710f5e0254739401b818e2ab2008c0050036008c2e380111f0e2074077806501fa07ac63c40fd800a20740328b0e810b07ac5874065800a006c40e80230b8a0194308901480cb001400d80230b8a00447c380ef00ca07ac4de4065800a006c40e80230b8e1714032807320290196002801b103a008c2e28610804719d40024011800a51ac00d80232026171c0088db30792400472b806503fa05a42538177202204d4784815b091625a2032c0330036404409a804700923b5478480cb091601743d381f080472aa40024011800a19d4077800500223e1c00d85c7103a260c308901500e607ac97f4017818e2fba008c0050036171c8a992cd11c6005c01481cd03a243c40084017803600448088f5700ca011c0248e5720023b5478480cb02250046002801b026a24cc0778011029a092c00b85c7004607ac7c390bf03fa010c01580471cae3b540658085147a0172011c1351309005e00b80232026004407783212252003410e82191fc24acc7c34023a02604d40778649025a4f1c22c4017800a260c00d40119eae010409a80ef1276008c07e8fe1002e001400d85c50022404c96682231f0d03f606382d11b6648244168ffd05e60abc535830901fa0a3c7e7884f0521010640e80048047001406380ef003636cc081946b211219d434d85c5029236ac4218c551cae2f147f08221276e413c7c3401b800a031c00d947721121a64020910b004645fc00280c7003651dc02090890d32008c7c3910b25ce404415f89a304a60e24a358a628047008c0884041829e404200dd011029e010400d800521121a6405c83ad17da063a020c0051b2651ac808881d25ce422433a86990d364554209910b0c3637fc80a945b07122a0c5ef401b800a51ac808881d00d6400400d804124463c2480a848b28b5053e72b827f2001053609a812c82830eb4a359374826b04d40a680951cad04d60638005029a395c09c814f033651ac9738675026a29b46d58843202217146828fe102823b547848455209e084c13c8f86829f080c0a6cdb30272040c0a4c0c7000a1ebc0a980ab1b564e8c71f90dd033a19dc2e28bc4825b031c145911682470e646404121818e0a4c1184081818e04440f28293057e0204063811103ca0a4c15f8f7e823701c47314115a32a2cc2087c0e90669040e9738004819f142c286832b019d03b6a35845481d70ebc580406780ce2bca063d0e7000902ee1cb89848167098c53d40a7882a38042de8e451c56094448b40a1a92e116a02dc0a1014e02cc05d839100b6387a05dd02509963d72059c17507260dfa053c0a702ea0e4c73540a79cea0e4481540a187663d7c1d280a080bf05cc18e402180d2307c009807902ea0fda009c10d00f20652005ce4904fe3f7a004c93300c243ea002d46b000a00240d0868100be02bc00281870ca6053c347876b0eea004c00583468027017c0108013034202bc0a7834704ae4652010c14f030e194c00281a100be02bc198868100420d1a02fc1bd00bd0016077800500be092c0c381b309ea053c1a380bb034205940da8260800b0d1c0c381b309ea194c0a78005034619ec347876b00be04545a9896f034101ee33d830c80bf053c0c381df00f6068c002805f068e00240d080ed014d00260638008814f01ec0d18347030e017c0a79195068e029c08a407b868e077c3528187029e01ec0d0825f016606cc1ad80eb022902ce33d865309ea0c3203dc67b0176002416680c7036613d4059405f815e13b41b5403983520e1a010c6d121920af408a4005804200143408185068e00e402f81870d4e098413983011aad017e01c80210a760d1c002825d030a1a0416490d3020a017a01cc0210a760d1c002825d030a1a0416491b3036651ac0c3807d00720ccc0094039804214ec01c402183f6069403d80210d7501ee98d81a4800b001403d81a0800b00140d04101a59207349f640a986ca23a402c407b868e51ac0c380090152042435080d309da01ec0db826081a70c041a580cf82e6016203dc10d0caa)))) (q (q (ReplayFast.packedGroup 6 0x58406781cb03be032c83d8e7901e2109c9ba8e2b050609f406d83e900e616f40f58039159900a671c802f01fa38ac2138139005101960198003000e004403281631c7200bc00884271c56044c10a8161019e393410f81df082200442138e2b26ea1c3408981611c72085472680cb04fa07c40ef907b1cf21c340ca83e900e6069ca53893680cb00cc001801102ae32649d480f301ee0be40cf81590792011a019c003002200cc0ab8c99015602dc03f946b2752115407c80f70582084a019c003000e51ac019801100ca033c1e64065851e0194109409f818e06fa03fc0c7013d001603f8004825304a4002401d818e0072112c2eb0009088e176800481ff03fc0024221a3b600120bfc0c702fd087e0639158843b031c6d54219a5aa001210bc0c705b20012108c6df0009083e063829284130a7c0024207818e0a2a102c2550009080e00280c7059d07f606390ca83f7031c62a41f3818e43a20f8c0c7108507b6063864283d3031c13441df818e131a0eed157000907660638ee083af031c79441d1818e3bfa0e6d09d0009072e0639208839351dc00241c3818e43720decbc5000906ee063947c8373031ca1641b7818e33c20dac0c714d106ce5eb80048363492c00241ada31a00120d5d3e3000906a6063939c834f031ca1d41a5818e32b20d1d439000906860639328833f031c588419b818e2baa0caca710009063e9468004831b41340024187818e52d20c2d4530009060e9a0800482eb38cc0024171a70a00120b7d2e9000905ae3d9800482cb4b94002416385fe00120b0c66f0009056635f800482ab1b140024151818e2d820a7c0c716b505360638356827f031c5b9413b818e070a097c0c7128104ae063894481db031c5bc40d18b820012067c5c50009032e06382be813b171c0024083a1120012036c0c7122901860638b6c80bb031c5bf4053818e2c52019c005005e4dc4715870d1c9a088c73b85c501060da400280110b8a44a4136804500660bfc22a4033800a04bc17f937480530014008946b074e0bfc213845902263e5a003c00700a60f32003c0050066000c00885c70b8a017417f800726e244a417082e905ca01b47be8fc91fda00a4030831b04da24ec0be8a2680db0a3c076821280533fcc09f8f2c800f0014063801105fe17142e380071f463efc8ac80cb00da04fca358f2326ea115407982e3013a00a2065c4a7191a4032036c00500220bfc49980ef0b8e001c14a843d1ed50176019800301de01b410b8005018e171c00882ff126651ac213805d10863df2036c0ef042e00cc930878300da032c9ee8005018e17145bb85c70b5236b42f58a3f24ba2d6a065c03301de085c042d26128b901b606380050b8e0d7c5b9405d800a004417f86c524fe140c213854f1f2a04fc2548f1e808f19c40024033806251ac023806d01de00140688011044e08847cb8f6b1f2617145d680331f2a3e441748f1f027e064c896805c80db000c008806582aa1152023c003002200bc015c155084d000e002806d00ca171c2e280cf010a032c78280031e2200ac09d8e0b11c610d4077821b1dea44a495192c8805701b4032802b0792382a015c085039a04ac77a400381963c14042813b1c16000c0e680311de9000e002806d00ca171c042813b1c16032c78280d1079e033c12580111e2607f401580471e1e000c9c4822f0de61b9c79a805d043604fc77a82e91dc904ee03683c900c904ae06580311e09032e00280c700ca00443379159098e104400280850022032c70582ff07d5032e0638005010a033c133800300da09a468094b1019604ac02e813914e2210a095c0c7000a01b403285c7010a238c2e2939d1e32449c77a80cf04b63bf40e582670006131c12586e30dca1d148d087c7045e473c7884085818e001403280cf1b423bbc008866f02563c1426380ef08223c1409d8085018e001403680650b8a4e7478c85c700e504ee00280c700da01942e285c728d61a9401c939d03d601cc78c412b81de00141518eef019e01b403285c50022088410a8e0b1dea44a413682ff0155033e063800500da01942e382bf1e0a432c0888c411ddd020e06390cb03d6319c4cd40659e2e01b407780831e0a0194067853b018e020c7828011108647fc0ac828f1c16087c77a40cf819e16b404a8b70819f00149b48c568107087411382231dea382c7518eee80db00140088f131e1e09fc705808305fe01b2041c0cf1e0a020c78b8f131e1e09fc7058dd71dea010c777821501dd033e78780111e2609fca0f8e0a81073c3c1c78f12805f00bc0024065800a00bc0638083040e17cc15f405980b2303c01c8065019e03ee2f28c22819f033c02c8c0f0072019600280c700220bfc60b80ef12d249fc0f180651e520afc5318e4d03ce11247be4065800a1b14032812a819f031c0028059181e004401c80ef019e07ac17f89690aca1b145b0850301f6078c3d782810e1a38ac531827d11c6060c2a78bc911d216f207dc0050cf6033c3be8457183e43cc02b82d316621f64163904b0f8a51fc61140cf94760012032c7af0e1901660638b6100720194192805906b9019606380650a7602bc01c8b610caa34dc2a2938f064e1f5c3c5835f01de031c7948b311846179407d4065802200e400282ff12d2031c5b0806900b22eac1af80ef018e0a8c7948b312436) (q (ReplayFast.packedGroup 6 0x44440a680170445003600580830d221a64020810328d602bc01180c10186072c09b859f243a0c8c6eb82ef0c3244a414880db05e2160c01393a1060203bc2e5800f007e545400680dc8017002c0ce89088017008c00883c9002206b400f80830d3200640dd80ef14f2238c021800a80732bcc2588ad28017007c0778a7928d600440d6803903c22f3406480230b52040c005867b00d6315c60b84b1130901ae0578049a7321df42a98b00807300440d6801f01de29e44718bcd01061a6400c81bb020651ac021803929be532c25894ff182d010e8788133065e2be201cd4c30275006600881ad003e00e2008c0190092004408180928067040c024801101061a6c34c81c90141006600f80830d32442c00c90ad04e90066041869900461a6c08193c128d600cc0888043003207da019d46b0206020c34c80230d364f04008803304c602cc035806101de0aa47ef40338206020c34c80230d364f04008910b06ea0acc01981c901de41c4223803d1f0900ce08180830d32008c34d93c10022442c1ba80410c22037c052401f8082040c01981f0801b14f41e2801080170104005800d0192072c0ef80cb003e020c34c808b020651ac6358033132a12c4615408b9d0e3e32019cabd1a2244f200fc00d003e00441e28022803f1104020800d161e03246408db50016032c077946b0106008c0d68c2b0b5231e456e81eb17f23e241338374801b010400f946b185600cc0e4800d18f100ce020810318d6002c88a801114e6020c34d86990115002e020800b0046033c041815528d6072463c80a7185600360749002801701046408023001a027407780b9001602f41e48a7911c6040c10e90f1255a068a006c0b90016031405b80ef001a031c01980110206118a05cc00b053a44a406280b70082040c10680830d3202fc23180b90022083c0248ea323a902fe34c809d0202039205cc0411fd202fc7f1400b8082002c06d910d0206008c05c820f1fd23f8c7bc81e5013a02fe635946b0712516a005c02300160034081946b015e010404e80e50b5203bc5878c7903d602241e5848e801b03bc0069071003f0104a358103014d003688580410e460044081808306ea02fa005c0ef179a27f4006800b078a0044020810318d614f400f8fe4801b010400680ef0436040c04186990d3603c400883c5014103c6635853d1cb6007e254801e81cb010408881e50241037e5f88bf90bf62faa06ed01d1fca010489480db221a3f441078f8b137a0adc0f38a9081b744a488693ed010503260678022818f2f3415090708173010430840a1885e364c05040a798d60e2461540a5a03200f4803408b9b26104a035c31304c6303a024c0331cb20e948014033807a0efc72a401f85ea0bdc16681b4803300cc00c855d004e007c57c8049008e088434c869102aa489c05a84a7025a0be2024c019004e007c57c803300d6157406883ad01fe2c2c6c980c50186077c04580a5014e48740ea804902c604ea052c019004e007c57c80ff075a2c2c04580a502fd029e17c8035094e02d2052c1ff0211022e0aa85030a9d01961c48968809318440818011010603bc05293ed046e545411c945b009209341c48a7a809300441df8e48808b1a0c003403fa9ae09da01cc111038100ce05c8033016e00e430b4033804e02e41d680d901ce01fc02486a1006601940d94033807e012401380b901b2039407380df075a167c068946b008a161c01c807f01920714053803304960fa406381cf02d2129c0d581f908aa07ec182808b01de0a9c92180da811716844aa8e471f521abc3a491f30d9e1bdc105808b1d7d031e01380b901b2039407383ad0b3e00e403f826d03b6074c11e84a7033e0be205fca7318d5029e05c8027075a0364073807f082a003c180823480cb128c11a4049807e02e401383ad0072036407280e701be167c068946b0402161c019c0810222000e0778f25000600f41df8e291bfa392c4d88e368007000c02c848b0065011634c815502c20dd41008011022229e41b3403f804e02e495383ac80730364073807f008205bc00380b9004e0eb2014cf2501dd000ea35800280430b841604003800603ba003c59b030a05941d582df032d000e0018011000e0e0438680f1008a00fc01080470432165c121859f084e00a401982a7007238ac71c82151c9a06840324045807e008400380f10006011c008838128d6364c2e5814126ea115405f80c50876077c191851300920114a89917301de00a441b803304fe029a01fc00701e2000c063803f01dd031ea35815526ea140c585854e807f51ac0aa80470432161c00883810e1a109c06e859b0b3e1a8406d854f0072128c73c8e3906860a24063817705c6387ca6e803e81bb00441c0870d0329036e7338fbb0066086c0f48fee818f07140e38cf91c55019607780110702109c3de8033292a0a9a01fce1904fe3cea01cc27f20de3e52019ce67007e3eea010c00700060044077816328d600440b081590d320e0401480211cee40ec13f902c80430ebc1cb802103062612014c1e3012239ca010c0af0246262462e802101b9001e077946b0006054c03280330006001c06380290072033c10440c79c720c140178e4d042a38ac0248cf911c64b348a98111032207140e78e6702fa39144cb8e008073019434380330006001c01780110052) (ReplayFast.packedGroup 6 0xc045818003095500ae258807524a50096a3580ef004a17ec2c386a500e6308c01189bd012a26340f5810d2316498425887830f9e07d4929402581de00a40128587027210b4a358151004a01c40f183991cf900a6011812a804b006ca35809500c2008c095815109620434017813f0b5a07ac7cc801f884e3c6a00cc02f00e1005e4c68c2303c6046a005c6950015001e0b0800a80070b9c0054001a8d6002c001801f0032033c34a85870b36167c00b8039000e000401280cb20fe0a3412593a70052390ca56823280530efc8178fd700524092012ce4b077e3fba003cfbb077e38da000c00b002e00640678695003e09ec0188e6701aa03bc10a8e29005638240008e6107560092000c00b0032033c34a801f002e399c2cd8e6d084a014401c80070b0e060473584a306860b8c70b8193027a0002012c00b0032033c0018695003e00e400380248057002c00c80d10055009601180250016058416f8503032e25ea01cc00b002e006406786950b3e39a47de803901de086c7f8403980160064001859b002e40cc2cf8fbd0b0e0a8c065907f1fb2092c9d390270053175c11940178032034406780290007002c00f8019019e1a5400180078e221c3401e87048007002c00c816104fa032ca35801f019e1a5406885870b3e001400b80810006002c00c801f0752165c2cf94990a12058406c8097056a129c003401fa8d6006400f80e7010d00a63058be90626305a00fc42f0086002c00c90bd019e1a54068801f0052044401c8f7f04fe389201ccc41007100a6005801f003242f4068811100523dec01cc0ef10ca2a12014c00b0032034400f8111217a31047bd401f8032034401c81110016006406790bd0b3e1a54014801f001500a603880288087002c00c80cf0d2a03440b0827d03720bec15588e3252d01060a8803928bd00de1988427037100661d380470d324a04005801902c6011c0aa81f103e64974a3580110086024402085a3006e03ba020c00b28d6011c0aa816303e600640f8925d00860244008869b0d3201042518f6f0746129c02d817702f209d414c85a101de0e5c5f4404381de0a9c92180bb20590106005804702aa058c00c81f10d221a6402580b5023e091a00cd46b003100fe0ae84c902e500e60a880338146298a013c05912d90096048806512fd00860a88a6301460d7a00cc00b008e05540b183a703e60044348869902de00642d180210afa0c0404081090cfe1fec057803f0a1a4fec8d6809100c90066005804702aa058c0088019029208740b78617008e1a640b79101227e0be411181b68033002c06580470d220ba417184a70ba20512004c1e31c1a381c03881d6800f002c0b1900d0946153c0964005801605640028211008a05ba002c00b02c6010410b816f000a01ac0058163004a24cc00c893b000a07843a6812928d603bc019816f03ba001c04e845b248620dc032812912fd001e005812928d602bc0b180251266195401c4005801604a4a3580af02c6009449980191276195400381dd000a063401c874d073e2612002c00702b205ac2f980272a2609bc0478e910009001e0b78043013a1584005816300320024094815902d6009c7488007039a2fb413986a106f6066a021c00b025251ac057801902c6009449d8933298e0472012d46b0016058c10180e7025207c410b8033004a2bcc0778043028604a4057816f0b523c94210883703c20acc0c6849d00922bea021c00b01de058c101812903e2085c019816f02b21a0c13e80431e4a04442bd94c28087002c01280ef02522bcc0b189290962298c0c68ad302a22c6456a402581de002c0b18217025207c402181dd015e006401981590106019c086815100d23c946e981e1004901a60868129015e01a40c68c1703d653fc08a40838016058c10b812903e2010c0ee80af001200cc0b785a908160784041818d0116024c60b94ff0112307a049c019025212c459f94df2329022e7068f0704363bda041c1e301223832021c009006605bc021810d01de102c035c111221e02740034043801604a40578009006605bc2d48c0f02a203bc0eb804306be0b9c3c1878902e21f4c285854100d2298c0c686ed182d010e0eb840e8073002c00c816312761a04a65909e803300cc0b78683059a0d34102818f02ca191c15c92c528c10026005946b02c600640c6842702b208449ba845500661a0c2b18369040a1ef48f78009008209b2004c00b02c600cc00c818d02b20844a35845526ea158c1028129015e04149fd80391272002201cc00b0d0600640c6946b02c60564108833b019600cc21380ef1e4a4fec22a93750ac6081409480af020a05bc2d49273001e012487d80388033002c0b1946b26ea001e005816f0d06001c00c4041801604a40b181f08067002c172816f02ca0a742ce81591ffd009e0ac81268047058c005401f82c6081a00ec1550bc6140c0f7401982b242ca00bd25d0221004605581530385003e4328116801b0074077400b8016020c34881030046167c0068133094e0874148400d8046002c2cf91291bae003404186910d32010400781bd051e0044080809d0065004600580830d22008c2cf80410d32003400781bd1bae040c0088cf302b60872008c00b0046375c2cf804101061a64348800d05e2003c0de80b70b06172c4b191fb0206003409d400f8536))) (q (ReplayFast.packedGroup 6 0x5c00d866103d631ec187946b02a22c645184025800e004400d80ef00760094187800528d6299c8ce8b348077006c00880ef28d630aca3581eb0b5a04a405794ff01110096003946b03ba0c3c0778b350b5a3a746134011800e159400d80ef004a0014082810d004600ec0208927007e257c284830f002209f404c81b903120bec96681af06f500fe00d80ef03d616b427a803e8083001c01181eb0b5a17b496790f30fc624ec3b5830f05ae0f644af403b800e008c00d8025021a03bc2d6867b00760c3c56e895a8077010400b86610046006c012810d01de07ac49d803b18f61d9ca07806c8083001c01281050082142413e809903320622020c0170cc2008c00d8025021a03bc0f585ad008224ec01d8c7b0ece04bc3e488068083005c33d801b004a043407781eb0b5a0b3402082250bc6204402a832509da017a020d46b015e19ec0118add17ba2562003c007000500fe2f58088807b008c4ca4025803603bc2d681eb24c2154c002803d1ca2321c3308024807b006c21180ee804b1f9c00b858e803f51ac60b8c79025249f462b401b81de006c001803f01a22c0200dc03d003600bc57d401b80362bcc094801f002e2c3a00fd46b0082006c57981290b0e00f457d8ad9004a008c00f89328083006c57981290b0e01045878017004624cc01cc1e3007206a48dc8e7e80733fe441d8e4e803700e4a3580430b0e010400d86a50cc2005c0118933099e119456c8aa5003e0db40a594728087010c2c380458b96000a021c02f007d0106001803f28d602740119051126500fe57d803d8002006c01e8a2916322c0201ed46b0072000c0038ad9007a005c5808041007e13b41b7403fa8d62b640018007042203a42d4803e808351ac56c8003000e005c580821101d216a456484f5007f433c583403d800200e401e8aa500362c043308464807b2c1ca358ad90006001c1878ac9072a16a4352922519aa10141e7822b06ee05cc62f809e807300145874037819e000a018c50d1819007e001809d0be6078c03880e1002b184473f400b80060f2400540038046025400f816f000624cc4ca8015124603bc10381e7065a042449d4015a8d600542f9800302de265433d897f12d202bc499801f131a0cc44ad9421019a24ec01c802f00f9007e001812a802b51ac0b78003126626544b48985073e00544ad92b709ea026a00ac003130a0e7c0778015040e07b40008458802b51ac0018985126605bc4ca839f0cf604ac2fa82db127608940578011020a0a1c87d40118bea02642848189043a0524a61922080070254a3580110cf6000c00f810d0caa02bc00a8b8f00810056a35801f000604340a88067015e004433d8031182e17cc1988015166241f40664031a8d603bc057867b02a219540f5876516620b340188825064a0c7402f815d0a1a02b2018d46b01f50046a358003003e04340b78c2a800751ac56c800302de0044587818b0035004604a8af30962000c192816f059a0c7401f8b0e800751ac09c809515e62b6407784b10006078c008800101d5000e000946b012a02bc579816f161e2b64258802f15f604e40778b010b5a23240ec80028023011c0088e7c803f51ac00f816f01de2c3c56c801b00622a9401b81e300e24f445d54037a8d605bc587801b064e19ec6c38095015e209401792ec806351ac00f8ad902de2c3c01b82cd012a2bcc2588ed7006100dea358095015e007ca35816f161e19ec00d8d87145203bc04690c080630cac018803680730cac16680378d0e0c040b98365068a02a2018d46b015e04e41888173006e061a00fd46b003e19ec04a80af006200e4077802f0056305c0f593ad21f500ae258802b1dae01e428583010e36371c2554039806202540778021a8d6024405781e30026051c09a871b0e3e2f943b1878900422f2416e81e1037100c604a801f0cf600c401c804e806351ac0778c0f015e00c407a809103d600bc62b4039a8d602540778c0f015e00e401e8c57072e043a01ec09506624c4201cc095005e4c0c631401fa8d600e404a80af027205bc0778c2b18d612c403c80130f06078c1af802f2942089c00f403982de0172018c0770c5a18bc8bd402598ce006a00bc025000e16a42fd85870d4a19ec5838017013a03bc076807303d62c64548876523ce00f200bc0310bf62c1c00b80250b5203b40778a9103c60aa40f382290e861e1c1af403180461d7a00bc0230b0e1a948ba8587004a00c40218039004617ec077946b002d00e62c38025008603bc0f180388087008c003806f0156038c22491b900fe0de44d3816a807300c42fd8b070046180430185870bf200e40b384a9161651ac70d9375032638340d2810d020e4974739816d02322f1a01cd46b00e2161c99c4031806217ec01280ef064a001c2d485870d4a19ec07691e700720274039815f152200f6a358c2315ba09f406f4039a8d6008c4c681e3160e03b41928c23021a00e45488ea7286500e603880070b0e05ac4d384e9002500c62fd802501de0c9458380230d4a0b24076898d14ee2a441ad8bf10062035c04e946b184613d4189807107e900c62f590f2804b00940778031073251ac2fd85870046308c4de898d021a078c01c81e108920b74707876908961ec41db8bf0807303bc4c681e30732161c2168e2f03ce48cc5484031805e0092001c50b0a1a) (q (ReplayFast.packedGroup 5 0x1e0c1ae800f18de00743be4013801a006c07787630eb60b7495d81eb03ce004c54040178002140c27684f50696034c0ba8b20802b0024005800918ba0054085800500360434015401580120042002c009000a3202009c00108a64972008c0231311003e3f48c80801b00bc000c0230002000c06880091312003c000800301a203bc00481e3001601c421487af036200340658e4e801f000400180d10012317400080230006034400d80ef0012002c4c4810d004100060008044801751ac60f4007803604fc00580ef0006001c2d4830f00a63a74076400ba8d604fc0a8801b029e03bc092810d00510026008800b027e51ac005815101de00bc0048331029e0c4c01180290f5e078c0388e688017008c007800b003600240088007000a161c00180450c2201cc00a8013003d0056003827d07961c52009d2bb0026018c27a8be88027001463a865500f61d6c0988c71168a20c417e400f8066002ea358005001200bc005800f00260cc4921845b004e0e244bf40138be600bc00280e10b0e06c430891750e29003ea35800b001217cc01780050b0e01c404880e10362516c850400b801217cc017800b01de00bc00d8009001e078c00285870026005c01787af0029004ea3580af005e078c0098c2a801f00144ca946b000e003c057802f12d225fc1988429134e256c921832b062600c2007c5f3005e002e07087110361002600280091532006c008800901de008c002820f03ce51ac00185a9005a31e401e82dd005e1d9c0f1934c801303bc0038025002e1a9433d858700360024007802f0046002c1208325064e006449d9427059a0db4a7c84ed0162248a00cc0710071002e017858703a2002c00c81e30029003e00480250022006c01181fd00660434007403380222612007c01b001e0212004c033004a005c00d8023001204340954009a8d6032c0178587003600d40f081e700da01c40f1800b001239fc792845515e100d6095946b019600bc03881e300160024716845517f645b46614033802204fa012c0ef28d600d40128b31000e51ac0a880170d4a00442c394270222279c0658033172d00d6a35815100360c9c5cf8a62804b006c6ad8035004a51ac3e64035a8d6343c00d4025a8d6054400b866118f619ec0198241064a2cc453182cd016213bc02f4011a8d6004401a94ff28d600440a88025002e006c33080ef03d631ec2d680350cf6015c3be87d905a6412c3e282c700762f1c0268b1c807751aca6d85eb002e022440884ef02f500d6077800728d600440a88025002e198400d85ad03d631ec01d830f04fa2cbc9078d8d064a0f3c01a403b800e51ac0088151004a) (ReplayFast.packedGroup 1 0x200dc004800b002200340048653002a000c07785a9000a1a9433d801b000e043486880170026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40865 : (runProg 6 (evenMask 217) (s40865,get4 s40865 0) p40865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s40865 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R (R Z7743 u28 28) u98 98),(R u1 Z4 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5176 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1945,(R Z5764 u117 117),Z1945,Z1945⟩,⟨Z2842,Z6726,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4311 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5298,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,(R (R Z5867 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6881,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4723 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1439,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1439,Z1439⟩,⟨(R u126 Z2388 126),Z6152,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3386,(R Z7118 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z687 78),Z4887,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5653,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2610 u98 98),Z6472,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3614,Z7520,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R Z7787 u108 108),(R u65 Z30 65)⟩,⟨Z982,(R Z5200 u90 90),Z982,Z982⟩,⟨(R u7 Z1981 7),Z5782,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2936 57),Z6777,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4459 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1177,(R Z5333 u90 90),Z1177,Z1177⟩,⟨(R (R Z2188 u98 98) u108 108),Z5968,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u126 Z3207 126),Z6900,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4780 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1498 u94 94),Z5537,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2430,(R Z6220 u108 108),Z2430,Z2430⟩,⟨Z3439,(R Z7217 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z742 71),(R Z5065 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z5686,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨Z2652,(R Z6519 u108 108),Z2652,Z2652⟩,⟨Z3689,(R Z7578 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4047,(R Z7851 u108 108),(R u65 Z63 65)⟩,⟨Z1070,Z5245,Z1070,Z1070⟩,⟨Z2030,Z5827,Z2030,Z2030⟩,⟨(R u121 Z2958 121),(R Z6819 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4565,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5363 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2264 u43 43),Z6010,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u126 Z3293 126),(R Z6972 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z561,Z4827,Z561,Z561⟩,⟨(R u91 Z1585 91),Z5570,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6292,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3510,Z7314,Z3510,Z3510⟩⟩,⟨⟨(R u80 Z804 80),(R Z5105 u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1837,Z5709,Z1837,Z1837⟩,⟨Z2694,Z6580,Z2694,Z2694⟩,⟨Z3739,Z7625,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z165,Z4228,Z165,Z165⟩,⟨Z1108,(R Z5273 u117 117),Z1108,Z1108⟩,⟨(R Z2080 u120 120),Z5846,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3029 57),(R Z6848 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4647,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u91 Z1369 91),(R Z5391 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2344,(R Z6064 u28 28),Z2344,Z2344⟩,⟨Z3341,Z7040,Z3341,Z3341⟩⟩,⟨⟨(R Z620 u14 14),Z4861,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1637,(R (R Z5614 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u121 Z2548 121),Z6408,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,Z7383,Z3563,Z3563⟩⟩,⟨⟨Z864,(R Z5146 u84 84),Z864,Z864⟩,⟨Z1899,(R (R Z5735 u56 56) u120 120),Z1899,Z1899⟩,⟨Z2745,Z6669,Z2745,Z2745⟩,⟨Z3782,(R Z7692 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R Z7754 u28 28),(R u1 Z12 1)⟩,⟨(R Z942 u27 27),(R Z5181 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1953,Z5768,Z1953,Z1953⟩,⟨(R Z2849 u56 56),(R Z6740 u98 98),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z270,Z4383,Z270,Z270⟩,⟨(R u7 Z1148 7),Z5302,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2149,(R Z5871 u117 117),Z2149,Z2149⟩,⟨(R u62 Z3181 62),Z6887,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z450,(R (R Z4752 u84 84) u90 90),Z450,Z450⟩,⟨Z1461,(R (R Z5413 u90 90) u117 117),Z1461,Z1461⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6164,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3413,(R Z7132 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4895 u56 56) u120 120),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1717,Z5664,Z1717,Z1717⟩,⟨Z2620,Z6486,Z2620,Z2620⟩,⟨Z3618,(R (R Z7527 u28 28) u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3878,(R Z7806 u98 98),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z996 u28 28),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1993 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R Z6798 u98 98),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z311 7),Z4515,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1193,(R Z5346 u90 90),Z1193,Z1193⟩,⟨(R u107 (R u99 Z2233 99) 107),Z5980,(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3231,Z6919,Z3231,Z3231⟩⟩,⟨⟨(R Z515 u43 43),(R Z4787 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1562,Z5543,Z1562,Z1562⟩,⟨Z2435,Z6240,Z2435,Z2435⟩,⟨Z3446,(R Z7234 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5069 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R (R Z5690 u56 56) u120 120),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2666,Z6528,Z2666,Z2666⟩,⟨Z3707,Z7587,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4139 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),Z5258,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2053 u56 56),(R (R (R Z5832 u56 56) u117 117) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2962 121),(R Z6829 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z334,(R (R Z4577 u56 56) u120 120),Z334,Z334⟩,⟨(R u57 Z1242 57),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2308,Z6020,Z2308,Z2308⟩,⟨(R u126 Z3306 126),Z6980,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z574,Z4839,Z574,Z574⟩,⟨(R u91 Z1590 91),(R (R (R Z5581 u56 56) u117 117) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u80 Z2490 80),Z6359,(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3521,(R Z7335 u98 98),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1854 99),(R (R Z5714 u56 56) u120 120),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6594,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3756,Z7638,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4244 u56 56) u120 120),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1115,Z5285,Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6859 u98 98) u108 108),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4665,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1375 91),(R Z5395 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2348,Z6084,Z2348,Z2348⟩,⟨Z3355,Z7082,Z3355,Z3355⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4865 u56 56) u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u80 Z1642 80),(R (R Z5629 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2579,Z6416,Z2579,Z2579⟩,⟨Z3569,(R Z7491 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z877,(R Z5152 u84 84),Z877,Z877⟩,⟨(R Z1920 u117 117),(R (R Z5740 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2781 62),Z6688,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3789,(R Z7696 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R (R Z7759 u28 28) u108 108),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),(R Z5186 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1966,Z5772,Z1966,Z1966⟩,⟨(R (R Z2872 u117 117) u120 120),Z6750,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u78 Z288 78),Z4404,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1163 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,Z5930,Z2159,Z2159⟩,⟨(R u126 Z3195 126),(R Z6891 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4766 u84 84),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1471 u30 30),(R Z5417 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2415,Z6184,Z2415,Z2415⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z720 7),(R Z4900 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,(R Z5668 u117 117),Z1724,Z1724⟩,⟨Z2635,(R Z6494 u28 28),Z2635,Z2635⟩,⟨Z3635,Z7534,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R (R Z7813 u98 98) u108 108),(R u1 Z38 1)⟩,⟨Z1041,Z5225,Z1041,Z1041⟩,⟨(R u71 Z2012 71),Z5818,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2945 57),Z6805,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4528,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1203,(R Z5352 u90 90),Z1203,Z1203⟩,⟨Z2255,Z5988,Z2255,Z2255⟩,⟨(R Z3235 u64 64),Z6929,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4795 u90 90) u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1574 u27 27),(R (R Z5548 u56 56) u120 120),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2441,Z6252,Z2441,Z2441⟩,⟨Z3489,(R Z7252 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u80 Z791 80),(R (R Z5075 u84 84) u90 90),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1829,Z5696,Z1829,Z1829⟩,⟨Z2675,(R Z6548 u28 28),Z2675,Z2675⟩,⟨Z3713,(R Z7592 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5264 u117 117),Z1082,Z1082⟩,⟨Z2061,(R (R Z5836 u56 56) u120 120),Z2061,Z2061⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6837,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),Z4624,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5375 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2319,Z6032,Z2319,Z2319⟩,⟨Z3321,(R (R Z6993 u28 28) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z580,Z4847,Z580,Z580⟩,⟨Z1595,(R (R Z5585 u56 56) u120 120),Z1595,Z1595⟩,⟨Z2507,Z6368,Z2507,Z2507⟩,⟨Z3528,Z7347,Z3528,Z3528⟩⟩,⟨⟨(R u65 Z845 65),(R Z5125 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,Z5726,Z1879,Z1879⟩,⟨Z2722,(R (R Z6614 u98 98) u108 108),Z2722,Z2722⟩,⟨Z3760,(R Z7649 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,(R Z4271 u90 90),Z194,Z194⟩,⟨(R Z1126 u94 94),Z5290,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2115 121),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3118 u108 108) u123 123),Z6872,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4683 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5399 u90 90) u117 117),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u62 Z2360 62),Z6104,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z7096,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z632 78),Z4877,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u80 Z1652 80),(R Z5639 u117 117),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2585,(R Z6436 u108 108),Z2585,Z2585⟩,⟨Z3593,Z7500,Z3593,Z3593⟩⟩,⟨⟨Z887,(R Z5165 u84 84),Z887,Z887⟩,⟨Z1925,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1925,Z1925⟩,⟨(R u126 Z2815 126),Z6702,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3805,(R (R Z7708 u98 98) u108 108),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R (R Z7765 u28 28) u108 108),(R u65 Z22 65)⟩,⟨Z974,(R (R (R Z5190 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨Z1974,Z5777,Z1974,Z1974⟩,⟨(R Z2876 u120 120),Z6759,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u78 Z293 78),Z4416,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1171 71),(R (R Z5311 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5956,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u126 Z3201 126),Z6896,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z473 78),Z4774,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1487,Z5524,Z1487,Z1487⟩,⟨(R Z2426 u43 43),(R Z6196 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3430,Z7166,Z3430,Z3430⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5059 u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1734,Z5680,Z1734,Z1734⟩,⟨Z2643,(R Z6504 u98 98),Z2643,Z2643⟩,⟨Z3663,(R Z7562 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4033 u117 117),(R Z7838 u108 108),(R u1 Z42 1)⟩,⟨Z1050,Z5234,Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z5822,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),Z6813,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4544 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R (R Z5359 u90 90) u117 117),Z1210,Z1210⟩,⟨Z2259,Z5996,Z2259,Z2259⟩,⟨(R Z3260 u123 123),Z6957,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z546,(R Z4822 u117 117),Z546,Z546⟩,⟨Z1581,(R (R Z5563 u56 56) u120 120),Z1581,Z1581⟩,⟨Z2451,Z6272,Z2451,Z2451⟩,⟨Z3503,Z7278,Z3503,Z3503⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1833,(R Z5704 u117 117),Z1833,Z1833⟩,⟨Z2682,(R Z6562 u28 28),Z2682,Z2682⟩,⟨Z3733,(R Z7596 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z161,Z4197,Z161,Z161⟩,⟨(R Z1102 u30 30),Z5269,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2074,Z5841,Z2074,Z2074⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6844 u28 28) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4637 u56 56) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5379 u56 56) u90 90) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2334,Z6052,Z2334,Z2334⟩,⟨Z3328,(R Z6999 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z589 80),(R Z4855 u117 117),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1606,(R Z5604 u117 117),Z1606,Z1606⟩,⟨(R u121 Z2535 121),Z6394,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R Z7360 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R Z5140 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5731,Z1894,Z1894⟩,⟨Z2740,Z6656,Z2740,Z2740⟩,⟨Z3775,(R (R Z7663 u98 98) u108 108),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4296 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5294 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5861 u56 56) u120 120),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3124,Z6877,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4700 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5404 u90 90) u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u126 Z2380 126),Z6124,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3380,Z7107,Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4883,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u1 Z1668 1),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2593,Z6452,Z2593,Z2593⟩,⟨Z3609,(R Z7512 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5172 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1929,(R (R Z5751 u56 56) u120 120),Z1929,Z1929⟩,⟨Z2825,Z6713,Z2825,Z2825⟩,⟨Z3818,(R Z7729 u108 108),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R (R (R Z7744 u28 28) u98 98) u108 108),(R u1 Z5 1)⟩,⟨Z917,(R Z5177 u84 84),Z917,Z917⟩,⟨Z1948,(R (R Z5765 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2843,Z6734,Z2843,Z2843⟩⟩,⟨⟨Z247,Z4371,Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5299 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2141,Z5868,Z2141,Z2141⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6883,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z436,(R (R Z4724 u56 56) u120 120),Z436,Z436⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5410 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6156 u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3388,Z7119,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R Z4890 u117 117),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5656,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2611 u98 98),Z6476,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3615,Z7521,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R Z7792 u108 108),(R u65 Z31 65)⟩,⟨Z983,(R Z5201 u90 90),Z983,Z983⟩,⟨(R u7 Z1986 7),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z6793,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4464,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1182,(R (R Z5336 u90 90) u117 117),Z1182,Z1182⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5974,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6909 u98 98),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4781 u56 56) u120 120),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1499,(R Z5538 u117 117),Z1499,Z1499⟩,⟨(R u107 Z2432 107),Z6224,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3441,Z7222,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R Z5066 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5687,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u99 Z2655 99),(R Z6520 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3690,Z7583,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4121 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),Z5248,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2041,(R (R Z5829 u56 56) u120 120),Z2041,Z2041⟩,⟨(R u121 Z2959 121),(R Z6821 u98 98),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4567,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5365 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2266 u43 43),Z6012,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u126 Z3294 126),Z6973,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4834 u117 117),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u91 Z1586 91),(R Z5573 u117 117),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6352,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3512,(R Z7322 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u80 Z809 80),(R Z5107 u84 84),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1838,Z5710,Z1838,Z1838⟩,⟨Z2695,Z6584,Z2695,Z2695⟩,⟨Z3741,(R Z7628 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z166,(R Z4239 u117 117),Z166,Z166⟩,⟨Z1109,(R (R Z5274 u56 56) u120 120),Z1109,Z1109⟩,⟨(R Z2081 u120 120),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3071,(R Z6852 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),Z4648,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u91 Z1370 91),(R Z5392 u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨Z3351,Z7042,Z3351,Z3351⟩⟩,⟨⟨(R Z621 u14 14),Z4862,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u80 Z1638 80),Z5615,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2556 u117 117),(R Z6409 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3564,(R Z7388 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z866,(R Z5149 u84 84),Z866,Z866⟩,⟨Z1902,Z5736,Z1902,Z1902⟩,⟨Z2772,Z6672,Z2772,Z2772⟩,⟨Z3783,(R (R Z7693 u28 28) u108 108),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R (R Z7755 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R Z943 u27 27),(R Z5182 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1954,Z5769,Z1954,Z1954⟩,⟨(R Z2850 u56 56),Z6743,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z271 u14 14),Z4391,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u7 Z1149 7),(R (R Z5304 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R (R Z5872 u56 56) u120 120),Z2151,Z2151⟩,⟨(R u62 Z3182 62),Z6888,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z454,(R Z4754 u84 84),Z454,Z454⟩,⟨Z1464,(R (R Z5414 u90 90) u117 117),Z1464,Z1464⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3415,(R Z7135 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z705,Z4897,Z705,Z705⟩,⟨Z1718,Z5665,Z1718,Z1718⟩,⟨Z2626,Z6488,Z2626,Z2626⟩,⟨Z3619,(R Z7528 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z35,Z3879,(R Z7809 u98 98),Z35⟩,⟨Z1023,(R Z5206 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R (R Z5787 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2942 57),Z6801,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4516,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1194,(R (R Z5348 u90 90) u117 117),Z1194,Z1194⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z5982,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨(R Z3232 u64 64),Z6920,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4789 u90 90),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1563,Z5544,Z1563,Z1563⟩,⟨(R u107 Z2438 107),Z6244,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3447,(R Z7240 u98 98),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5691,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2668,Z6532,Z2668,Z2668⟩,⟨Z3708,(R Z7588 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4167 u84 84),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1076,Z5260,Z1076,Z1076⟩,⟨(R Z2055 u56 56),(R Z5833 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2963 121),(R Z6831 u98 98),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4579 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5371 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,Z6022,Z2310,Z2310⟩,⟨(R Z3315 u120 120),(R Z6984 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z575,Z4842,Z575,Z575⟩,⟨(R u91 Z1591 91),(R Z5582 u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u80 Z2495 80),Z6360,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3522,Z7337,Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R Z5114 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1863,Z5715,Z1863,Z1863⟩,⟨(R (R Z2715 u84 84) u120 120),Z6596,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3757,(R Z7639 u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4248,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1121,Z5286,Z1121,Z1121⟩,⟨(R u57 Z2100 57),(R (R Z5851 u56 56) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6860 u98 98),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,Z4667,Z387,Z387⟩,⟨(R u91 Z1379 91),(R Z5396 u90 90),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u62 Z2351 62),Z6092,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z7083,Z3357,Z3357⟩⟩,⟨⟨(R u78 Z628 78),Z4866,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u80 Z1649 80),Z5630,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2581,Z6428,Z2581,Z2581⟩,⟨Z3570,Z7496,Z3570,Z3570⟩⟩,⟨⟨Z879,(R (R (R Z5154 u56 56) u84 84) u120 120),Z879,Z879⟩,⟨(R Z1921 u117 117),(R (R Z5744 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2789 62),(R Z6692 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3800,(R Z7697 u98 98),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,(R Z7761 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z1971 u98 98),Z5773,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2873 u117 117) u120 120),Z6751,(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨Z289,(R Z4408 u117 117),Z289,Z289⟩,⟨(R u71 Z1165 71),(R Z5308 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2160,Z5947,Z2160,Z2160⟩,⟨(R u126 Z3197 126),Z6892,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4768 u90 90),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1472 u30 30),Z5513,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2417,Z6188,Z2417,Z2417⟩,⟨Z3425,(R Z7163 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4901 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R (R Z5669 u56 56) u120 120),Z1726,Z1726⟩,⟨(R Z2637 u35 35),(R Z6496 u28 28),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3637,(R Z7541 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R (R Z7814 u98 98) u108 108),(R u1 Z39 1)⟩,⟨Z1044,Z5227,Z1044,Z1044⟩,⟨(R u71 Z2013 71),(R Z5819 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),Z6807,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4536,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u56 56),(R Z5353 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2256,(R Z5990 u28 28),Z2256,Z2256⟩,⟨Z3247,Z6930,Z3247,Z3247⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1578 u27 27),Z5549,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2443,(R Z6256 u28 28),Z2443,Z2443⟩,⟨Z3498,(R Z7255 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R Z5078 u84 84) u90 90),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1830,(R (R Z5699 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2676,(R Z6552 u28 28),Z2676,Z2676⟩,⟨Z3715,(R (R Z7593 u28 28) u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4180 u56 56) u84 84) u120 120),Z141,Z141⟩,⟨Z1088,(R (R Z5265 u56 56) u120 120),Z1088,Z1088⟩,⟨Z2067,Z5837,Z2067,Z2067⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6838,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),Z4627,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R Z5376 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,Z6036,Z2320,Z2320⟩,⟨Z3322,(R Z6995 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z583 80),Z4849,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u91 Z1597 91),Z5586,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2509 57),(R Z6370 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z7348,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z847 65),(R Z5128 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z5728 u117 117),Z1885,Z1885⟩,⟨Z2723,(R Z6620 u98 98),Z2723,Z2723⟩,⟨Z3762,(R Z7650 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),Z5291,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5858 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z6874 u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4684 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u62 Z2362 62),Z6108,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,(R Z7097 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z635 78),(R Z4879 u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1654 u94 94),(R (R Z5640 u56 56) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2586,Z6440,Z2586,Z2586⟩,⟨Z3595,(R Z7502 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z897,(R (R Z5168 u84 84) u117 117),Z897,Z897⟩,⟨Z1926,(R Z5748 u117 117),Z1926,Z1926⟩,⟨(R u126 Z2816 126),Z6708,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3806,(R Z7723 u108 108),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7766 u28 28),(R u65 Z23 65)⟩,⟨Z976,(R (R (R Z5191 u56 56) u84 84) u120 120),Z976,Z976⟩,⟨(R Z1975 u98 98),Z5778,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2877 u117 117),(R Z6760 u108 108),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z296,Z4419,Z296,Z296⟩,⟨(R u71 Z1172 71),Z5312,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2185 u108 108),Z5960,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3202 126),(R Z6897 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4776,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1495 u94 94),(R (R Z5529 u56 56) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2427 u43 43),Z6200,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3433,(R Z7168 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5060 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1735,(R Z5683 u117 117),Z1735,Z1735⟩,⟨(R u99 Z2645 99),Z6512,(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3665,Z7566,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4035 u117 117),(R Z7844 u108 108),(R u1 Z44 1)⟩,⟨Z1051,Z5241,Z1051,Z1051⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5823,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2951 121),(R Z6814 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4549,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1222,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1222,Z1222⟩,⟨Z2260,(R Z5998 u98 98),Z2260,Z2260⟩,⟨Z3261,(R Z6961 u28 28),Z3261,Z3261⟩⟩,⟨⟨Z548,(R (R Z4823 u56 56) u120 120),Z548,Z548⟩,⟨Z1582,Z5565,Z1582,Z1582⟩,⟨Z2454,Z6276,Z2454,Z2454⟩,⟨Z3505,(R Z7283 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z5086 u84 84) u90 90),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1834,(R (R Z5705 u56 56) u120 120),Z1834,Z1834⟩,⟨Z2686,(R Z6564 u28 28),Z2686,Z2686⟩,⟨Z3735,(R Z7607 u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z162,Z4199,Z162,Z162⟩,⟨Z1103,Z5270,Z1103,Z1103⟩,⟨(R Z2077 u120 120),Z5842,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4639 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R Z5380 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2336,Z6056,Z2336,Z2336⟩,⟨Z3331,Z7003,Z3331,Z3331⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4856 u56 56) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5605 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),Z6400,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,Z7365,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R Z5141 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,Z5732,Z1895,Z1895⟩,⟨Z2741,(R Z6660 u108 108),Z2741,Z2741⟩,⟨Z3776,Z7676,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5295 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5862,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6878 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1426 91),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u126 Z2382 126),Z6128,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7108 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),Z4884,(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨(R u1 Z1677 1),(R Z5648 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2599,(R Z6456 u28 28),Z2599,Z2599⟩,⟨Z3610,(R Z7514 u98 98),Z3610,Z3610⟩⟩,⟨⟨(R Z913 u84 84),(R Z5173 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z5752,Z1931,Z1931⟩,⟨Z2836,(R Z6721 u28 28),Z2836,Z2836⟩,⟨Z3821,Z7732,Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R (R Z7746 u28 28) u98 98),(R u1 Z6 1)⟩,⟨(R Z938 u27 27),(R (R Z5179 u84 84) u117 117),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1949,Z5766,Z1949,Z1949⟩,⟨(R Z2847 u56 56),Z6735,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨(R Z268 u14 14),Z4379,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1145 7),(R (R Z5300 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2145,Z2145⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6884,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4727 u56 56) u120 120),Z440,Z440⟩,⟨Z1447,(R Z5411 u90 90),Z1447,Z1447⟩,⟨(R u126 Z2391 126),Z6160,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3390,Z7123,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R (R Z4891 u56 56) u120 120),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5660 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u98 98),(R Z6480 u108 108),(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3616,(R (R Z7523 u28 28) u98 98),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R Z7803 u98 98),(R u65 Z32 65)⟩,⟨Z986,(R Z5202 u90 90),Z986,Z986⟩,⟨(R u7 Z1987 7),(R Z5784 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z6795,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4475,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1183,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1183,Z1183⟩,⟨(R u107 Z2228 107),Z5976,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3211,Z6911,Z3211,Z3211⟩⟩,⟨⟨Z493,Z4782,Z493,Z493⟩,⟨Z1553,(R (R Z5539 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u107 Z2433 107),Z6226,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3443,(R Z7223 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R Z5067 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u99 Z1797 99),Z5688,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2658 99),Z6524,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3691,(R Z7584 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4123 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1073 u117 117),(R (R Z5255 u56 56) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2043,Z5830,Z2043,Z2043⟩,⟨(R u121 Z2960 121),Z6824,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4575 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5366 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2295,(R Z6015 u108 108),Z2295,Z2295⟩,⟨(R u126 Z3302 126),Z6976,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4835 u56 56) u120 120),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1588,(R (R Z5574 u56 56) u120 120),Z1588,Z1588⟩,⟨(R (R Z2480 u16 16) u64 64),Z6356,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3517,Z7326,Z3517,Z3517⟩⟩,⟨⟨Z811,(R Z5108 u84 84),Z811,Z811⟩,⟨(R u99 Z1850 99),Z5711,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨Z2700,(R Z6588 u108 108),Z2700,Z2700⟩,⟨Z3754,Z7632,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z182,(R Z4240 u117 117),Z182,Z182⟩,⟨Z1112,Z5275,Z1112,Z1112⟩,⟨(R Z2082 u120 120),(R Z5848 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3079,(R Z6857 u98 98),Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4651,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1372 91),(R (R Z5393 u90 90) u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2346,Z6077,Z2346,Z2346⟩,⟨Z3352,Z7048,Z3352,Z3352⟩⟩,⟨⟨(R Z623 u14 14),Z4863,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u80 Z1640 80),Z5626,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2560,(R Z6410 u28 28),Z2560,Z2560⟩,⟨Z3566,Z7390,Z3566,Z3566⟩⟩,⟨⟨Z869,(R Z5150 u84 84),Z869,Z869⟩,⟨Z1908,Z5737,Z1908,Z1908⟩,⟨(R u62 Z2777 62),Z6680,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3784,(R Z7694 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3858,(R Z7756 u28 28),(R u1 Z15 1)⟩,⟨(R u91 Z954 91),(R (R Z5183 u84 84) u117 117),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1959,(R Z5770 u117 117),Z1959,Z1959⟩,⟨Z2868,(R Z6744 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z286,Z4392,Z286,Z286⟩,⟨(R u71 Z1158 71),Z5305,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2154,Z5910,Z2154,Z2154⟩,⟨(R u62 Z3191 62),Z6889,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z456,(R Z4762 u84 84),Z456,Z456⟩,⟨(R Z1469 u30 30),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2404,Z6172,Z2404,Z2404⟩,⟨Z3417,(R Z7146 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1720,Z5666,Z1720,Z1720⟩,⟨Z2631,Z6492,Z2631,Z2631⟩,⟨Z3620,(R Z7529 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R Z7810 u98 98),(R u1 Z36 1)⟩,⟨Z1032,(R Z5207 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2007 71),Z5788,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2943 57),(R Z6802 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4523,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1196,Z1196⟩,⟨Z2253,Z5984,Z2253,Z2253⟩,⟨(R Z3233 u64 64),Z6923,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R Z4792 u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1568,Z5545,Z1568,Z1568⟩,⟨(R u107 Z2439 107),Z6246,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3449,Z7243,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5071 u84 84),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5692,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2670,(R Z6536 u28 28),Z2670,Z2670⟩,⟨Z3710,(R (R Z7589 u28 28) u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5261,Z1077,Z1077⟩,⟨Z2057,(R Z5834 u117 117),Z2057,Z2057⟩,⟨(R (R u121 Z2964 121) u123 123),Z6834,(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4580 u56 56) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5372 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2316,Z6028,Z2316,Z2316⟩,⟨Z3318,(R Z6988 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z577 80),Z4843,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u91 Z1592 91),(R Z5583 u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u80 Z2500 80),(R Z6362 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3524,Z7338,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z840 65),(R Z5121 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1870 u98 98) u108 108),Z5716,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6600,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3758,Z7641,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),Z4251,(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5288 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2102 57),Z5852,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6862 u98 98),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4680 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1381 91),(R Z5397 u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u62 Z2354 62),Z6094,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z7084,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z629 78),Z4867,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1650,(R (R Z5635 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2582,Z6432,Z2582,Z2582⟩,⟨Z3589,(R Z7497 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z882,(R Z5155 u84 84),Z882,Z882⟩,⟨(R Z1923 u117 117),Z5745,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2790 62),(R Z6694 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3801,Z7700,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7762 u28 28),(R u65 Z20 65)⟩,⟨Z971,(R (R Z5188 u84 84) u117 117),Z971,Z971⟩,⟨(R Z1972 u98 98),(R Z5775 u117 117),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6753,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4411 u56 56) u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1167 71),(R Z5309 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,Z5950,Z2161,Z2161⟩,⟨(R u126 Z3198 126),(R Z6893 u98 98),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u78 Z467 78),Z4771,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1484,(R (R Z5518 u56 56) u120 120),Z1484,Z1484⟩,⟨(R Z2423 u43 43),Z6192,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,Z7164,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4902 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1729,Z5670,Z1729,Z1729⟩,⟨Z2640,Z6500,Z2640,Z2640⟩,⟨Z3641,(R Z7557 u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R Z7815 u98 98),(R u1 Z40 1)⟩,⟨Z1046,(R Z5231 u117 117),Z1046,Z1046⟩,⟨(R u99 (R u71 Z2016 71) 99),(R (R Z5820 u56 56) u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4541 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),(R Z5355 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2257,(R Z5992 u28 28),Z2257,Z2257⟩,⟨(R Z3258 u123 123),Z6931,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4816,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R Z1579 u27 27),Z5550,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u107 Z2444 107),Z6260,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3500,(R Z7266 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z5080 u84 84) u90 90),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1831,Z5701,Z1831,Z1831⟩,⟨Z2680,(R (R Z6555 u28 28) u108 108),Z2680,Z2680⟩,⟨Z3729,(R Z7594 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z158,(R Z4187 u84 84),Z158,Z158⟩,⟨(R Z1098 u30 30),Z5266,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2069,(R Z5839 u117 117),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6840 u28 28) u98 98),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4632,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R Z5377 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2321,Z6040,Z2321,Z2321⟩,⟨Z3324,(R Z6996 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u80 Z584 80),Z4852,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u91 Z1598 91),(R (R Z5595 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 Z2512 57),Z6380,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,(R Z7349 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R Z5131 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R (R Z5729 u56 56) u120 120),Z1888,Z1888⟩,⟨Z2732,(R Z6622 u98 98),Z2732,Z2732⟩,⟨Z3763,(R Z7651 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4283 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),Z5292,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2119 121),(R Z5859 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3121 u108 108) u123 123),Z6875,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4696 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5401 u90 90),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u62 Z2365 62),Z6116,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,Z7102,Z3376,Z3376⟩⟩,⟨⟨Z651,(R (R Z4880 u56 56) u120 120),Z651,Z651⟩,⟨Z1659,Z5642,Z1659,Z1659⟩,⟨Z2587,Z6442,Z2587,Z2587⟩,⟨Z3596,(R Z7508 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z909,(R (R (R Z5169 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨Z1927,(R Z5749 u117 117),Z1927,Z1927⟩,⟨(R u126 Z2818 126),Z6710,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3808,Z7725,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R Z7767 u28 28),(R u65 Z28 65)⟩,⟨Z977,(R Z5195 u90 90),Z977,Z977⟩,⟨(R Z1976 u98 98),(R Z5779 u117 117),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u57 Z2933 57),(R Z6771 u98 98),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4420,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R Z5330 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5964,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u126 Z3204 126),Z6898,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4777,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1496 u94 94),Z5532,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u107 Z2428 107),Z6212,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3434,Z7182,Z3434,Z3434⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5062 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1736,(R (R Z5684 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2646,Z6514,Z2646,Z2646⟩,⟨Z3675,(R Z7568 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4036 u117 117),Z7846,(R u1 Z45 1)⟩,⟨Z1054,(R Z5243 u117 117),Z1054,Z1054⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5824 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2952 121),Z6816,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4551,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5361 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2261,(R Z6000 u98 98),Z2261,Z2261⟩,⟨(R Z3263 u123 123),Z6965,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z550,Z4824,Z550,Z550⟩,⟨Z1583,Z5566,Z1583,Z1583⟩,⟨Z2459,(R Z6280 u108 108),Z2459,Z2459⟩,⟨Z3506,Z7284,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z5087 u84 84) u90 90),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1835,(R (R Z5706 u56 56) u120 120),Z1835,Z1835⟩,⟨(R Z2689 u56 56),(R Z6568 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3737,(R (R Z7608 u98 98) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z163,Z4203,Z163,Z163⟩,⟨Z1105,Z5271,Z1105,Z1105⟩,⟨Z2078,(R (R Z5844 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u57 Z3019 57),(R Z6846 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4640 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5381 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2339,Z6058,Z2339,Z2339⟩,⟨Z3333,Z7024,Z3333,Z3333⟩⟩,⟨⟨Z599,Z4857,Z599,Z599⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5606,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6404,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z7372 u98 98),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5144 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5733,Z1897,Z1897⟩,⟨Z2743,Z6664,Z2743,Z2743⟩,⟨Z3778,(R Z7683 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z5296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6879 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1427 91),(R Z5406 u90 90),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6136,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3384,Z7113,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z683 78),(R Z4885 u117 117),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1678 1),(R (R Z5650 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2607 u98 98),Z6460,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3611,Z7517,Z3611,Z3611⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5174 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1935,Z5761,Z1935,Z1935⟩,⟨Z2837,(R Z6723 u98 98),Z2837,Z2837⟩,⟨Z3822,(R Z7736 u28 28),Z3822,Z3822⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R (R Z7747 u28 28) u98 98),(R u1 Z7 1)⟩,⟨Z940,(R (R (R Z5180 u56 56) u84 84) u120 120),Z940,Z940⟩,⟨Z1952,Z5767,Z1952,Z1952⟩,⟨(R Z2848 u56 56),Z6737,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z269 u14 14),Z4380,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2147,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2147,Z2147⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6885,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z443,(R Z4751 u84 84),Z443,Z443⟩,⟨Z1459,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1459,Z1459⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6162,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3412,(R Z7124 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z4893,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u65 Z1704 65),Z5662,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,⟨Z3617,(R Z7526 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R (R Z7804 u98 98) u108 108),(R u65 Z33 65)⟩,⟨Z989,(R (R Z5204 u90 90) u117 117),Z989,Z989⟩,⟨(R u7 Z1992 7),(R Z5785 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z6796 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4504 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1184,(R Z5339 u90 90),Z1184,Z1184⟩,⟨(R u107 (R u99 Z2230 99) 107),Z5978,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3228,Z6912,Z3228,Z3228⟩⟩,⟨⟨(R Z514 u27 27),Z4783,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1557,Z5541,Z1557,Z1557⟩,⟨(R u107 Z2434 107),Z6232,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3445,Z7232,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R Z5068 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5689 u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R Z2661 u123 123),Z6526,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3696,Z7586,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1074 u117 117),Z5257,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2052,Z5831,Z2052,Z2052⟩,⟨(R u121 Z2961 121),(R Z6825 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4576 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1235,(R (R Z5369 u90 90) u117 117),Z1235,Z1235⟩,⟨Z2299,(R Z6016 u108 108),Z2299,Z2299⟩,⟨(R u126 Z3303 126),(R Z6978 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4838,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1589,(R (R Z5578 u56 56) u120 120),Z1589,Z1589⟩,⟨(R u80 Z2489 80),Z6358,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3519,(R Z7333 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5111 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u99 Z1851 99),(R Z5713 u117 117),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2706,Z6592,Z2706,Z2706⟩,⟨Z3755,(R Z7633 u28 28),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R (R Z4243 u56 56) u120 120),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1114,Z5276,Z1114,Z1114⟩,⟨Z2083,(R Z5849 u117 117),Z2083,Z2083⟩,⟨(R Z3092 u64 64),(R Z6858 u98 98),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4663 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1373 91),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨Z3353,Z7057,Z3353,Z3353⟩⟩,⟨⟨Z625,(R Z4864 u117 117),Z625,Z625⟩,⟨Z1641,(R Z5628 u117 117),Z1641,Z1641⟩,⟨Z2576,(R Z6412 u28 28),Z2576,Z2576⟩,⟨Z3568,Z7490,Z3568,Z3568⟩⟩,⟨⟨Z875,(R Z5151 u84 84),Z875,Z875⟩,⟨Z1919,(R Z5739 u117 117),Z1919,Z1919⟩,⟨(R u62 Z2780 62),Z6682,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3786,(R Z7695 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3859,(R Z7757 u28 28),(R u1 Z16 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1960,(R (R Z5771 u56 56) u120 120),Z1960,Z1960⟩,⟨Z2869,Z6746,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z287 78),Z4399,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1161 71),Z5306,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z5918,Z2157,Z2157⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6890,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z460,(R (R (R Z4765 u56 56) u84 84) u120 120),Z460,Z460⟩,⟨(R Z1470 u30 30),(R (R (R Z5416 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2411,Z6180,Z2411,Z2411⟩,⟨Z3420,(R Z7147 u98 98),Z3420,Z3420⟩⟩,⟨⟨(R u7 Z719 7),(R Z4899 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1723,Z5667,Z1723,Z1723⟩,⟨(R Z2634 u35 35),(R Z6493 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3633,(R Z7530 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R Z7811 u98 98),(R u1 Z37 1)⟩,⟨Z1038,Z5224,Z1038,Z1038⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5817,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u57 Z2944 57),Z6804,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4524,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1199,(R Z5350 u90 90),Z1199,Z1199⟩,⟨Z2254,Z5986,Z2254,Z2254⟩,⟨(R Z3234 u64 64),Z6926,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R Z4793 u90 90),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1569,(R Z5547 u117 117),Z1569,Z1569⟩,⟨(R u107 Z2440 107),Z6248,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3488,(R Z7244 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z5072 u84 84),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1818,(R (R Z5695 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2674,(R (R Z6538 u28 28) u98 98),Z2674,Z2674⟩,⟨Z3712,(R Z7591 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4176 u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5262,Z1079,Z1079⟩,⟨Z2058,(R (R Z5835 u56 56) u120 120),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6835 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4587,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5374 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2318,Z6030,Z2318,Z2318⟩,⟨Z3320,Z6990,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4846 u56 56) u120 120),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1594,(R (R Z5584 u56 56) u120 120),Z1594,Z1594⟩,⟨(R Z2501 u108 108),(R Z6364 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3527,(R Z7345 u98 98),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5725,Z1871,Z1871⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6608 u98 98),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3759,(R Z7647 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),(R Z4263 u90 90),(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨(R Z1124 u94 94),(R (R Z5289 u56 56) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5854 u56 56) u120 120),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3115,Z6869,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4681 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1384 91),(R Z5398 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2356 62),Z6100,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,Z7090,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z631 78),Z4876,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u80 Z1651 80),Z5636,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2584,(R Z6435 u108 108),Z2584,Z2584⟩,⟨Z3591,Z7499,Z3591,Z3591⟩⟩,⟨⟨Z884,(R Z5156 u84 84),Z884,Z884⟩,⟨Z1924,Z5746,Z1924,Z1924⟩,⟨(R u62 Z2792 62),(R Z6700 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3803,(R Z7707 u98 98),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R (R Z7764 u28 28) u108 108),(R u65 Z21 65)⟩,⟨Z973,(R (R Z5189 u84 84) u117 117),Z973,Z973⟩,⟨(R Z1973 u98 98),(R (R Z5776 u56 56) u120 120),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6756 u98 98),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4412 u56 56) u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1169 71),(R (R Z5310 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2162,Z5954,Z2162,Z2162⟩,⟨(R u126 Z3200 126),Z6895,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z470,Z4773,Z470,Z470⟩,⟨Z1485,Z5519,Z1485,Z1485⟩,⟨Z2425,(R Z6194 u28 28),Z2425,Z2425⟩,⟨Z3428,Z7165,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z725 7),Z4903,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1732,Z5671,Z1732,Z1732⟩,⟨(R u99 Z2642 99),(R Z6502 u98 98),(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3661,Z7559,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,Z7835,(R u1 Z41 1)⟩,⟨Z1049,(R (R Z5232 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2948 57),(R Z6810 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4543 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),(R Z5356 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2258,Z5994,Z2258,Z2258⟩,⟨(R Z3259 u123 123),(R Z6955 u108 108),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4819,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 Z1580 91),(R Z5562 u117 117),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u107 Z2446 107),(R Z6264 u98 98),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3501,(R Z7267 u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z5081 u84 84) u90 90),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1832,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1832,Z1832⟩,⟨Z2681,(R Z6560 u28 28),Z2681,Z2681⟩,⟨Z3732,(R Z7595 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z160,(R Z4191 u90 90),Z160,Z160⟩,⟨(R Z1101 u30 30),Z5267,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2071,(R (R Z5840 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6843 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4636 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5378 u90 90) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,Z6048,Z2332,Z2332⟩,⟨Z3326,(R (R Z6997 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z586,Z4853,Z586,Z586⟩,⟨Z1603,Z5602,Z1603,Z1603⟩,⟨(R u57 Z2518 57),Z6392,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R Z7357 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5730,Z1893,Z1893⟩,⟨Z2735,(R Z6628 u98 98),Z2735,Z2735⟩,⟨Z3764,(R Z7662 u98 98),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5293,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5860 u56 56) u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3123 u108 108),Z6876,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4699 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z5402 u90 90),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u126 Z2377 126),Z6120,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3378,(R Z7103 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4881,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5644 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,Z6448,Z2590,Z2590⟩,⟨Z3608,Z7510,Z3608,Z3608⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5171 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1928,(R (R Z5750 u56 56) u120 120),Z1928,Z1928⟩,⟨(R (R Z2821 u117 117) u120 120),Z6712,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3809,(R Z7728 u108 108),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R Z7768 u28 28),(R u65 Z29 65)⟩,⟨Z980,(R Z5197 u90 90),Z980,Z980⟩,⟨Z1977,(R (R Z5780 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u57 Z2935 57),Z6774,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4431,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z5332 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2187 u98 98),Z5966,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 Z3205 126),Z6899,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z481,Z4778,Z481,Z481⟩,⟨(R Z1497 u94 94),Z5534,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2429,Z6216,Z2429,Z2429⟩,⟨Z3437,Z7210,Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5063 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1738,Z5685,Z1738,Z1738⟩,⟨(R u99 Z2649 99),Z6516,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3677,Z7572,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4039 u56 56) u120 120),(R Z7849 u108 108),(R u65 Z62 65)⟩,⟨Z1060,(R (R Z5244 u56 56) u120 120),Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R (R Z5825 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),Z6817,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4559,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5362 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2262,Z6008,Z2262,Z2262⟩,⟨(R u126 Z3291 126),(R Z6967 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z555,Z4825,Z555,Z555⟩,⟨(R u91 Z1584 91),(R (R Z5569 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2475 u64 64),Z6284,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3509,(R Z7288 u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u80 Z802 80),(R Z5104 u84 84),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1836,Z5707,Z1836,Z1836⟩,⟨(R Z2691 u56 56),(R Z6572 u98 98),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3738,(R Z7623 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z164,Z4215,Z164,Z164⟩,⟨Z1106,Z5272,Z1106,Z1106⟩,⟨(R Z2079 u120 120),Z5845,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3020 57),(R Z6847 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4645,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1368 91),(R Z5390 u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2342,Z6060,Z2342,Z2342⟩,⟨Z3337,Z7026,Z3337,Z3337⟩⟩,⟨⟨Z615,Z4858,Z615,Z615⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5611,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z6406,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7375 u98 98),Z3550,Z3550⟩⟩,⟨⟨Z859,(R (R (R Z5145 u56 56) u84 84) u120 120),Z859,Z859⟩,⟨Z1898,(R Z5734 u117 117),Z1898,Z1898⟩,⟨Z2744,Z6666,Z2744,Z2744⟩,⟨Z3780,(R (R Z7689 u28 28) u98 98),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5297,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R (R Z5866 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6880 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4716 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1430 91),(R Z5407 u90 90),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u126 Z2386 126),Z6148,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3385,(R Z7114 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4886 u56 56) u120 120),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5651 u56 56) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2608,Z6470,Z2608,Z2608⟩,⟨Z3613,(R Z7518 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1937,Z5762,Z1937,Z1937⟩,⟨Z2839,Z6725,Z2839,Z2839⟩,⟨Z3823,(R (R Z7742 u28 28) u98 98),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40865 ok40865)
