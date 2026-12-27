import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s37694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 57349) (lf 57349)) (node (lf 14966595743) (lf 1008892084880736284) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 8486484170782192386124) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070879) (lf 7305649324896429572116) (lf 14967070879) (lf 14967070879))) (node (node (lf 79791760533807327459983364) (lf 3359083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 1008908577555300392) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342723) (lf 134704134553680) (lf 112713432342723) (lf 112713432342723)) (node (lf 127008828350631) (lf 720660608680460314) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812111379) (lf 136348770959400) (lf 1812111379) (lf 1812111379)) (node (lf 130303739125901) (lf 112161729380396) (lf 130303739125901) (lf 130303739125901)) (node (lf 129207314768067) (lf 1044928581165465608) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007251) (lf 101166210547750) (lf 2007251) (lf 2007251))) (node (node (lf 88520954912905) (lf 7526974227183351070744) (lf 88520954912905) (lf 88520954912905)) (node (lf 169328347856916) (lf 128655075131446) (lf 169328347856916) (lf 169328347856916)) (node (lf 123159329751244) (lf 7305631306099873546252) (lf 123159329751244) (lf 123159329751244)) (lf 3195149))) (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 87046200935750735069642768) (lf 7084369465202851627036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1581121) (lf 136354877866086) (lf 1581121) (lf 1581121)) (node (lf 123709957996704) (lf 6494019607249497178132) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1400971) (lf 3252619) (lf 1400971) (lf 1400971)) (node (lf 100617059360931) (lf 13690830888) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217785703672605851654) (lf 5534689829625983565832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136355080077512) (lf 6494001599448057430048) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 29139004497941) (lf 119856096297012) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719399) (lf 8486511174787770613804) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 7674728314962298044424) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303956185273) (lf 127555698245674) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120407194837147) (lf 94568200896536) (lf 120407194837147) (lf 120407194837147)) (node (lf 855785096552530086) (lf 112162668904506) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14899789974) (lf 792710506137124876) (lf 14899789974) (lf 14899789974)) (lf 3162391))) (node (node (node (lf 4630585349) (lf 3293511) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453062808) (lf 126454307012636) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557105825) (lf 1103463281961631756) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007331) (lf 6051225692985136201750) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980775231620) (lf 83565568262151) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 1053965465221333032) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 6124994647185017716744) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071985919098699946) (lf 747687704002871332) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10256524826167014998022) (lf 12483387450) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819226791) (lf 13422362676) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 828743704692031500) (lf 7449747535) (lf 7449747535)) (node (lf 17181819070) (lf 127555160703024) (lf 17181819070) (lf 17181819070))) (node (node (lf 2214830101) (lf 8412535036313332006936) (lf 2214830101) (lf 2214830101)) (node (lf 1414164371814629418) (lf 8265060184905422045248) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245066907) (lf 828744804740546580) (lf 122610245066907) (lf 122610245066907)) (lf 3277089))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 1116987273641295912) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1103503965234642976) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1044931880639922198) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1433759) (lf 1053928084040663068) (lf 1433759) (lf 1433759)) (node (lf 8633913991695816810634) (lf 7379535393577343860780) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107132035209) (lf 720650713075810312) (lf 128107132035209) (lf 128107132035209)) (node (lf 131407411994799) (lf 7305793448880598712356) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13745439023113) (lf 15033171979) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879694508) (lf 8264979114614571089974) (lf 11879694508) (lf 11879694508)) (node (lf 16040845519) (lf 6051225687487578062860) (lf 16040845519) (lf 16040845519)) (node (lf 3293443) (lf 127557308186704) (lf 3293443) (lf 3293443))) (node (node (lf 846763051944411276) (lf 126454038577176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107357) (lf 119860189937736) (lf 12685107357) (lf 12685107357)) (node (lf 12913153249393756454942) (lf 6125039689778361270292) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162411)))) (node (node (node (node (lf 548869) (lf 3359031) (lf 548869) (lf 548869)) (node (lf 12819095703) (lf 6862963500321660567580) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 125358956118106) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018385) (lf 1044925283435839508) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 110511187370117) (lf 3539307) (lf 110511187370117) (lf 110511187370117)) (node (lf 125355399856260) (lf 981890277923356712) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713432342661) (lf 134705745281094) (lf 112713432342661) (lf 112713432342661)) (node (lf 1044962122311188646) (lf 6272640667264605274138) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10403094675) (lf 11543085067) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511117) (lf 119858310889516) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058123378647646346) (lf 7305703361494888349704) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1728691) (lf 1044939578295173158) (lf 1728691) (lf 1728691))) (node (node (lf 720660063086346376) (lf 9150287705672744402968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 8634058111277509328950) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794259) (lf 6272631652368769122316) (lf 1794259) (lf 1794259)) (lf 3326221))) (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 106113677910173) (lf 8412535038512355262492) (lf 106113677910173) (lf 106113677910173)) (node (lf 1441187619047604256) (lf 9150621008329054142554) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859683) (lf 7674638249566820237332) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 819750800901554310) (lf 14630469672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512067) (lf 6124985639985762959368) (lf 13490512067) (lf 13490512067)) (node (lf 1630363545429098538) (lf 828759099197227040) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10182836931263069331460) (lf 125351036878859) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 4228243499) (lf 1008906378532012084) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 891787498916200456) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105589) (lf 936849889374634032) (lf 2105589) (lf 2105589))) (node (node (lf 120409073868947) (lf 900803493190074392) (lf 120409073868947) (lf 120409073868947)) (node (lf 855784546461073558) (lf 125356808634426) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769369) (lf 891813890684928012) (lf 66526963769369) (lf 66526963769369)) (lf 3293463))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 8412724189696705167388) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 134705744805900) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 720658409657204758) (lf 1876069) (lf 1876069))) (node (node (lf 385035) (lf 819738698689216523) (lf 385035) (lf 385035)) (node (lf 90068884532267570048622602) (lf 864785690750517292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120437257) (lf 675614716802023432) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 765702102512386084) (lf 15906676941) (lf 15906676941))) (node (node (lf 100615582834835) (lf 12886040640) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622121) (lf 14630469684) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989319) (lf 7453151215494289850380) (lf 6375989319) (lf 6375989319)) (node (lf 2105593) (lf 15570763864) (lf 2105593) (lf 2105593))) (node (node (lf 88521223397517) (lf 105563317338136) (lf 88521223397517) (lf 88521223397517)) (node (lf 103916399648939) (lf 126456722931776) (lf 103916399648939) (lf 103916399648939)) (node (lf 122060489244826) (lf 6051225691885624573972) (lf 122060489244826) (lf 122060489244826)) (lf 3260709))) (node (node (node (lf 319495) (lf 3211615) (lf 319495) (lf 319495)) (node (lf 29140078370853) (lf 112155286732840) (lf 29140078370853) (lf 29140078370853)) (node (lf 13624729795) (lf 134702523777060) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 855766398478565398) (lf 1892455) (lf 1892455))) (node (node (lf 1140957193) (lf 100064886702120) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 7379562415175108132908) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 7231862342004387381256) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 7010555472807673069606) (lf 16040911023) (lf 16040911023))) (node (node (lf 48929945346057) (lf 15704612970) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466419) (lf 7527172402059630149686) (lf 1466419) (lf 1466419)) (node (lf 6510223439) (lf 828747003226963980) (lf 6510223439) (lf 6510223439)) (lf 3449251)) (node (node (lf 2214846487) (lf 8412724187497681911832) (lf 2214846487) (lf 2214846487)) (node (lf 864795044787617948) (lf 128656283091016) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101321435) (lf 7010483405318030360596) (lf 15101321435) (lf 15101321435)) (lf 3309867)))) (node (node (node (node (lf 286731) (lf 3359035) (lf 286731) (lf 286731)) (node (lf 35736342749209) (lf 8486276978811053899804) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911309487) (lf 125359358771296) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510288929) (lf 7010510426915794632724) (lf 6510288929) (lf 6510288929))) (node (node (lf 900803497552822404) (lf 3375473) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 56628003282983) (lf 1053947873035026472) (lf 56628003282983) (lf 56628003282983)) (node (lf 918844288368394372) (lf 134705745477726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608659657) (lf 7010528444612839030810) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 12013723795) (lf 1026915279751708679) (lf 12013723795) (lf 12013723795)) (node (lf 6936768500368374268044) (lf 128654404042796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921869) (lf 8781442887394336833544) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 891803991590617126) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635262088) (lf 837753097467265048) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101717107957927) (lf 7379562422871689527354) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569875) (lf 1044925282898968588) (lf 14698569875) (lf 14698569875)) (lf 3260687))) (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 106113677893785) (lf 105563585773596) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421857) (lf 1103466580228128776) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778806307) (lf 855765298966937620) (lf 6778806307) (lf 6778806307))) (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 15704342568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503794375) (lf 7010429355525432049672) (lf 15503794375) (lf 15503794375)) (node (lf 130307900137643) (lf 1044939577892519968) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 702645114753925252) (lf 12214951990) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449600047) (lf 900825483422728244) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 127552476348424) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007229) (lf 1071957878195994672) (lf 2007229) (lf 2007229))) (node (node (lf 8043618171440365453450) (lf 1026904284635496472) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184537) (lf 9150566947541339553850) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900407449987383320) (lf 7674737324360576057356) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 864785690750451752) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595480224) (lf 134702523662358) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 130307766132963) (lf 828753600967917590) (lf 130307766132963) (lf 130307766132963))) (node (node (lf 647215) (lf 85771235524636) (lf 647215) (lf 647215)) (node (lf 102815948431523) (lf 1026915279751774252) (lf 102815948431523) (lf 102815948431523)) (node (lf 128106595147973) (lf 6125012661583527231496) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 7231916400593078714404) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 13422911560) (lf 12282175639) (lf 12282175639)) (node (lf 3288703017) (lf 15704342580) (lf 3288703017) (lf 3288703017)) (node (lf 14027448519) (lf 1044916486805815308) (lf 14027448519) (lf 14027448519)) (node (lf 17249018049) (lf 1044943978355015748) (lf 17249018049) (lf 17249018049))) (node (node (lf 103914386186381) (lf 8265042148516679974936) (lf 103914386186381) (lf 103914386186381)) (node (lf 102816351084699) (lf 8634058116775067467840) (lf 102816351084699) (lf 102816351084699)) (node (lf 794715) (lf 828747003763834900) (lf 794715) (lf 794715)) (lf 3227943))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (node (lf 55528894308389) (lf 125351036878888) (lf 55528894308389) (lf 55528894308389)) (node (lf 15235375299) (lf 134705745002532) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012120989734) (lf 6051252716781923729434) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 2214731785) (lf 112159514787880) (lf 2214731785) (lf 2214731785)) (node (lf 1351106279510458404) (lf 8633941012189639344172) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385855918090) (lf 6494001586253917896712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 24696963120) (lf 792724799788285990) (lf 24696963120) (lf 24696963120))) (node (node (lf 48930482233353) (lf 1117012563684425818) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959873587) (lf 112162400469046) (lf 3959873587) (lf 3959873587)) (node (lf 5436416017) (lf 7674539165976971395084) (lf 5436416017) (lf 5436416017)) (lf 3383707)) (node (node (lf 4228112411) (lf 774704900767809564) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 9150566955237920948296) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 7674566191972782178324) (lf 1843423) (lf 1843423)) (lf 3440941)))) (node (node (node (node (lf 548899) (lf 3211583) (lf 548899) (lf 548899)) (node (lf 35736342700049) (lf 10469408796) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819325087) (lf 126459138850916) (lf 12819325087) (lf 12819325087)) (node (lf 123710025113761) (lf 7674593213570546450452) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 88859811084653856798556166) (lf 981894675969933352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026932878649892996) (lf 6051162634893771505672) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 136355080093924) (lf 6125057710773940551712) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 7748434236364146507923) (lf 105562444922932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709974640019669132) (lf 8486484153190006341676) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1071957875511640072) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161176) (lf 1044957170481479718) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85231410240267290920763402) (lf 1008889885857480728) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 101717107859607) (lf 109963645616186) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966907031) (lf 7010528436916257636364) (lf 14966907031) (lf 14966907031)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 864779649745649816) (lf 9150503880653881835548) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197744817) (lf 134702523547656) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 7674755343157132083220) (lf 15369789635) (lf 15369789635))) (node (node (lf 774704907278172292) (lf 85771235328007) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26940786647049) (lf 1035947767908483112) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 666607517547266056) (lf 1646665) (lf 1646665)) (node (lf 1071986469458690250) (lf 6272640672762163413028) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 85772108734596) (lf 1008906378532012043) (lf 85772108734596) (lf 85772108734596)) (node (lf 16040468655) (lf 1026926274868150324) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 6051198665889813790732) (lf 1695823) (lf 1695823)) (node (lf 17248936127) (lf 882802289893998640) (lf 17248936127) (lf 17248936127))) (node (node (lf 18143888236557) (lf 7527091320773662916632) (lf 18143888236557) (lf 18143888236557)) (node (lf 1116998273120780440) (lf 8265042170506912530496) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6107586587) (lf 5903633724897170210836) (lf 6107586587) (lf 6107586587)) (lf 3326235))) (node (node (node (lf 11074117765) (lf 3342675) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 981879282806915112) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 1103472079396962336) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132933) (lf 1044928582104989718) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1695883) (lf 10470121500) (lf 1695883) (lf 1695883)) (node (lf 129205167055019) (lf 100067101294636) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595147913) (lf 6051252706886319079432) (lf 128106595147913) (lf 128106595147913)) (node (lf 61030076833839) (lf 1044931881579446308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12282224791) (lf 14630838362) (lf 12282224791) (lf 12282224791)) (node (lf 4362477585) (lf 1117015860944044084) (lf 4362477585) (lf 4362477585)) (node (lf 14966972619) (lf 6051207673089068548108) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 936857580050448454) (lf 3195139) (lf 3195139))) (node (node (lf 103914386137229) (lf 8486421091800106762264) (lf 103914386137229) (lf 103914386137229)) (node (lf 846779546229620890) (lf 8043699260418551283784) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 794653) (lf 7674539170375017906196) (lf 794653) (lf 794653)) (lf 3408169))) (node (node (node (lf 22541666230281) (lf 3539301) (lf 22541666230281) (lf 22541666230281)) (node (lf 55528894275589) (lf 1008906378532012072) (lf 55528894275589) (lf 55528894275589)) (node (lf 97926681079912863791333380) (lf 134705745100848) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777095) (lf 7010483408616565243930) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5436088337) (lf 125351036780551) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 8043681230626878980140) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 7674593206973476683784) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 882806693175001126) (lf 974899) (lf 974899))) (node (node (lf 101715094462613) (lf 6346382606463792283672) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550824099) (lf 119858981978166) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 6272613637970259607564) (lf 123709085573321) (lf 123709085573321)) (lf 3260681)) (node (node (lf 6375858207) (lf 864776894657396764) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893935570990) (lf 125358016593996) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14967070927) (lf 6272631656766815633428) (lf 14967070927) (lf 14967070927)) (lf 3211569))))) (node (node (node (node (node (lf 90117) (lf 3424565) (lf 90117) (lf 90117)) (node (lf 10671579287) (lf 1026906483658653724) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 9150566957436944203852) (lf 106115691405487) (lf 106115691405487)) (node (lf 1827023) (lf 7453223277486374420500) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605864921497911300) (lf 3391851) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 94569074278532) (lf 1053944574500093992) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907571876035) (lf 134705074077790) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 6125057707475405668378) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5570207763) (lf 94567328546860) (lf 5570207763) (lf 5570207763)) (node (lf 103915728511141) (lf 8043699245025388494892) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 828759097586614280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 999900283486847014) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349909) (lf 85772107743256) (lf 101715631349909) (lf 101715631349909)) (node (lf 1387137825643986964) (lf 136351656640566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159329751240) (lf 7453205258689818394636) (lf 123159329751240) (lf 123159329751240)) (lf 3244301))) (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 100066027552796) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356162593) (lf 136355146301546) (lf 35738356162593) (lf 35738356162593)) (node (lf 140752589668512) (lf 765693306419363860) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 1663115) (lf 3375481) (lf 1663115) (lf 1663115)) (node (lf 127005338427555) (lf 981896874993221672) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736542807803314182) (lf 5682263782215928414216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925227) (lf 828753601639006240) (lf 1925227) (lf 1925227))) (node (node (lf 83417800140907063963435012) (lf 123151745187847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 9150611975841031946284) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 882780299661443080) (lf 112713566560397) (lf 112713566560397)) (node (lf 140754200461544) (lf 127554758049834) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 102814874558611) (lf 8412490000317058220056) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552530070) (lf 8043699252721969889338) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122059885166742) (lf 1044931879968833548) (lf 122059885166742) (lf 122059885166742)) (lf 3211543))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1409392645) (lf 1409392645)) (node (lf 1335331) (lf 128653330300956) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 1103466580496564236) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 6272586621870053474326) (lf 15772442819) (lf 15772442819))) (node (node (lf 253969) (lf 83571943735320) (lf 253969) (lf 253969)) (node (lf 58827831877675) (lf 1117015860944044072) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 6493929528659879837704) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726117) (lf 1044926384021225508) (lf 15906726117) (lf 15906726117))) (node (node (lf 10256632912558071889926) (lf 1026922978950807610) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16040452263) (lf 13690830900) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 7010429357724455305228) (lf 5302214727) (lf 5302214727)) (node (lf 17181687998) (lf 1071964475802632260) (lf 17181687998) (lf 17181687998))) (node (node (lf 2214830093) (lf 8486322012608304431128) (lf 2214830093) (lf 2214830093)) (node (lf 1414164371814629402) (lf 119859653066816) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245001371) (lf 7010438369321756573716) (lf 122610245001371) (lf 122610245001371)) (lf 3326241))) (node (node (node (lf 7231862348606289805445) (lf 3293529) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29139809902627) (lf 100059182432296) (lf 29139809902627) (lf 29139809902627)) (node (lf 13624713411) (lf 134705744969760) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 8781442895090918227990) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695903) (lf 1116978478823964700) (lf 1695903) (lf 1695903)) (node (lf 8633913990596238000266) (lf 102266124582956) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936859236700815496) (lf 6272631650169745866760) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943823) (lf 127554355396644) (lf 16040943823) (lf 16040943823))) (node (node (lf 48929945346069) (lf 15033524320) (lf 48929945346069) (lf 48929945346069)) (node (lf 105564995961004) (lf 105565330604086) (lf 105564995961004) (lf 105564995961004)) (node (lf 8781650092566125297862) (lf 6125012663782550487052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3318163)) (node (node (lf 846764701413179532) (lf 128653061865496) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 6272613642368306118676) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3195179)))) (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 14966579351) (lf 7379472334386467536924) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 126458467762266) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018337) (lf 6272640663966070390804) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 83572078723204) (lf 3285391) (lf 83572078723204) (lf 83572078723204)) (node (lf 1026915284114751620) (lf 1008911876090232872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 1103503968455868496) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071984270166769830) (lf 828753601236353050) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 12013707411) (lf 11543863340) (lf 12013707411) (lf 12013707411)) (node (lf 130304007577741) (lf 123156845821996) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058124478159274122) (lf 7674638242969750470664) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 134155586912434) (lf 7305793449980110340134) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 828750302635278484) (lf 774702701744554008) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11437512784544503578662) (lf 9150566945342316298294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728707) (lf 6493992581253686394892) (lf 1728707) (lf 1728707)) (lf 3162383))) (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 123705863954589) (lf 102265050841116) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926222913568) (lf 9150639022727563657306) (lf 175926222913568) (lf 175926222913568)) (node (lf 6913040483) (lf 792714904183635988) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035923583015338118) (lf 15033172008) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520195) (lf 6272559592575707807752) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630361895557480490) (lf 1044931881311010848) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 86321931657363) (lf 125353654517812) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 1026920777309929524) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323533) (lf 1044943974328483848) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105581) (lf 101166881636400) (lf 2105581) (lf 2105581))) (node (node (lf 6862900449933387776138) (lf 918817891967991832) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115288719513) (lf 126456320278586) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526426767385) (lf 101164465717260) (lf 66526426767385) (lf 66526426767385)) (lf 3326231))) (node (node (node (lf 4630683653) (lf 3293515) (lf 4630683653) (lf 4630683653)) (node (lf 3422871587) (lf 94561490010152) (lf 3422871587) (lf 3422871587)) (node (lf 7121298999747529801888) (lf 1103466581033435156) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 195719848542276) (lf 6272631657866327261206) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 385031) (lf 837753102903230488) (lf 385031) (lf 385031)) (node (lf 90068884532267569981440010) (lf 11543150636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 1044917586049024008) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1044928583044513828) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893331) (lf 981890281211904064) (lf 10268893331) (lf 10268893331)) (node (lf 3288719401) (lf 15033172020) (lf 3288719401) (lf 3288719401)) (node (lf 7449731143) (lf 7674512144379207122956) (lf 7449731143) (lf 7449731143)) (node (lf 2105569) (lf 127558248497246) (lf 2105569) (lf 2105569))) (node (node (lf 103914654638235) (lf 8412580072309605793816) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911276715) (lf 128655746220096) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489179290) (lf 6125012668180596998164) (lf 122060489179290) (lf 122060489179290)) (lf 3309861))) (node (node (node (lf 581639) (lf 3277151) (lf 581639) (lf 581639)) (node (lf 24741763391493) (lf 426024) (lf 24741763391493) (lf 24741763391493)) (node (lf 14161600707) (lf 1103489671851704356) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 936831191771381782) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214731789) (lf 102263909990440) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 7305649318299359805448) (lf 58829979623499) (lf 58829979623499)) (node (lf 1076488969238724782) (lf 7231916401692590342182) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143619751945) (lf 16644137080) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691421747) (lf 109963377180726) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 7010456379322219577356) (lf 5436448841) (lf 5436448841)) (lf 3482023)) (node (node (lf 4228128799) (lf 8486511163792654336024) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 136352864600136) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 7231844334202947633172) (lf 123710025195727) (lf 123710025195727)) (lf 3326251)))) (node (node (node (node (lf 548875) (lf 3391803) (lf 548875) (lf 548875)) (node (lf 35736342732825) (lf 819740897712701468) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911309471) (lf 126458870415456) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510223393) (lf 7231871355800711905300) (lf 6510223393) (lf 6510223393))) (node (node (lf 109961364447366) (lf 3408241) (lf 109961364447366) (lf 109961364447366)) (node (lf 56628540153895) (lf 1116998268757737512) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412634141899923931268) (lf 5460866824533992112136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 1044928582373425178) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161207443) (lf 1026915279751708683) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 136350985551916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 891813890416492552) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 1044946175365038118) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 864774695634141208) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 105565599039546) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967005383) (lf 6272640659568023879692) (lf 14967005383) (lf 14967005383)) (lf 3293455))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 123705863938201) (lf 8412580074508629049372) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691389105) (lf 1103469878763061256) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1044939577087213588) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663461) (lf 16643981352) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503777987) (lf 7231790284410349322248) (lf 15503777987) (lf 15503777987)) (node (lf 131407411962059) (lf 936836689329520672) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 85772108734610) (lf 981884783385329718) (lf 85772108734610) (lf 85772108734610)) (node (lf 11879702699) (lf 918839882200645684) (lf 11879702699) (lf 11879702699)) (node (lf 1062963875027697804) (lf 5534689831825006821388) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1941693) (lf 1044939578966261808) (lf 1941693) (lf 1941693))) (node (node (lf 8043618172539877081226) (lf 1116976278525083672) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105565532897432) (lf 8412724206189379584058) (lf 105565532897432) (lf 105565532897432)) (node (lf 12691900407449987383320) (lf 936825694213242892) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 900814488306286632) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933327044768) (lf 134705744887830) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108474425509) (lf 747680007421476886) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 81605370723245044590002182) (lf 819740903416971292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 1035922479140732972) (lf 129204227498147) (lf 129204227498147)) (node (lf 110514274869385) (lf 6272586614173472079880) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960551) (lf 7305703376888051138596) (lf 7449960551) (lf 7449960551))) (node (node (lf 100615985488019) (lf 13691347020) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362477613) (lf 16643981364) (lf 4362477613) (lf 4362477613)) (node (lf 14966989007) (lf 8781316788803793485836) (lf 14966989007) (lf 14966989007)) (node (lf 17248821441) (lf 936856480538820676) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223348365) (lf 8633977029991542095896) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844221098) (lf 9150566950839874437184) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 745549) (lf 7010456383720266088468) (lf 745549) (lf 745549)) (lf 3260711))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (node (lf 55528088969221) (lf 136347495333928) (lf 55528088969221) (lf 55528088969221)) (node (lf 1613893) (lf 134702523793446) (lf 1613893) (lf 1613893)) (node (lf 131407277777123) (lf 6125039693076896153626) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288473609) (lf 327691) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510458380) (lf 9150449846254446313516) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 99740291233317385788735498) (lf 828753600028393480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 202317522141232) (lf 1044931881713664038) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10330573015638421438472) (lf 1117018061242564708) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12550856883) (lf 8043699250522946633782) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 693631314334793740) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3178761)) (node (node (lf 6375596059) (lf 85765396955164) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211759) (lf 8634085142770878251080) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321375) (lf 720657310145576980) (lf 15101321375) (lf 15101321375)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293657) (lf 1008892084880834588) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292335) (lf 128658162139236) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490593) (lf 747678907909849108) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 614411) (lf 3539313) (lf 614411) (lf 614411)) (node (lf 88859811120682653817520134) (lf 1008916274136809512) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 6124949611188743929864) (lf 1630279) (lf 1630279)) (node (lf 128108541542600) (lf 6272631663363885400096) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1220629) (lf 109960491499572) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488437388) (lf 8634058105779951190060) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448781) (lf 855758701897170952) (lf 5436448781) (lf 5436448781)) (node (lf 25233924214) (lf 792726998811541546) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590831888008332066826) (lf 1026904284635398168) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 8043681238323460374586) (lf 105015642841239) (lf 105015642841239)) (node (lf 14899888326) (lf 765688908372852748) (lf 14899888326) (lf 14899888326)) (lf 3227925))) (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (node (lf 1008894837821505688) (lf 119857237147676) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744801) (lf 1103486371437723656) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 936830092259754004) (lf 15369789603) (lf 15369789603))) (node (node (lf 918820095354028164) (lf 9060024331) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1333091880732508196) (lf 1053962166686400552) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535120453701) (lf 1044916486537379848) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690218) (lf 6494001601647080685604) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1237015) (lf 1008906381418037302) (lf 1237015) (lf 1237015)) (node (lf 11745452199) (lf 1035933474257109044) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 6124985642184786214924) (lf 5436465227) (lf 5436465227)) (node (lf 17248805055) (lf 891809489148756016) (lf 17248805055) (lf 17248805055))) (node (node (lf 2214830107) (lf 100065759117336) (lf 2214830107) (lf 2214830107)) (node (lf 136352328261784) (lf 8633977051981774651456) (lf 136352328261784) (lf 136352328261784)) (node (lf 6107521051) (lf 6051207677487115059220) (lf 6107521051) (lf 6107521051)) (lf 3178785))) (node (node (node (lf 13221601413) (lf 3178841) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 1008900880973791272) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 134702523744288) (lf 5033730115) (lf 5033730115)) (node (lf 130307766132901) (lf 7231916392896497319958) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1302663) (lf 981870490002604060) (lf 1302663) (lf 1302663)) (node (lf 129205167022243) (lf 8043600165833586163756) (lf 129205167022243) (lf 129205167022243)) (node (lf 128107132035269) (lf 6125039683181291503624) (lf 128107132035269) (lf 128107132035269)) (node (lf 13503516619794991923246) (lf 855785095276511268) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6715326495144419672198) (lf 14630871130) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 91880723694654925561987088) (lf 1117018059967332404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040714443) (lf 6272568601973985820684) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 1044949476047454278) (lf 3227907) (lf 3227907))) (node (node (lf 720662262378037388) (lf 119856968712216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 8265060189303468556360) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 630813) (lf 693635712381304852) (lf 630813) (lf 630813)) (lf 3424553))) (node (node (node (lf 40134926016521) (lf 3359079) (lf 40134926016521) (lf 40134926016521)) (node (lf 88253503491431971867082756) (lf 1026920777309929512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11953940559313576148996) (lf 134702926594110) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777063) (lf 7231844337501482516506) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5436219409) (lf 125353654517800) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 8265042159511796252716) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 747672310840082440) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 891813892429758502) (lf 811059) (lf 811059))) (node (node (lf 88520954929289) (lf 702645108243398680) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550824083) (lf 123157516910646) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 828750301761896460) (lf 123709085556937) (lf 123709085556937)) (lf 3293449)) (node (node (lf 10805829787) (lf 900805692213231644) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 126457528238156) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1827035) (lf 6493992585651732906004) (lf 1827035) (lf 1827035)) (lf 3244337))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 155653) (lf 155653)) (node (lf 12819095707) (lf 774704901304713244) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 9150593979034708475980) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826975) (lf 7674584206371291693076) (lf 1826975) (lf 1826975))) (node (node (lf 79791760605869319544422404) (lf 3441003) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125355869642914) (lf 900825483422728232) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840311491) (lf 16443572408) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071984270166999238) (lf 6272631660065350516762) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1812127763) (lf 837764098019508268) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 8412634126500250615852) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634004080183119200394) (lf 7010555456314998652936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859795) (lf 127555698212902) (lf 1859795) (lf 1859795))) (node (node (lf 101715094446217) (lf 8412417942723020161048) (lf 101715094446217) (lf 101715094446217)) (node (lf 169328347742228) (lf 8265123229802647207990) (lf 169328347742228) (lf 169328347742228)) (node (lf 123159329734856) (lf 7674566187574735667212) (lf 123159329734856) (lf 123159329734856)) (lf 3260685))) (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972919787536) (lf 8043600157037493141532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 175926223028272) (lf 9150593986731289870426) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564843680) (lf 7231916391796985692180) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 1008918473160097832) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027736546106405347334) (lf 5903624711100845686792) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076604459) (lf 1044926383752790048) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10182728842672787832836) (lf 123154631229492) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449485359) (lf 864791188308672564) (lf 7449485359) (lf 7449485359)) (node (lf 130305886871693) (lf 1044942874816839688) (lf 130305886871693) (lf 130305886871693)) (node (lf 140754200461496) (lf 882806693846089776) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 120407060603027) (lf 9150359763266782461976) (lf 120407060603027) (lf 120407060603027)) (node (lf 828762948696850582) (lf 119859250413626) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769417) (lf 855785093665898508) (lf 66526963769417) (lf 66526963769417)) (lf 3227927))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 2617548835) (lf 136349911810076) (lf 2617548835) (lf 2617548835)) (node (lf 141300197695665) (lf 1103472078054785036) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772442787) (lf 828747003898052630) (lf 15772442787) (lf 15772442787))) (node (node (lf 385041) (lf 83565568262155) (lf 385041) (lf 385041)) (node (lf 90067113590792198824411146) (lf 1117018059967332392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 828744803935240200) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726093) (lf 7010528450110397169700) (lf 15906726093) (lf 15906726093))) (node (node (lf 10256632915856673923078) (lf 1053944576715079738) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16040583343) (lf 1026932871938015284) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 7231790286609372577804) (lf 6375989323) (lf 6375989323)) (node (lf 140753462083774) (lf 114361558040656) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1946329101) (lf 102264782405656) (lf 1946329101) (lf 1946329101)) (node (lf 1414162721943142426) (lf 123158187999296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 120410684874907) (lf 675621313871790100) (lf 120410684874907) (lf 120410684874907)) (lf 3195173))) (node (node (node (lf 73735) (lf 3342681) (lf 73735) (lf 73735)) (node (lf 29140078338083) (lf 102258474123304) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161584323) (lf 1103475378200330276) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 101165136805910) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695919) (lf 94567328481320) (lf 1695919) (lf 1695919)) (node (lf 8633913991695749628042) (lf 8043618180232095678508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1044945627757707400) (lf 6493992579054663139336) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943791) (lf 828755801064947750) (lf 16040943791) (lf 16040943791))) (node (node (lf 18143619768329) (lf 15301959780) (lf 18143619768329) (lf 18143619768329)) (node (lf 12886352046) (lf 8043645207327418089526) (lf 12886352046) (lf 12886352046)) (node (lf 1712209) (lf 6272586616372495335436) (lf 1712209) (lf 1712209)) (lf 3326211)) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 125357748158536) (lf 12953559197) (lf 12953559197)) (node (lf 1576312652513787934) (lf 6493974571253223391252) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3244331)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 14966841503) (lf 94568469331996) (lf 14966841503) (lf 14966841503)) (node (lf 12953575599) (lf 128657491050586) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 6494001592850987663380) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 900803497552822404) (lf 3309935) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 125355869642884) (lf 1026926274868150312) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840311429) (lf 134705745363024) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 1044926383350136858) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14161191059) (lf 981879286095626284) (lf 14161191059) (lf 14161191059)) (node (lf 103915460010125) (lf 125355869110316) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 792708307113869320) (lf 1679437) (lf 1679437)) (node (lf 2040053) (lf 7674728331454972461094) (lf 2040053) (lf 2040053))) (node (node (lf 828746454143238280) (lf 83566373699608) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11437512784544503578646) (lf 8486511180285328752694) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728659) (lf 7010501415318493364236) (lf 1728659) (lf 1728659)) (lf 3211535))) (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 106113677910169) (lf 8043618171436002656284) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691421881) (lf 9150639026026098540640) (lf 106115691421881) (lf 106115691421881)) (node (lf 7181475939) (lf 1044931880505704468) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981061849222) (lf 15301640232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893181639) (lf 6493920521460625080328) (lf 13893181639) (lf 13893181639)) (node (lf 131407546245323) (lf 101165807894560) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 86321931657349) (lf 136348770959412) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228243495) (lf 900822184887795764) (lf 4228243495) (lf 4228243495)) (node (lf 130305886822541) (lf 936823495189987336) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105533) (lf 999900284157935664) (lf 2105533) (lf 2105533))) (node (node (lf 8043492070650799079562) (lf 10200973336) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 136902151184567) (lf 128655343566906) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549291054346862616) (lf 1071957875780075532) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 819749693805658152) (lf 11208532131) (lf 11208532131)) (node (lf 9445602264933595545776) (lf 1103469879702585366) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 195719848542244) (lf 6493992586751244533782) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385055) (lf 10201686040) (lf 385055) (lf 385055)) (node (lf 102816082665643) (lf 981879282806980652) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852041) (lf 5903651732698609958920) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 828759099465662500) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615985504407) (lf 1116998270033264704) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362477615) (lf 15301640244) (lf 4362477615) (lf 4362477615)) (node (lf 7449862223) (lf 666609716570521612) (lf 7449862223) (lf 7449862223)) (node (lf 2105537) (lf 7674737355146901635140) (lf 2105537) (lf 2105537))) (node (node (lf 86322065875085) (lf 7527172385566955733016) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 136352327729216) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410617757850) (lf 6272586620770541846548) (lf 120410617757850) (lf 120410617757850)) (lf 3162407))) (node (node (node (lf 1122439) (lf 3318163) (lf 1122439) (lf 1122439)) (node (lf 55528357437477) (lf 119852807651368) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235342531) (lf 1103490771363348516) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219142) (lf 127553415872534) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 3288473613) (lf 105562444922920) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 8043645201829859950636) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 738665111585325064) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449747505) (lf 7305703377987562766374) (lf 7449747505) (lf 7449747505))) (node (node (lf 48930482233365) (lf 1026940571136852058) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959857203) (lf 8043681236124437119030) (lf 3959857203) (lf 3959857203)) (node (lf 6510223437) (lf 7231817308207136849932) (lf 6510223437) (lf 6510223437)) (lf 3514795)) (node (node (lf 6375612447) (lf 8486529178191163850776) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244535) (lf 8486484168583169130568) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321435) (lf 7305631310497920057364) (lf 15101321435) (lf 15101321435)) (lf 3375405)))) (node (node (node (node (lf 286739) (lf 3440955) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 864776894657495068) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325111) (lf 128657893703776) (lf 12819325111) (lf 12819325111)) (node (lf 53332287299617) (lf 7305658332095684329492) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 106507) (lf 3441009) (lf 106507) (lf 106507)) (node (lf 56628540203047) (lf 918844280247222312) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 5682227753418909384712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 1044931880908357658) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013756563) (lf 1116987274916986924) (lf 12013756563) (lf 12013756563)) (node (lf 8707655931444491223180) (lf 8265123224305089069100) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5167996941) (lf 101164197281800) (lf 5167996941) (lf 5167996941)) (node (lf 7986798647) (lf 936839987864404006) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 918817891967893528) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 8043645209526441345082) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005335) (lf 828753600296828940) (lf 14967005335) (lf 14967005335)) (lf 3326223))) (node (node (node (lf 1597603) (lf 3260741) (lf 1597603) (lf 1597603)) (node (lf 123708011454621) (lf 109961632350236) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691389089) (lf 1103472077786349576) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 7453367392674450538516) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 22542605918217) (lf 1008926169741606952) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 7453151213295266594824) (lf 15503843527) (lf 15503843527)) (node (lf 131407411962027) (lf 1044949473497317408) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 83572884127876) (lf 981884783653765174) (lf 83572884127876) (lf 83572884127876)) (node (lf 11879702695) (lf 12885426228) (lf 11879702695) (lf 11879702695)) (node (lf 1062962225558880396) (lf 5682263784414951669772) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753864851644) (lf 7305793455477668479024) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 1286173) (lf 7084369463003828371480) (lf 1286173) (lf 1286173)) (node (lf 136352328261814) (lf 109964048269376) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 127552744783884) (lf 1794139) (lf 1794139)) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 918828887084204072) (lf 11476983971) (lf 11476983971)) (node (lf 9445602263833815416992) (lf 1103469879971020826) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 130307497681093) (lf 1044926383081701398) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1302667) (lf 837755301926486044) (lf 1302667) (lf 1302667)) (node (lf 129205167038635) (lf 1116987273641361452) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035271) (lf 6493947543058389352456) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960527) (lf 7674638258362913259556) (lf 7449960527) (lf 7449960527))) (node (node (lf 10671546515) (lf 981896878281670732) (lf 10671546515) (lf 10671546515)) (node (lf 4362477609) (lf 1026943867054456884) (lf 4362477609) (lf 4362477609)) (node (lf 16040730831) (lf 5682272791614206427148) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 1044949475913236548) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638229) (lf 112160387203096) (lf 103914654638229) (lf 103914654638229)) (node (lf 855787295844221082) (lf 8412724209487914467392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 745501) (lf 7231817312605183361044) (lf 745501) (lf 745501)) (lf 3309863))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 29140078338053) (lf 864791188308672552) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530505183301) (lf 134705745018918) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 6272613645666841002010) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 5435957257) (lf 1138728) (lf 5435957257) (lf 5435957257)) (node (lf 1351104630041640972) (lf 7527172396562072010796) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 120410416455883) (lf 7231871349203642138632) (lf 120410416455883) (lf 120410416455883)) (node (lf 24696717360) (lf 8781442903887011250214) (lf 24696717360) (lf 24696717360))) (node (node (lf 88520954929301) (lf 1117021359777448042) (lf 88520954929301) (lf 88520954929301)) (node (lf 12282388643) (lf 8265060179407863906358) (lf 12282388643) (lf 12282388643)) (node (lf 114912858317001) (lf 6051252709085342334988) (lf 114912858317001) (lf 114912858317001)) (lf 3211529)) (node (node (lf 4228112407) (lf 819740897712603164) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211743) (lf 119860458373196) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321423) (lf 1044923084412551188) (lf 15101321423) (lf 15101321423)) (lf 3522861)))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 1138821) (lf 1138821)) (node (lf 53330676293649) (lf 1026906483658752028) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819292319) (lf 136354743648356) (lf 12819292319) (lf 12819292319)) (node (lf 141302345375905) (lf 8191102047635353419796) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1155211) (lf 3359091) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952419553286) (lf 1053952271081603112) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630151028807) (lf 6272523563778688778248) (lf 56630151028807) (lf 56630151028807)) (node (lf 1117020816129425608) (lf 6493992592248802672672) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 29138736029715) (lf 112159514787892) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 9150566939844758159404) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1044939576281907208) (lf 114912724082885) (lf 114912724082885)) (node (lf 206716307161176) (lf 1044931881982099498) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897410068490) (lf 774702702281457688) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 8265042167208377647162) (lf 100617327796375) (lf 100617327796375)) (node (lf 14899888278) (lf 1044928581433901068) (lf 14899888278) (lf 14899888278)) (lf 3277077))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453079196) (lf 123155772080156) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557171377) (lf 1103489669972656136) (lf 106115557171377) (lf 106115557171377)) (node (lf 15772475619) (lf 127553281654804) (lf 15772475619) (lf 15772475619))) (node (node (lf 918828891447050372) (lf 702645106632753159) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1333091880732508168) (lf 1117012562409111592) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 48933166964805) (lf 5903633718300100444168) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458493610) (lf 828753601907441700) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 30238650343447) (lf 1116992772475125814) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 1116998268757737524) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 6272559594774731063308) (lf 5436465223) (lf 5436465223)) (node (lf 16040845503) (lf 936845485422542896) (lf 16040845503) (lf 16040845503))) (node (node (lf 15944730714125) (lf 8043600154838469885976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 112163071557696) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 6124994653782087483412) (lf 52232909840411) (lf 52232909840411)) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3211609) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 1026915279751708712) (lf 15235113123) (lf 15235113123)) (node (lf 5570601027) (lf 1103496268653133856) (lf 5570601027) (lf 5570601027)) (node (lf 128108474179749) (lf 7305703369191469744150) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433735) (lf 1008892087766876188) (lf 1433735) (lf 1433735)) (node (lf 6862972516324592599178) (lf 8264961094718503436332) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455598217) (lf 6493974564656153624584) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943847) (lf 101166076330020) (lf 16040943847) (lf 16040943847))) (node (node (lf 1253401) (lf 15033171975) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 102266795671606) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 6493929530858903093260) (lf 14966972615) (lf 14966972615)) (node (lf 3252619) (lf 127556637098054) (lf 3252619) (lf 3252619))) (node (node (lf 846764701413228692) (lf 123155503644696) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559227) (lf 8486421118188385828936) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 1044919785877618708) (lf 1826911) (lf 1826911)) (lf 3457321))) (node (node (node (lf 40134926082057) (lf 3424615) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274378863047984037892) (lf 12482723880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 134703329247300) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 128108608413863) (lf 7305631313796454940698) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1204243) (lf 126453166161960) (lf 1204243) (lf 1204243)) (node (lf 130304007577771) (lf 8486403088396713525292) (lf 130304007577771) (lf 130304007577771)) (node (lf 129207314784459) (lf 1044926382142177288) (lf 129207314784459) (lf 129207314784459)) (node (lf 1666396739890462770) (lf 909828290939273254) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715631349911) (lf 6715317487938654404632) (lf 101715631349911) (lf 101715631349911)) (node (lf 837769598262853778) (lf 125356540198966) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229322191048) (lf 7010483400919983849484) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3326217)) (node (node (lf 10805829783) (lf 10469310492) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 128656551526476) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 14967070879) (lf 7010501419716539875348) (lf 14967070879) (lf 14967070879)) (lf 3309873))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 14966579355) (lf 6715389547731715719196) (lf 14966579355) (lf 14966579355)) (node (lf 12953575611) (lf 123159932829786) (lf 12953575611) (lf 12953575611)) (node (lf 1843297) (lf 738671708655091732) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869320014209030) (lf 3457387) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1026915284114751620) (lf 12885426216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 134705745215550) (lf 125907840344261) (lf 125907840344261)) (node (lf 1071984270166999206) (lf 6493992588950267789338) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 10134659219) (lf 900814492802809900) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577765) (lf 8486421102795223040044) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634058124478226456714) (lf 7231916385199915925512) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1859763) (lf 1071957877524906022) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349897) (lf 8486204919017992585240) (lf 101715631349897) (lf 101715631349897)) (node (lf 1499191) (lf 8412697182392592056374) (lf 1499191) (lf 1499191)) (node (lf 1522266157645053970) (lf 720652912099065868) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 3293453))) (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 88521357631641) (lf 8264961085922410414108) (lf 88521357631641) (lf 88521357631641)) (node (lf 175926223028256) (lf 9150612001129799385178) (lf 175926223028256) (lf 175926223028256)) (node (lf 140752589553824) (lf 7305703368091958116372) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875364007) (lf 1026932871938015272) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106338197510) (lf 6051198663690790535176) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545429098570) (lf 6494019613846566944800) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10182836929063844724740) (lf 125351036878855) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3154468903) (lf 12214255668) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323589) (lf 7674737322161552801800) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153058410180968632) (lf 891813893100847152) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120409073885339) (lf 819738698689445912) (lf 120409073885339) (lf 120409073885339)) (node (lf 855785096552431766) (lf 123157785346106) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332287234073) (lf 882806691430170636) (lf 53332287234073) (lf 53332287234073)) (lf 3277079))) (node (node (node (lf 4630618117) (lf 3195211) (lf 4630618117) (lf 4630618117)) (node (lf 2885984291) (lf 9150566931048665137180) (lf 2885984291) (lf 2885984291)) (node (lf 141300197695649) (lf 134702523580428) (lf 141300197695649) (lf 141300197695649)) (node (lf 8634112179769926238370) (lf 828750302432985110) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647185) (lf 819738698689216519) (lf 647185) (lf 647185)) (node (lf 90068884478223274941366282) (lf 819749693805723692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 7010438362724686807048) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 7305676355290286866468) (lf 15906726061) (lf 15906726061))) (node (node (lf 10256632915856606773254) (lf 1116994971498381370) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1450033) (lf 1035940071326974004) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 7305577262904345001996) (lf 7449731147) (lf 7449731147)) (node (lf 15973728446) (lf 127557308973136) (lf 15973728446) (lf 15973728446))) (node (node (lf 88521223397525) (lf 8486340027006813945880) (lf 88521223397525) (lf 88521223397525)) (node (lf 105016045559963) (lf 125357211287616) (lf 105016045559963) (lf 105016045559963)) (node (lf 122060489244874) (lf 1044917586854330388) (lf 122060489244874) (lf 122060489244874)) (lf 3227941))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (node (lf 55528894275619) (lf 105557411659816) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235326147) (lf 1103478676735262756) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041038983332) (lf 999900282413105174) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 927837191354269830) (lf 9328558120) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1417261) (lf 8633913990591875072044) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747592) (lf 828752500516749320) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911055) (lf 828759099599880230) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233367) (lf 15436177510) (lf 48930482233367) (lf 48930482233367)) (node (lf 12886352044) (lf 8265006136212335362102) (lf 12886352044) (lf 12886352044)) (node (lf 5436465225) (lf 6493947545257412608012) (lf 5436465225) (lf 5436465225)) (lf 3350935)) (node (node (lf 2214846491) (lf 8486484142194890063896) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 126457259802696) (lf 12684992669) (lf 12684992669)) (node (lf 1576312102422429726) (lf 828750302298767380) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3260715)))) (node (node (node (node (lf 155659) (lf 3522871) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 8412490002516081475612) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 136354072559706) (lf 12953575583) (lf 12953575583)) (node (lf 6510288977) (lf 828753600833699860) (lf 6510288977) (lf 6510288977))) (node (node (lf 109960357789828) (lf 3342703) (lf 109960357789828) (lf 109960357789828)) (node (lf 1368103) (lf 1035933474257109032) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 134705073340504) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 136904835916005) (lf 6494019610548032061466) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 1008900883859898412) (lf 10403111059) (lf 10403111059)) (node (lf 130303739076749) (lf 126455380754476) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 1044931879700398088) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007269) (lf 882796792335859750) (lf 2007269) (lf 2007269))) (node (node (lf 828750302635278472) (lf 819738698689347608) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437512780695877238806) (lf 8486529194683838267446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14698569923) (lf 738667310608580620) (lf 14698569923) (lf 14698569923)) (lf 3244303))) (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 123705863954585) (lf 7379562406379015110684) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115691421873) (lf 1103464381204840456) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806339) (lf 101165002588180) (lf 6778806339) (lf 6778806339))) (node (node (lf 81000834017453136196747268) (lf 3539321) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1035927981531652230) (lf 15435874344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486189767) (lf 828743704423596040) (lf 127007486189767) (lf 127007486189767)) (node (lf 130307900334251) (lf 127555698163744) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 702645114753925252) (lf 837769595577647158) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468967) (lf 12482723892) (lf 7449468967) (lf 7449468967)) (node (lf 1062963875027697860) (lf 1044949471886704648) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007277) (lf 127555698294832) (lf 2007277) (lf 2007277))) (node (node (lf 8043618172539944263818) (lf 1008889885857579032) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136901614297241) (lf 136351925076026) (lf 136901614297241) (lf 136901614297241)) (node (lf 1549304248486395928) (lf 1044939576550342668) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3178833) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 837764092583575592) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545760) (lf 1103472078725873686) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 195719848296484) (lf 6494001593950499291158) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 647199) (lf 85771235426332) (lf 647199) (lf 647199)) (node (lf 129204361732267) (lf 1008900880973856812) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614661) (lf 6051225685288554807304) (lf 114912455614661) (lf 114912455614661)) (node (lf 1067481769849749676) (lf 7010555471708161441828) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671562903) (lf 13422362631) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 15435874356) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448523) (lf 8191020978444014092300) (lf 14027448523) (lf 14027448523)) (node (lf 17249018081) (lf 891820484265033796) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186389) (lf 109961363914776) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911211163) (lf 8265123235300205346880) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 6493947549655459119124) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211559))) (node (node (node (lf 1237127) (lf 3342687) (lf 1237127) (lf 1237127)) (node (lf 29139809902597) (lf 123151745187880) (lf 29139809902597) (lf 29139809902597)) (node (lf 14161633475) (lf 1103496268921569316) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219110) (lf 1044957169407737878) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5435957261) (lf 109960491499560) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 8412580083304722071596) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 1044925282630533128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 24696963152) (lf 7674638259462424887334) (lf 24696963152) (lf 24696963152))) (node (node (lf 48929945329673) (lf 1053962168901124186) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557187603) (lf 8265042165009354391606) (lf 3557187603) (lf 3557187603)) (node (lf 6510223433) (lf 7305604284502109274124) (lf 6510223433) (lf 6510223433)) (lf 3547567)) (node (node (lf 2080595991) (lf 9150611964845915668504) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244527) (lf 8634058121173113978952) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321423) (lf 7453205263087864905748) (lf 15101321423) (lf 15101321423)) (lf 3391789)))) (node (node (node (node (lf 548883) (lf 3162431) (lf 548883) (lf 548883)) (node (lf 53330676293661) (lf 900805692213329948) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 136354475212896) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490641) (lf 7453232284685629177876) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 221195) (lf 3457393) (lf 221195) (lf 221195)) (node (lf 88858040197222780681601030) (lf 13422362664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026932878448541828) (lf 5903588682303826657288) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1117020816129425608) (lf 999900282681540634) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161240211) (lf 102263909990452) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486540) (lf 8412697176895033917484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448837) (lf 127555697967112) (lf 5436448837) (lf 5436448837)) (node (lf 2039929) (lf 127554489614374) (lf 2039929) (lf 2039929))) (node (node (lf 50031738740763) (lf 10200875032) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091735) (lf 7527172404258653405242) (lf 105015777091735) (lf 105015777091735)) (node (lf 14161600663) (lf 1044926382410612748) (lf 14161600663) (lf 14161600663)) (lf 3178773))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454617) (lf 112160655638556) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 1103475376321282056) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772459235) (lf 7674728321559367811092) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 26940786663433) (lf 1026940568519524392) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 7674512142180183867400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407411765419) (lf 127554086961184) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 85771907383428) (lf 1008906378532012039) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819243183) (lf 1008911876090232884) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027648652) (lf 5903624713299868942348) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17248936159) (lf 7674728336952530599984) (lf 17248936159) (lf 17248936159))) (node (node (lf 18143888236565) (lf 7379517368183718068248) (lf 18143888236565) (lf 18143888236565)) (node (lf 136351858475160) (lf 8043681241621995257920) (lf 136351858475160) (lf 136351858475160)) (node (lf 6107586635) (lf 5682272796012252938260) (lf 6107586635) (lf 6107586635)) (lf 3293467))) (node (node (node (lf 10000375941) (lf 3277139) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 11543085096) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 134702523695130) (lf 1597507) (lf 1597507)) (node (lf 125909316706469) (lf 6494019608349008805910) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433739) (lf 918820095219302428) (lf 1433739) (lf 1433739)) (node (lf 102816082649251) (lf 7084369473998944649260) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912455614601) (lf 1044919785072312328) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960495) (lf 792723700276658212) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282159251) (lf 1053954472319729740) (lf 12282159251) (lf 12282159251)) (node (lf 3288670225) (lf 1035951066443415604) (lf 3288670225) (lf 3288670225)) (node (lf 13893198023) (lf 5903633720499123699724) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 127556502880324) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638221) (lf 8265060162915189489688) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844155546) (lf 112163608428616) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 794701) (lf 7305604288900155785236) (lf 794701) (lf 794701)) (lf 3326247))) (node (node (node (lf 22541129293829) (lf 3457381) (lf 22541129293829) (lf 22541129293829)) (node (lf 55528894341157) (lf 12214255656) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953832472922519257092) (lf 134702523875376) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608643239) (lf 828750302701420570) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 3288604689) (lf 119856096297000) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510409228) (lf 109962706092076) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 129206509478091) (lf 7305658325498614562824) (lf 129206509478091) (lf 129206509478091)) (node (lf 974947) (lf 855785095410728998) (lf 974947) (lf 974947))) (node (node (lf 84122774184073) (lf 702645107438092312) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282388627) (lf 8412634131997808754742) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 6125039685380314759180) (lf 123709085573325) (lf 123709085573325)) (lf 3227913)) (node (node (lf 6375596055) (lf 837755296490520604) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 123158993305676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 6125057704176870785044) (lf 15101321375) (lf 15101321375)) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 87045020344130017658339344) (lf 6863008536317934354460) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7084410014100092207262) (lf 128658296356966) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589668560) (lf 1044926382947483668) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1269899) (lf 3391859) (lf 1269899) (lf 1269899)) (node (lf 88859811120685952352403462) (lf 1117002666804314152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027628456416746422278) (lf 6493884492663606050824) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 136355080093896) (lf 738678305724858400) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 29139004465171) (lf 1138740) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 8412724198492798189612) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323595) (lf 7305793433487435923464) (lf 130306155323595) (lf 130306155323595)) (node (lf 25233924184) (lf 855785095679164458) (lf 25233924184) (lf 25233924184))) (node (node (lf 102815008792731) (lf 6715389545532692463640) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 8633977048683239768122) (lf 105015642742935) (lf 105015642742935)) (node (lf 14094483606) (lf 828759097855049740) (lf 14094483606) (lf 14094483606)) (lf 3326229))) (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453079192) (lf 125354795368476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171361) (lf 134705744773128) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007363) (lf 5903651740395191353366) (lf 15504007363) (lf 15504007363))) (node (node (lf 918828892453707914) (lf 702645106632753163) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1333091880732491784) (lf 1026943867054456872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 40136939708425) (lf 6051207670890045292552) (lf 40136939708425) (lf 40136939708425)) (node (lf 1062978719843958954) (lf 7305658340891777351716) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 84022336846697872777953286) (lf 918836587893719098) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452267) (lf 918844280247222324) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 6493920523659648335884) (lf 6376005711) (lf 6376005711)) (node (lf 17181819102) (lf 8781587024572645507120) (lf 17181819102) (lf 17181819102))) (node (node (lf 18143888187405) (lf 8264961083723387158552) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576050203) (lf 8043699256020504772672) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 6493929535256949604372) (lf 122610245066955) (lf 122610245066955)) (lf 3244321))) (node (node (node (lf 13221666949) (lf 3227993) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 1053936877918584872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 134700912541728) (lf 5033746499) (lf 5033746499)) (node (lf 9003074085041039229124) (lf 792716003695263766) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1695879) (lf 1026906486276390940) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 8412535047308448284716) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 828750301493461000) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411994831) (lf 127555698196516) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619768341) (lf 15033491552) (lf 18143619768341) (lf 18143619768341)) (node (lf 105564995961004) (lf 8043618185729653817398) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 1044917586317459468) (lf 16040714439) (lf 16040714439)) (node (lf 3260675) (lf 127556905533514) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413228684) (lf 125354526933016) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107373) (lf 8633995070778330677320) (lf 12685107373) (lf 12685107373)) (node (lf 1576312652513886286) (lf 6051252713483388846100) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3522857))) (node (node (node (lf 79790579942186610048679940) (lf 3457383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905692565667) (lf 981886979388424232) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953940561512800755716) (lf 134703463465030) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143526599) (lf 7674566195271317061658) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1543675923) (lf 128652189450280) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 8633977040986658373676) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 6494019600652427411464) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007267) (lf 936849888703545382) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462601) (lf 7379400274593406222360) (lf 101715094462601) (lf 101715094462601)) (node (lf 169328347856932) (lf 126456051843126) (lf 169328347856932) (lf 169328347856932)) (node (lf 114912791199944) (lf 7231844329804901122060) (lf 114912791199944) (lf 114912791199944)) (lf 3178765)) (node (node (lf 12819112095) (lf 981870486713860124) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 136353133035596) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070927) (lf 7231862348601457147924) (lf 14967070927) (lf 14967070927)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p37694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141a3c5c06501a61e2c45887730106001c170450b8146142a866c071066a039a865c4c90ae5432682b8224a18b07c404b90c4a18f03941b0500b8712402a862c105071240aa85dd0bb0a15430e01d80aca17f14ec032845f217d430603290bf8986128285cd0b901a542f603284c3094942ee01480e6a1731e3c3bb80828f2b1e5406950b785ce0d820a0c06502ca050285ac0e106c142ce35284f2a1630e1c15450af8eee214a3aec0650eb9227e3c580d285c30b8414c47d5916a227c37e478781521e1c3ea50ad80ca0ad401f807e8ff71ddc3fd50ab83ca038481dc3fd205f10841b2500b80ca40bc43687d5052e0054003900aa05f01943bd87a920750a76817829ca15301940b28144903b222c40e50a781c20d92852c2e706bd428e81987b2a02b006c06990150eb11fa643687e8a14303942c14833914220ca84fc24f062d427608390609087208442147a18f42034a84dc05905fe426612782828f1b1e340695017877e034c80b81989f2f034c2b98f970f15425e82b821ea0470934811509583060eea849c06501d202a404090918eee1e0a847c105027d0b161df82c4a11b0264162508b85761f744554801916a2002844c34f0855421e221907aa10b20ac38f882d115d204e45a8812a10740cc3df508191161f9a83fc85510421e2283ec7e90f0f21b43c3507b866a0d9283cc2370c4d41de4538826a0eb2d444f18121148541ce19a82a8a0e320143eec8990fb941461b6826920a141be1aa8424914f22a445347938f26034a836c15f07013f2e1b6838090230db41e147e18fc23f2c1ad4771884a1dc4408506b86da0dfa3ccc79911661dd2834c811116e228c38d506782f6022a832c55501cd418e0ca905ea0c301bc104839702b5417e1b690508fc7034c80a87e2a0bb22c43f0505b849219ac14f505991421f4282bc7bf0eef22843bb504b80d20adc825505580ce0502829c165043d40ae033902aa0a30dfc7f683c2a09f22dc408504d86fe3fd67fa871a811b0144046504b807a01fa400c80106fd1e064598780a07b02640348249207a0b1c3e7904991661f8a817d02f0fa1411e11a8454a08b01a481e47cd83ce06e406980ab0f431e2c458877e8ecf027402780b88ec7210c06987670f291d5e3e687d50eae1d8c3b988410f41410e3c780d28ebb034c3c5878f0eae1d743b9883d0f431e840415041914220f281fc7d510da210281ec249053140ee03f8005027d40e60298fa68ff302a41ad878111661fe281bc0a3206b153c0735031a062034a816d02d01a540ce45087a4a0631e94817c8a10f1d40b63c88fbf027d40ae069878f0eba1e940a347fd8ec61ff23d0c009094109ce45887a084df09ac139826f15a140460339010a0530574045502780ce00fc0788165204b01fc44bc0d3112e1dca811c34100e20e54154502191161ed2803d0070f99407e0f7813ea03b22c43e647b191661ec241cc8b11071406e069878f0eba20f424f501981a6405e3d8901591661e32809c7bb044106be04f81aea0230414807c0d30f1e1d743d28140a01b041c0ad47a78f4e222c3e9500b827e01fc804c7a1200f22c43b950058f7a400e4598798851b02841464fb581463ed2800c7630fa9220e45a888285c31f5406987630f250a3619e82e0850b0a14010828c8367027c0d94fff84920a5a0d9c10f03651fde1ad80d30fee225e458878a812301b4048476b8ed6225a7fec023006a0a0a7c6c0551f193fee04f81b2901f0eac0a8837507451dbe3b7880e9fdb3fb44084ff984ae09643854ff78e1a1a4c3914fe99fd220427fac8a51fe722d44004769914e1da441384248e4b1c343a883ad0e49208e7db80368ee31dc44114ff1884e0e347f7c823101322dc4044fed916e1ffa7f5c36b07011eb608a870a8edb1db43d64fe9916e228a7f3c2350c4d3f961ea83d706f20b7a7f1cfe30e15200e45488029fc700c401986469fc3097419f82de9fbf1bfc7be4359867a0b7210cc359043210aa7eec33b05bd1d5623b801b105e22c43aa4fdb8d8a13f42974fd9803e00cc2484fd784a2093c1ec4fd587aa0f64050824f067a0b7a7e9c40707a93f462cc859302313f3e036808a9f2b11a47ca4fcd8146155c234850a9f9722c43fb4fc987be0f6240bc8b1102d3f1e3a68fc587c61cd27e1c0e3047502360368181011900060048005000214f4260849f02823f0641f8fbf91161e9a7dec4b71f7719d43854fb981b2037c01b4fb784a2094c3854fb58ab2142a7d9c1fd02f608e27d8c56101cd3ebe382859c8e4f1d443934fad83fa05ec11d4fab80da061c04548679162219a7d4c175020e04c27d3c06d09c2023a7d2c70d0e493e8e30c8fa18aa6160a7cfc06d011d3e7603684df011d3e6e22183649f3315cc41c8f979162213a7cac0a30aae140a7c9c61d0e69185e30b87349f23080411c823b0ea61cd27c3c0a308c63e1a7c7c55100e6133c23084b69f0b15447c24f8d80da13740474f8b80da154426b84b69f1301b426e808c9f0f14742a785029f0b135c2c14f838d9a1c047c0c3e70e693dfe3808f7d87ca1cd27bdc33f05c13de612a82dc9eef1c6c3268f75914a21ce45a88729ee71c047b8c6cd0e693dbe3848203040a0e8a7b6c57901cd3dae08b81ac9ed31c4c38e4f6786a61bd27b2c37107da0f02158c25506760ac27b1c35305e1) (ReplayFast.packedGroup 6 0x461e106841ea30b0efc19487af20ba460c00a82ca887310e439a5183877e07c40cc5181886645fe19b8364a2fb1014073517b866e08348735179841a3ec23e3c247058e1f1c13e51778c7a1afa8bac6150ae545ce22c849ea2e31b1c18c5117841201bc88b516f844202ac8b6c7810f7945ae2338494a2d3006424f439b87361c2a7d8c3451f61459e31b86bea2cb1e6c3c151638f5e066a8b0c2870ca61c2a8afc36d0781457628c80aaa2b71dcc8acc2730629455e1bf8ff3104a10928aac6150441454e82a8fbf0ebd45462a8857ca29f0c3c1868734a29b00d42495149908a1e543b988432291452e2668086a293020c004849ea28f417c09151459062143423c5013908a404a7ebcfd70505450e0da812ea1474154851819aa2831e743af513f8492407482e829705960e1c1de841ea27b157c23084b6a277107c1a2873ea273116425051378a5602f289ac6c7062544ce083815a862b07bc082905486230c543998310a2630a0c12986bea25f11842688494a25b3efc82a512b8d8a1cd2894c10d0e15449e29480bca24b1b1c18b47e181320ba412387e0a24740cc82a446788ce1194385512180b20c3c29680bca23f01fc804901ea1fb1d247d250eb8e9617c439f50e980fe1dcc872c27320a9437640487fe8f8f1f1c3f250d58302432e0288fcea18b0c8415987f981da011417787f8a1871f4c7df8146a183059480f50b3a066051a849d03f0941416e0828146a07b1ddc40d478f80e21e3a3f0c31f0fc11fe604a87f88f0f02543c35027812a4392170c06905c10a76034829c8f9b03ac3e64fbd80e63ef245bc54321b91d5e0358756916b07a4813481f8652207a162c099058922ce07a90ca9163026c85948a9813643522f3c54d0bcd228619690c4913f01ac82d489d812a424a44cc1e921f9223e03990ea911b01cc874414183d20502445c53d2181221e04a90c291030c9c81e408380ca020a03fc06500fd0216032808481030194040408780ca021a0ccc09703310a5e0348296815b025405640af812a02ba163c099058d066e04b819a833b025c0ce44a380d6128a250c06b094102a604a80a889df026c277449f80d6127a253c06b094d129603584a4853701a414d429f80d20a7a14cc0690531051e03381468287019c0a1414580ce051209fc067027d13b604d84ec89e3026c27840ab812a02aa165c099059513ce04d84f285930264164408b80de022a43ec8a910f92036454880c8fb722a43ed4875915221d23f7c8b50fdd1d6e450875a90bf228442f47c791421f1a3cdc8a10f352116458889e905b22c4422482b905a20aa403c82d100d1fd641687f48fbf20b43ef487f9132221a43dc89910fd21de44c88768dfb22dc37e486f916e2202410c8b710f5161e410858690db2084447486b904221ba432c82110c921564108854906f208441b486190da22323e5c86d0f951d96445876490b3222c4354857911621823e0c88b0f811d664598758906322cc41847c591661f1237ec89d0df9161e42c85868ecb215c2c3401b8eca006a3b0c76100351d7e3af801a8eb71d6c00d47598eb2006a84bc0f100ca425a88ec3bf03e20ca41fb50d380d2434a80fc10500ce407a886c1e72219446e0278fcea0e701c4839506780da419a7f0c0a11fc13f760508fdc86b302841ac47278e1a1c9a281c0a30a05030604e80c0817b027405e46618e1e1982154c0710551141605185048a13028c28442ad80e20ab2155c07105550abe03882ae85cb028417242dd81420b7216fc0a105bd3de60508f7885c7028417147238e1a1c8a25bc073096d056e037815a812701b404940bb813a02ea05cc09d017102fe04e80be8cbf1c3c32f46678e1e199a331c70f0cc5199638786649ed7027c7b541ad813e06b20d5c09f035506c604f81b0a13b05e484e42b180e20ac288cc74b0e69445e1a290648fc31f8416351158d921cd2889c06f009e419a888c1710441443e03781fd02fa056a84bd09700fd40360fe806f02ea4032886c097020206dc0cc510b8c8600da884c8050fe722643f9504b81e6412a883c4470e6a1b24143510580de07f40bd815a9bdf1b341894d839b0606e40db8d489b07360c0de8deea2070c8c07b842306b542c603781fd02f642c240fc09903e20efc40f81989ee31d4c1f18f70a053013c0369028a11f07c40348389211d420604b9080a203015c0975081833a207e16587b5a1021ed23e8c86d103d114e3e888a11035112e229872d08952136410884c9fff014c7e7408b80a2022a3d7c8b10f5d1e1e19080ed1ffe0bac3c350ff812a03b41778045015143f607f815f027d43ee04f820721cd43e626b859ea1ef09c47bb4a09837a282287ac1fd01cd43ce01a84968f2312c42cf40d381a61e44445886b0bc11f8e3f182ca9ef702847bd4f8980aa3e22047c06d00a6023a878c79101a543be0298faaa1db07f42ce50eb89b2023a874c55101cd439e2a980e6a1cb1e8405650b182b6007c833408b82ee022a3d2c33906c91e76445879c8f1f019406980650f1e22843d290b1027d438e211821ea1c3117c80d483d81a61e3c450883d2179437e41c8772a1bb019404d8763217d436e44d90d9905a20ac21550d78a1a15fa841d0830449435622f90b2853b0a7406950d3864e3ffa868c83b108f22cc42350cf81420ccc07345078146)) (q (ReplayFast.packedGroup 6 0x9a449652f185ce4bbe00e802d0505390649e80d7003a00b448a83e325de0aa4480892d1c820a243658e749c830274050809f06321b2c4b982711c7f3a0c1c48e409aab4b9c1c48db71c7e06fc6aa52ef87c602740508901125a417c130827106321b2c4b952ed8e9a1d0a975c365062119ce339870aa5d325d44b852e7813a027c7398dcb037e358a73ac3e3013a0074050802d1f8e47c418c4dcd813a028404f8d651cea06fc6e652df803a00b414452dd871a1dbe3b7871a9afb18b43264d6b813a027c6be8d6a9017202c73cc97512b535f696f8de9037a35f2405c80b0baa23626b5cd6b1cf11dbe3b788ae9fe317c43114da58b0614ca63dc02b003a04da4bac0a3013e4b724a6c03b01024244443480b928200ac06a815b0276027404f8975129a36947f8880b0e5a31ea7f8c02b01aa056c06b809d013e107c78fc3e50462077a405c80b07ca3b6e118844e9b4b027404f873318f74ba40ef480b90160f9c7f88c7b0e69203604e809f0466077a405c93112921c4c1b8809d0142027c1f68edb1e3e36941c6820f101620340ed8ff3104e046c212838105d6240a7f8c94907da24c276dc71306e20fb47f8494d805603540ad89751282035c97387330e5a0f9c1f2841f129925d604e809f02fa05e40ed494d8146027400e80a11f4a24f44a6891507da3c7c6d282c305da25d48988edaa5cf027404f92e725d340340f052e7813a027c0ef4d71837e06dc6b852e585ce4b8e06b8360a5c31d447d24dd39fea0e026b5cdd3037e35aa96fc1b70372350a6c3c1bd1b0d4b762c485fb0b9d4b6e19d825505554b66804813ea5af0cd496852d580b602f2969c25b04ba1c2a968c24d05554b3e05e83e7017546d623091b4a59b151c22f866b094d4b2e33584a4a593489428552c78136151442252c5865a07e482152c381e603d476a52c182d2051295fc6090bc94af617d80bca57707fc07352b988860d9a95bc20101cd4ad61998360a56715442bf52b183fe0cdc21b841ea55f3dd438d529980de4a62956d28701ce027c1ec52ab8a22143c6a2529da53a0ee2442c8850d514aa637892a78ed622aa94ec1ff25394a9622f8543098a4a8e79d849ea54335340b48d32a53f1b043628502a53b08fc3a7929b87663e9294cc0730b414a5e2af873ea52b00ec28880aaa52716f4276528f85d64a3a948c05d02694a3e054907d21194a3635284ee801b151c352832b01de1444055877f20ba20b427784f1001a0064904819705954a2e84880a8a513012c092528781420cf407352859f9a3e54941c6c50d754a061a082a8a4ff132c2d6479989961e64040527d822a0f3493dc5fb1ff549e607f81051a691e663cc8124a4ef17c42ce5275822a3fea807c067201d49ce030865d051149c60308036a4df091c176908ca4db1d2c39f526b8c7e1c2a934c31f048e0ba4163526781ca0aac0108f9ea49f155c927503183d240c40a25265840a0f3c19e841ea4c70f3c1ac52619006209a92fc40106e60f4a92ec0b703c5496e22a917b0c4d4966315864c82731d4439a41338272007c09952578e9e1c8a92ac6950e45494e3a8925187623e92927c469096d12663658734891f123c0118498a49b1dac37a524b80b6148c924c4630921491e04a80992441491605b81a703c1490e3a9861ea4831c14330865f00c21194248523f834e48f627e85cc902b20544018fcaa47705441d1523985aa3f2291bc6370d7148d611a844ea46713f42e3523182a21672917c1a70b9148b631d8036a457121c29b471d914a1c72914c63b0c7200da913c1a7244b16242e4522387be1cd283bd077084d08ae11580e6a4430d4c179521f868a1baa90ec3eb0e85486e1a28742a4330fac213521785aa1aea90ac5fb0e85484e16a83d2a4230db41e2520f849e0b7a906c09b0132482a442c8a71109482e31686aaa413026c2a38844a40f02740735205803e0a0a901c3e501ce02740ef520180b602ea8ffc05d051147f63c0883aa3f7128486f8082a3f3080487351f78086019c07591f5113209cc3bf51f5837e02a28f9c32308460fda8f8c70f051147be31e86b8a3db010425f84a11e77437c0404f35a3da3cec2658f34a3db12fc2628f38a3d7013c05d51e98672155437551e7821e44128f2c09f0bea17b40738025035917e62fc91e38b12171a8f0c203021e06aa8efc6cd0a6947762e08f6aa3b70cdc1b0516d815245b41104f9d80aa3e728ecc5890bd2171a8ebc19102b5475608481fb038e06aa8e9c0ef008e146405651678d86459a8e8c1ab035e045c2e351cf83fa10dc11f51cd816e077a885c6452215472e323870aa3930c2439a51c78be2187a8e2c46d08d61c2a8e1c843093d405e04c8329202d1f8e04c8329077e1f8a8e0c8590bc946fe2338490a37746ec8dec44908821cd28ddc1d71f260d941b380e5016e16028dcc551096d44de1859136a36f0ea41d951b589a212da8d9c06f0412039a8d8c619047d46be32e86a0a35b10f439a51ab8e9617c43a151a98076132428c91a78102469684880aaa34307f48d051a38416056a8d0c44302fa08e28cfc6c50d7d3fbe7f78424a33b05fc830801f1f9d466e104833708660e5c20f519982fe3ffa8cbc33906bd465619c8360a3270efc1fd50f580de43d28c8c43722fd463e1959042a31b186411e518b8e9a1d028c4c43706c9) (q (ReplayFast.packedGroup 6 0x17047fd5051880e49ea762cff9055106661df82eb20a2066400280151d8941463db90210fd21e14162800701513fd61f087349f8b16f40ce4ec5863e4a3a75cc1ef20b53a9e03381f70f253a6e21a843f07a53a462c584710e153a3e2e18f949d130c9c14f4e8583ea051a73cc4f50bf1390e30f92991ed939062ad86b308e214126f1c22b0c4937461ee925e9b9b2d3451f812113bd36de03882ab005a039a6ccc3dd0e69364e3a98fc49b1b1a6c3914d898c5a192a6c1c40b25d935e62c485c7249e168a6b5c6f90e35359e0ff92869acb13f429a493d8c6a24f26abc637059e1aea6aac6d30c661a9a669c3e70d9a02dc18b4c7b8906122c01b4c6580b60302625c0a3014245da621ccf31df212fc77d49439dca3bf43528f06928321d444a48e38c6a12c434448df90060dfa46cc941085a237c3a98fa511be23644718c5512e1238e47b85d511c524f6348865e92770fac3a048df91be258a496c0a3013e172a492c02d055123d61be870a91b3237c47a88d912c6175462a895a91f715ec31348d7814602848b3809d005e007436288d691eb23dc49d871311ee0f9404e809f03c2046c4928ff51f9523863a6911491bf174473c48d59bce37440dc8d40919f22947f98fca885b202c47a892d085a2354467890a91af14d4299857b0929233e498894301ae00b4154844308660d1c62188cf127a47fc47d48cf98961b3436388d718f6233a46bc71311be235c470871b0c5a229445588730ed6192c28b86f498970f8c04e801d014200b414483189887250c222896f87c625563878498919f312c6b583bf119d250e1f1892f813a028418b83110d964b7a48ec7131eed245e43b880491ab23d4496892f0e262354482c8a50e3523562168905123a202c47a892d125e245c46a83e30e26035c04e80a1005a027c43982a911d61c6c45587dd0ed625541308943062e0d1c2198443057635ac46783891b6e06dc0de8d5692af0dac090838092871b1c36589451afa250a4aac91711aa0f8c051809d01420c4418c83470866110c3638c4b119e25146c186a50de1247647a892d125e10b44828c7b122f24f413088fb0236245c1b58383100e22bc47848fb87c623a604e809f03c110b647a892d085a23a449748f787ca027404f8ec491e31c4c38d48e991d61c4c48b88dd84d2236e1b5904c91a7200c83548d19bbe06e469c48cf813a027c6aa8d6a885b202c47a8e4105ce028c00e80a1005a10b422184351f56233c46982c312de414414391f111a1234e06b802d0552028404f8e431d123a3c7488cd30712234a467ce41119e08dc1db48d3856e23a2468d16711c210fc051801d014200b4143910722ce176c4ab48cf887e111c21a844301ae00b415482e70146027400e80a10506234446988cf077e25548b388fb1239234e2ec893a919f0b9c00e802d050602740508eb911f61c3c39a86c911e2029c6c98d5b07123662216c80b11ea24b472088db085a310c47b92e5119e31ec62548cf8142234c46788dd0e260d4438d8ea71156184c92648f785ce035c977895506c223da4aac2c312d123de4ba80a30142459c63289550d8a1d3447b495591ae06544aa4c658ba64bcc4b64c4385ce00740168c4325ca25bc14190509887035c173809d0142027c6b292ef1d0a0bbc1b08e8e885b0274050809f087a310c21692f112df027404f82ed05d2359a216c42d087a234463d896f1895310e216843d11a20b9c00e802d050641446218c7b12df0efc6b548d185ce0074016828301ae0aa404e80a111a6233c468826920a23ae41df891d9b1a0bac76748db91ea24b472088db11a6233c468871304d23fd483548db85ce007401688db050610f421688f51c82028c05085d518f6312c6b5896f077e459c82888fb923a09a413b88fa923b239c136892a91e323c4134891c91b71d4c47a892d1c8223dc46d85d511a6319447086c50ba6235a632c3710e260b0c63283eb20d1319617380d718c9236e47a8e4118f635e462a88da98cb0d84228496f98960b0c63248db91b625bc1618c4a9af323d4720875311ee0b9c06b80a3003a028401691670d8a0a1c1b08c5512da4bcc4aa4c558146027c62a4c658146027c4b78c558bda172a625c0a11b9a312c0dc81bd1bc5312e6e6809d014234f40db8d78988702740508d8903723a6a47bc0a3003a0284016809f0e6a1c0437f8c7b23e2173435f8c55188624844b78c4b11ed315600e802d23e2028446888cf11c2312e13482c318c9310e04e809f032a310c62581bf18a94bce04e85d311b623dc053835104da362a834d06907813b1611a81de91eb0ec447a83e51bd13ae67628e4b07123ae2974c2c30d5137a604e802b003a027c09a81e091eb0ec46f288f51261379646c88cd0242247a47ac02b0762007409780d7005a0aa440580d511b223d4974823a91eb23d41d888cd003a3f3c04e809f1b6e37940b38165197137966f08ca51b720e2415b8de9086637926dbcdb71a6606e46dc52e990161d4406c802f0e4646ac87585f1086a1684310867909aa12da4a3c3eb235524b64a3880b125a3904471819525d14bc66b282ef1d1d414604e80a1013e358474282eb1d0d39061f2809d013e077c71fc231076d24f61f2809d0142027c188844303bd24b649e8e4112024144496493d9c8224f406b802d013e4bc415489011c7e) (ReplayFast.packedGroup 6 0x93c332541f8af6187aa0ec6930d0d506e2438664a833018429b5417a0ee3da2a0ac48d05021992a09c1fb01cd50462468536a063019c818540f86660d924e5c2151395503610d897aa817095419d82e4a8131354346869898c307ec11e4c5f98be182430a8c60991f47842d14c5f98be18346474199864606628b6c0eb22d9475e10591d6a02f07c480b47e383e21f8a3c3c0690f0d501e0258126a6f3156c9bc47638a921d8a9b6c0eb26d94c0607a9300a80b16249185051840e4142962c069258944460789110a57f14fc95f5375841a49f28f2c20723c922de07a88b69ea315947a84fb1813a3ec29b8c10126e102b602280aca6b701a49ba4f5da6b63d727e2c1f31f89500e1198622a597152c965515d81de4572a00c33725754ffe3a58ff0a3eb010c8fa524587c249128d4c0ef23510b1619482c49163151c45848a98a8622a22f3c1f90bcd227e195889e913b00ec44e53d784ae4f5a9d6c53b2759281619a8a04a7fb081c9c8537380864dca9fdc3391f35355e3638d56a31b08048c6489980ce2262443c0e9110d3f4e1ee8fd2a7c71d349f152378d8648da2e0c2070b814e9633b93a4a7f31d3c7d253f7809e3e7a8eec20723b93f8635a8fe0a7eb1d243a04f7986763de297ec66b25f94fce2e4870907b14fc6395861ea7df158419f80e685eb09dc17a53ed846a18929f5c68f0e454fa612682a8a7cf0dcc1d053e584e219329f1c40b0e814f8649d8424a7bf09b492c53dd866a0aba9edc031003e0a229ecc01f006612529ebc39105594f56221823ca7a7093415653d1a38a46e29e7c50322cd4f3631b86c30cc14f2e06884a4a53f4a7c35d52a78dea4a9c38f53c98e120e929e3d00901014a7621a929ca78b1164251510385d2440a9e1c55b067e1adc37552fda65a4bf2744c2491d114f062c485fb0b354efe2fd92249d031d2c3a14d8780ba04da6b9cd731b0e3a029dec9db0baa260a7a8c4c31ea13f561ec82f91fa9287601d8a1ca777193c9dcc9410de1170608b85c09f6301b47d853b78f4e05129dac04f1f4d4ece122832d052d4ec6028810702ee04c29d7c641006d4eb622d850f09d94eae33c925ea6f31adc964528b89c20242115c5ef04553f7612a8fdc943b03a4945807e941f08141e7833d072e043c20f8ffb0b1241442cd495f92be0adc9bc4a058cf60aba501c10f20c127ce362864309f61ae24f8c9f113e628141388a0e93e709a41368a1c93e327c4501827713e54ea60118134a74f08c41f2874d089d4e9637f87051ff20cd415553a38f8a1f3a9d0c05b01714c4e2638519008e14f422c92f5262620ea80ac097020a07bc80a4763812e01ac0f9876325e94e7e22c853d23a61e0c9ced041093d4e6e02a84df0121364e11d8d9304711bf637e871aa5e319ac9785399839202ea9cbc1c903594e560e08124a6db010c9b652ff848a4bfa9c9c7690e3d4e462e181aca71f1c042d1538d850619929c5cfc1094d35ce0df81b71ae5471e3a791c6a7131d2c31353878e96471a9c2c1e9270703fc82a538183ee41529bfc51d09214df61a9842a9ea33d442648f5a83af075c39a48c380de0624461537b8bda160a9bcc2b51da54dce0df9372a6ef0bfc05c5375813209243ac537381d602aa9b8c043037a04929b7c79b0f654db60df916ea6d7010c0758d80815b0bbc05653698c6a197a9b3c8ab0e3d46b62f0886b0f55111622291aca6cb091414b536385863d929b0c07300de1c142d1535f87c206b29aec0f3056e0c84422900f0ee6001403f4f5d9ea2132c7ae535b897e13147ab535984920b829abc9170c9d41161939044a6ab34ac25e8d24a6a712f46845351887a0d9297fc2b325fd4d3e0b381e904494d364ac85f125314d2e17582ef19c54d260d3837307a94d1e25c86a0a68b22947f98fea8dfb1bf44515343907e41047df9043001e41529a0c6350cc14cfe382859e9a1f343c67e533d8d421a7c99dc6350cc91f3604b87cc8c9718ac3255165865a402a73ecff3070936060df91649adf35bc73e81bd1b0135be0df81b71add4ce627e86b8a66f0e241969030a66b1b3405b8536a6671d8c253533188be13b2808c1ef2021333640088a4919f233c38f4c95992a32946498c978372328a64acc95192e06f46664c95837e06dc64a532f84ee193a8b2c0ab22ca0492996c019000e47ea988c3e126214cae020808108f220c43ba53298ee620e424f51fda3fa02aa393c3ad0e4d4c9e1d790fca2af0dac8ab532586aa10aa8f6c36b26393afe22c91ec92bf3afc15c8eec92b34a642fd895f0ba22562991c07300de167a990c27126394c7e15982b51a194c7692c931b922e0dfa98cd3130ee94c5e15b816f1bf54c56661816319594c4e41884769c8f057c6624de79bce05940b58dc09bcf379c0b08e46a187430c14f4d0f8566343a92ec3e724b94c460d381dca61f03fc807530d8e921c8a985c0dd06c94c261ee8450a60f01c4037841506e60ea2982c2b7056a3b32981c019094d4c063bc883f0986127c0048080a3e707ac8f952ff86420b8297ec75705314bee382870904bd4be617282df06e64bde1ef83d4a5eb116425e849ea5e70914978c32f05314b960278090a51f20cc424527b9f7212da92fc55f096d47fe31e86c0a3e319f4968517786760bf41b051078a4641a62318502a0b704040de819a8b83)))) (q (q (ReplayFast.packedGroup 6 0x172aaa5c603095a1682aa4c57501cd551e25686eaaa8b1c343a480dd07c21b3c39a529b8e921c3459e929aaa874fd419f82deaa830d44379553f8d2a4c32a9ec5a717d554ee3b58828aa730cfc8c5553786aa4a9aa9ac6d107d64fd2a99c35515d154c61a98351151154be1a886f0aa5b162c385552b8a9e141aa94d0031075549e5a595258ba22d22a91c35514b15486826805b03c153c61a986f09fc30d5479548918916198a06ec0dd0e92224259ec74907c20dcc20a94f129b651d49fa8fe116792246a718283110920864108890aa3f175c5a15519aa32305a7f2c4071fc9546e2c4870aaa33175c5ff55138ab2141206ec28301b95416455887b0cdd489e31a9226a9c33d8ca53c2691579513e342834305514e360a894f0a6c318d4331522789621a12826c0bd03c13f5e0a883a89d5310049f34b59804200d42484b3d8b2a1c2a06ec0dd110b53842eb85d117e90b5e5eb85d717c5037606e82838bf6489a06ec6c905ae121c9c694e30e9a0f84a8e946d013a0374a6d904d0cca09841b38fd7076a0a0ca8c819f0392009c1f584170e76039c2ba8885294e29cc59e8ea916b1221636482d7090e538c9c6951d28da027406e904d0cca0a0c01383e11fae067ca8c841701ce15d439d81c929b651043a683b506ce51144428a6b166a3aa45a5504d87c21c1c31d83d329ee1cec9b048858cca0984a82904c85af0b5c9df83e129ba513a25ac8850e350b5e1f094e30e9a1b246d281a72a3a0b5c24284b5289f538c3a6950d2a26542459a8a6b16962d04593856f06aa1c4ca275513aa0a546ca89904d0e2652d2a82c36b296912d6a78950502a20eea16bc1a70d920b5c25a54458e261c445bf44b5834e547436484b50cbe199c31d8282896b069ca8e819f07c2538c364869f267a0a0ca8c8379049a105c39c9445096a4ab2a08c6c901665042a8ec6c9004602cc246946caa371c7c4528ff32a3552c61a894b0aa3752d41b5951106fd545e1a882f0aa27544c2d29516aa334264141837907a5545e54b826915ed54561b587130715541ea838bc4aa272aac1348b0aaa2352cc134950f95521744555550daa02305aa85c34f0849529e5c18bcd1566529c589550996a62d2c2d28b40aa0f16945da4da5813a028c06c8da4aa0b10549f380711fba540ea7a83d2aa031744607544f8e32493692688aaa843027c0168bce85af037ca2785830a5d0376a1080dd05ae53da9c6c035004618e49c654ff8ab2156ca6654fd8c661b4c35454fb87aa0f5c05094f4a9f3027c05083d6a9ef0f84a7a803703462f3aa7ac37906f600da7f2c3d701423f925b9c5d70ba22dcaa36d46d0a693f963a684071fca0f5ca79c33f0e8153c61b9841529820ea2a77c72b0e8153b61e98fe10e1553ae0929005044153a62318504a9cf1c3c1bc863b0e155396134837ea8831b24a2054e38e1e1b247fa54e1980e174c5fb54df970a174c5ba54dd86e610541ea54db86e610541e94b89a9062e22a6cc26929055356a6a8c14a9af1b4437854d58bb2290aa69cc1529a3174460654cf8d921992284c4630a1153363a4873e90033ddc45286fb1001532e37c931aa993015c05c4e7d9cfa1c7a52dc27704e2296a602d4c90ba6174460254c9984a175c60154c78c821c2aa62c27704e22982a61c5d9148d53067ee83d2a97b1c14a5e4bcf87b20f5419e82de978353045e085d3179d53062e885d7177d52fe13b8a58a97b0a9434654bb9eea1c62a5cc11b1fd52afe1348abea96f0dcc20883d2a843508416f54b596f217445bd54b39612174458554b184d20bc2a57c277294152b6a5685d10baa28f2a56cc070bb228ea3b4c7690e3552ae1388c68a9530dcc1ed52afa55e3622a46c3472919529e1a7915694a309dc1388a50a84318eca1054a580c2125238ec36b0faa1c72a51c26d1eed52861348aaca93f0084839549d88321d0a1e3d3bf078e1d0a90cc20f2431526e13b94998c561c447bb522d8cce1984246922ca92f09c452b549584da29aaa49c917070952462c4859aa91f038411c4ccd999a3da2a46c20f0855522e258859aa913085c10989aea90f1c4438d548584ee520e1b5837ea9031c0439a547f87ba0dcc20083d4a8fb51f451b85d7147951f62ec85db17ed51ee02c80baa8f30d1c18954778a9e1412a3ac4150e8549ae1b9926aa8e711a42ab8504999b0dac66654718a9e160aa37c217042627a2754c3551d5151b6285854f0a6d272e4e58a32a8d700cc285546987c604e2a0bc3ed282d519e3a48742a8cb4cf4333546386660b92a30c03100660b94072850aa88703840719442a8bf204ca2ec19324214ea601993a8a8b717445e25459890e4cd2a27c029289d515e386874f0e6951561a3842aa8a705442d05451844e039aa27c0df0a155136238850aa89710543a354498aca1bbaa23c74d0e7d1bf631987110df9511631a868c84bb0974127866092771b4449d544385ca00d42855441890e24f2a1fc203287b043c0d6543b999a1c7a976c40725d950e6452871ea86f156c748850aa6d31a3c9b44f2d8c5a4f92754cf291d5218347965435845a0ec42275085a10a10aa73ece7d114950ce01b837b28631634385542f8b1a0462a16d261085550ae31690f6a853008c144542783f61142a12c4b12781508e01380dd05c904e638681389fdb48447f6906aa843) (ReplayFast.packedGroup 6 0x1dd2af5c3e5046a078aaf4c5c70b9a17e410380e6ab7f56fc5c155e78c7609fc330425d84ba0b92af2c1fb1ff5578e0f181df02124a42af0c1a502560782aefc3771ff557764ba8fb9006d576e01b81a329f54ba631992e897ef16a45fb55d985860bc2addc5e91c8e072c3114e478bd248926f3cb490ba62d0a66fcde719be391c65755af84d256baad2c2e908493c6e16095ba9d93027c05083d89b431cb40f14d9b814656926c7cd8f1e3636841768ed69b1f363c17482ef1b35363e6c782eb1d91575e2eb8bbcabab567ca8d5579834a55e2ae9c33306721aeaae8c33305b9573e030865ea2bb011c8ae55cda8fe0edaae5c203021e056aae4c2051ff548160189204ab4b118c01b4dc5ab4a2e9a664ccc91be632e40b28dc4ab8f2aac1498c129c934154007884499933384664816b1c9133860af816119c1571619e82e4ab871a9416355c188de140aadfcb7b0b4a2daaadecd151e560adc78055bb8da21aeaadcc341055556de0e481cd032156d692795130b3556ce2ae84b6ab630ea41da55afaa16498483555ad877e26427dcc591034a3ee4a8985cc9f73171c2e48505034a3ee2718c1a10b91346e68d8e30ab57567c38555a9807a0202437c86f0d51562607f81e9201d4c16230927a99cf562467393051d79569e13482baab4b16945cc55a384d241aaad0c3930b3d567e1ba959ea24f016c893559781c612daac4d5972b11567e1bb8036ab3b154c2be559b86860aaaaccc9cf0b522f8a9aec06926b954f64f2953d182d565e15c82b319e5565668b8f2f056e3c12ac9c58d06ee1c2aac8c1e303c2089c7fd4fed96a63fb45d7558f816e14caac6c151074d562e2cd95078e120e82734d5071799346e73481611a35562677393051a05561e1be8466ab0b017c09a558383421732894c10b22515606071823eaaff0ebc1d0557d8e1604442cf557b84921f8aabcc5910b914fce1f6915680530f9c31b86c705aa1aec01481a727e61cf41eb4029805255e431b86c705aa1aec3d28cd2aaef41743dd40298d8e18dc16a86bf0d76156c28180290c6e1b1c16a86bb0d7e156c05183e70dca039c20c9576aaf31c3c8bec6c71f8d100e201917caaef067c1eb4ff18ea608d47f8491d8c5a09dc48e8f76aad703741f085f123564ffc94c8419082e08cc6f4956aaaeb147c39a5573a6ae0dfaab8c59f2346166a5f7cbdf0ba62fbaab7c2c12add28761778a1caadf13a4355556d8466189aab5c74b299608ae30f822b0c4d55a631686a6a177156c85d5567882a46aaab2c6d121d5558e11993fea92f09dca4b54038e9e17c4a0191aaaac3101c8d54fe78ea63f9aaafc2332539500e9fc9403253a188aa9cd495159515d62ba82f6aa4b211c42855018e9e3fda928c74f24a12ffe60785d317fd53ce1f08419033e0f52a68c41729e60f4aa65c57701cd4ebea65864c8c7f1c2c31f93aea94718b4a515367a6ce1932a60c3531ece184c2155307882a5302917c7ef10490f360d3950081bb0f3406e8c11079a03741418ada923b1be498d43cd879a48bc60a8b0b0c5a53445a5930704ee24745bd54d1a45e305458583cd07c22f145a582772ac22deca6d82c1287355147b143cda45e0f3460b538d905a1dfa9b3c87726cd48be14183e1245e557a983d2ed0c06101c1f08fe5033e027c6e893072a72039a917d4b30ba25494a6882772ac22de49c689db0b5248bca1c55618c5a247259ecb3d0e3d557e14183cd2a011c76389871caabb0b0417855438e322cf67ba8d7c879b0f3406e8c11079a2cf460a54c186e653049f34b3d879a1c3459e8b0b1696550c5bd53b986aa4ee46be555990f221cc4158893084a54d43784aa5954a174c55a55558166078a85dc0a3217552fe13894bea3db09dc8f6555384ee0d3c1784e5f82c2397aaa7c78d108e4eb2aa6c62d0d51552e1388916aa8b15d46be4fa5875e3e922bac7f510f10f3638680dd07c22cf4aa283cd1fca101c0d381a3033e4fd4368925302b615d4a928adb171215bc3778893296648be43982771afa53425c4c5d117c12566136898c8aeb101caac93f5034e1d241f087230d261baca9c833907a6114438481c90b3e13542688fcd0a610f3606e870d167a55141e685752a4a256456dc5d1181125664ac8b890ba22b6c58d891704e229625c4c27706a617445f0856f17121bd24acc5d1178515d61f081a72a9a553c38485750b9a48bc1eb80a30c02105c4ac80e6922f520c48b8d7c9713224c4398ff31afa2e22aa1c36b2a2309dc98dd31b1af953de1a990dba1b61bd2a10c3531ece4a6ea9d84249283250437a457586f20f2caa143cdaa8a03741f0857525364c3434982852842069c1e6841727ea0cfc1e983690ba25444605931d1811508698687491f4a0f84a104575aaa6069ca9243cda61a1a4c3a48fa5013e1c3459e83e1055e0f3406f85750c0612b4aa595590b3605e40bf817d141e162c97d81e309c6016ca7b43cda61a1a4c37593f5079a2564aaa555b8c661c54369866f852619baaacc74927ea555e2b08742aaab067c1f092acaaa71d24aa283e125364c347d2942185065544a10870906f20dec2cf807309aa12a42688fcd0a6202740598036a8430f84a108bcf07b20f54013833d0832552c073555182f205f40ee554faa9a0f84a108bcf07b20f54013833d0832039aaa6c5ff09ea)) (q (ReplayFast.packedGroup 6 0x45e41a28e42a6db46ac8759387081a103c8324c8b8f024dca62fc1ed26d9317662f8c8b18b95c6643287c2ae2f181c2c05715907220ba7ccc53d1f32590a645c60b0c2a322ab89c529240147f607796430a2247f2b88c78101555c3e0fa9382ae1b32142688c7cae1703d4b0b5709845e17cc31157078e061cc406b8ec9083d5c163899076ae0743b4991870123f2039ab80c5a5182143b6380820121d95bfe2f78e42adfb4c8c39486230c4e17cc7b649ef982616a44f049b3936609dc4f756fb8e1a5be65a989e502422912b7bc11b0e6223a46f2480b8e061cc440553238e024c8a405cec9101558de0259636adeb0db416183c48d0f1a1c34684b10d415bce363863d0d7519be38a866e896b18cc36984b4ade341c4ad356ef87a24774a7656ed8c7a5bae36e86baadd304249fe547987da3d9421282c128f15516aa295d8aa9b0d1caa656e786a65562647cc8f0b9d50e61619438adcb59ec34656e384da35f2b70c46f0b7e142a49dc93b08495b7e13b8800a29b00848a656dd84e22002b6dc6dd27c55b663658660adaf1d249f54f3989923ce2af9d5f3006d58162b096049283250432756d58c0a1d0ab69c5610ab247ba761c6dd0d0d343e2c495c099df3b0c6878cee9d873b0c15b82b51db13b0e76182b91de539be0f781f31cdd5b461aa8a56ad9f183411156cd80ca03cc18f90f0ad971ccc0ef56c982a2167aa75c0ff03d253aa947c45b09de4a3c23c56c7809e02f2b62c05901795b0e0a8818cad73017c0974e778d8e0b541eb83d30e0e04549fe86be9ad35ae473b8d68ad83176c05656bf8d92199ab5ec5ed25d95aee050833f20c95ae60df8d689ac706fc0db8d629d27026404b8e92a5fb152c97e56b781d2020ab5ac1eb01f21e52aabd5570dd55ace19f82e4ad630b040c983bf07ae2eba73dc71505260e2a3b8cf6507da1dc26f9cedf1e5e0acc7824d7f8e9a580c3a14d6d9ada06f40db8d7e9adb35b40df8e7a9bdb375c6a34debad6234ea6edcd4d1bb606e46f94dd59baa06e46f54dd79bda06e46eb56b19b9606e46f04d699af606dc6b456af897a1164124854b2c3139de0de8e7694e72b14539827714c12d6e134826d16b52caeb578b2b04d22b7ab57c27104da2b1a492c92501cd5a4601f9690a69700fc0404ec586823b12763c0a51b1e3b1c67284c51da53b1e175934b098a3b1a980c2b726015ab67fc82aaad5700c409756a9807602a2b51c6370d865a8ab53c10503355a9610793fead47574c87356a187ca077ab4fd2d305b95a762ac85c320d15a6e10283cf23a15a662ac9068ac4f07a40b29626ad2f095433d82aaad2b4b4c1ac47fb8ff60d6ab49c38902895a4615c807ead1f1de442b85acad1b00ec040568b81c615faa74c54f29d10f0e1b883c2ad13433c6e883b6ad0f081c0d54db18a82152c6d85587806a00ccac3508383d2420c09f568582be3502b41c24505315a0641b8788acff07f411f515581f24552b3ec6350d1e1982b3dc25506760aa2b28d651055e044c070815aacf3135c7cf451b8a360bda8bac4c122e959de2319512ac671b0cb19567580ce01a41c7567386860aba9d7c151031d200640086f7275d2006400871aa1e70184879828aace344a409a44718e0a17242e684712a2559be39f85fb2cdb1564281566b8e121672b34c9a10b522c2ab33c5e103361ec443456658d8a04e2204c4090895598e28085c6acc316342cf565f875608c422547f781f614fc3fb554d8c5a21dc43f954d0c9959762fd91e2a3f347e42a8859aacb70b6416680dca06b07ec04f9034acb307ec0d556578d9a0d9ab2ac45b009a1d7ab29c1cd035942e603290b8aca33fe415648e58142027418888e4ac9f19f48da564d807a04040db80f1033657b4040564b83ee4e0ab24c54925e9591e29e92f4ac8b028419d80e6ac87150c22f849eac8304040f3819aa34f132c28991a6ac7f182c0f69110ac7b043c9fe4799807a1e62b1dc43b08621cd2b1cc1f7028d58de22c84bd08ed58d62a785210176008c28156338c6e1aeab14d629104958c60798082ac5f1de4040511f81d200ec88f562d87c20f52b15c54b048a5862b14c8131021589e078821f20ae0202b12c4bf1ea9344e679866b1a250e2e1b883ed07155536aa6826105820c4a909c3df2425588e203918aa42f1b1c90b56218d06566aa1ac75128694e160af9384ac3f02dc8ef53ed8ea64fb2a0ac6cd28293ec61068fb0815b03b40564d658d8a3592b0ec4d5256547d607591f4a4371d2490d55e78d96579ab0dc74f1f49448e0b19122a1570cc4855533780d24cda816c067205944fe193913ea687019c9a15317856a4c5a6c0c0431b015866335909325e1585e264804101014c063e9877900fe001c14c52a382ca4c042618fbf0282005c00292a2ac2b025c808542da85a3f2ab09c35d01cd18963a58624a437486c39f56119fb25612b07c6e90e814936926871aac1b47a43a2560b80be1242b04c741067e53441eb8115035941de83b871aac0f13d42e3560586724adab01c40f081a039a312c5ed0c4939967178d1502c23992b00c31b06320d7417255ff80aa0242afec6bb1ef21a32862cf2b1dba36ac8628f00abf7574c1b055f9813a028c29a55f79eba34c2afac157074957ceacf9430abe31c241d1419981da0662af7c6670cc218e424855ed8f62) (q (ReplayFast.packedGroup 6 0x57411e8c45188e320407a81291861311e0ca876f02fa05ec6428c39188a07f455f870f0dfe1c34b8180e5189204a40798c7706724334a048582825306d43b7819502fa05ec61c803d02ba1e64040801702021dd43bc8c571062400c42b95b708f604a42d78c472dbe2272624c70f0e1a31f426d86a0988b1c3c3869346986332146188b1f990203d4040877310723214387870d163e1a82618cc7d2e06136c850423d8ede07f455f823c963f5c3463f853d094a19a434c4abf832a4c8c58f8151157d2c7e380927691b71c4c46d4abf90165c7a52dca6f16aa09b456749e594b62afc58f49638df60dfa3b7c195023627940c4806f03221c3c398870d0e0230c4622876f12c631240a883b5101629dc5be814b029e166c1388c4d07d64f04828840716f255445ae90631445313653b870f16fa09c46264c4982a22c9a4b1c195023627940c88189186231143b7806f02761c343808387076a202c4b18b53029e166c389871b1146202462787290e6211443878b4d14d6180c3a09613187a3122627c70d16a61c4c1f5838d06e2101c5974963832a046c4f28189032230c4622876f12c61c042cd870d15661c3c60e8271029e052c1c3880b076a01bc3988c4f07d64f048288407181e55445d790631489313e380859b189b1cc439484510e82312638785610672584c873828518de185462c496386d6065408d89e503120e1c3868191076a30c4622876f02761c4c38d88ab11461dac404838f071a0fac4b143cd98921c3c1e68a5692c71ca43988451068e0a3c37f8963189a535c3464c4d8e1e1c3434c4c498e1e52ba4b1c61118c51dbe037813b0e1e1bfc39887290e1a1c044b18c1718222d2c0a781510b360ed45bd836b0e261dbc1c7838d051e571c1f5868d08a21584b0996df161531166188195023627940c4813b0e521c3462281511892305c5a58b7b0e260dac3b7921d07193126387870d18ba31346248c62989b3174387870d0c163244624c4d50d4131160ca811b13ca16640c44c31832a046c4f281890e52188c303870f0e1a166461886a113ca06540ae8c63187e322401e80f1098a30d6b4780809863065408d89e503120544405870d03220ed439486230b32189c2a9820b0c0e01bc0ae84b92dfa16b442b87791862318c61f803d01e20202618c70f0dfe1cc4394870d0d3230c422890cd06721a32618c70f0dfe1c347218341281127960ca870f0e1a1c044f28c5b18c605fc2cf84d90d4127964f28c31186a065430a8c4502fe321464084e11865311661a8615032a0574380859f0b3a31149fb8c331892323462980eb2b3a03fc2868d80988b136426b8c8c98671c3c38686a0986306540ae8c31186631c4634817f189e03fc9c287a30f56400c4328c4d27ee311402181bf0249313625c84e10b5a18546374c33832a0574380808f097230cc642817f18a64e143d588650b5a185487c8c8c9867023c0299039111e06540ae84b909be30cc0bf8c7d190231fc30a853d0b5a4bd461dc83910b530ce380859e98631c0462d8c6318b205fc029888f0b3d279639486070c4e27946188c6320723162618c19502ba30c404793f71f3e31a4622803902fe03ac0df94eb189d279639486270c0e0654387870d0092279461893f70d4205746428c4902fe03ac0df94eb18a530c60ca815d097213842d68c8510b605fc139938518a52796387870d18c6138435043cd84e22c320cac72913ca058c0b6816f079a16a40ca8c5b189a318c619919918b2024c61a84e10c4d06564f283cd264616a40b7816d2dee046c38787310e5e065488d8fff012630c461a8c3b1b9a43b4b7f823901ca3144b09831a98a31c3c4f881212a7130f61368aca9877024c88d870d046a5cac1dd8c85188e138426c8c81262631fa61ac70f18222aac1388b4a9863024c6368c3a832b27941e685ab0b5205bc0b696f702361c3c3868c39187e0eec1db8c31032a5ca45f18c3509c65c0c9f186e90d3130de0d3947e986b1c3c3868c2f89621a620cac9e502de30fc0b18c2f18720f3499185ab0b521ca438081950b3630dc0908b4b186a2d0261bc729147a28d461ac4d50c3d30c638689e502de30e41dd8443187e058c61783cd264616ac2d4816d02361c3c3808c371b9a06542cd912f09a2018454b8b4104e230d20cac1fd0e1a0eec61e8a19169617a45a4943d2b9a30c40ca8b2e987b1c341dd96f702424db451e4c378e1e5ca46088aab169609c463543cd82de05b40b1811b0e1e1c34b7d94ab2a7a5c945598b53183a09c46288c37079a5c8c2218c3b187a31ae61a828500c20a2401a824f19a6125a61dcfcf1ffe01546354c378e625c9c0f143cd8e1a2d4c3878c1d156609c43988c6d187230d421a844318760f340e4909b18625ac461b43cd8e1e1c345a98c1d156609c461a82850e621cbc0f0831703260b041e68fec98db446c7ff8c4518e2138426c8c6f262631b2628c70d07763144b3f8c5aa957046c387870d2e520eec61c8ab316a630747ff94aaae571c34b9483bb2e455ca611a95eb2e4f446c61957258e1a305ab91cc8518fa4e6c61c49e5ae461c344f25723935a5c8cb6e8996ae471c3c4ef50dfa1be590ab90c5210a9e15fab8fd1ab21d64e1c9ff834521da4192b8ec2350c455c6e16a8dd08b0f05642ce401b88ba161c00d56ff8e525bfc0734e438e52) (ReplayFast.packedGroup 6 0x5a1c69d832100d63e746a68d4508b235040c390ef1f56024c69c803909c209141598d4b0a7a03ecb2390151076210469a90490f8a400414b83870712350c13d843524ca34f2b43d0671aa60d0c33d82ab00425a1a833c6d120ce34ccb7e8d3f2d1e5c32b7ed68f1f3a35142a58d4d25ea21048008fff1a725c7c19a96fcae3f34ec197866b048a0a7c6a08389088645fc6a1570d81261384b81c6ed1a95419e0bd90671a965bfe2708092a0cf354c0fe8a0f1a7e419c00e96f701ca5bf61b296fb88863502b7bc06d219a433c69d8c511a795b8607a8082ad63024cb47c1871a815a1e7d58d40acff13046a655cd87323502ae3c54b0949527ea4f8f9eab6f1564b7055b1acf656661ca8d40aabf117c22d8d471a8a54f62698d72a6b302649ac55398132026c69e8d490a9e4a1aa74d0391aa152ee15982b71aa234e464986ed2072352aa57c66b0a96410482c84a100324bc2a55c0fb065e0adca1ec4c325f9508e28e94e8a813170c7e653d583f207c46a785c31a694dd669985991a9d280e5018d40a68f34dc0f591791a85402e69992a120154c8e0f2820f03d2079c6998d35021e170cb1e8ffb253b0f840f1528b80ee350293bc4231a85498682084a4a1270824849815b003e353426084c51a96324c9458d50a12735040bf8f3b99263b162628d4c80ef01dc69b910f02fa043c69a81f1253a350a507c6ed1aa501de0f381ed03d634d46a78d430b2a310403b8ec51a7501de2cc8a0f1a7a351cae5817f19263534262815d00ee36c639e8d5280ef01dc96580091e7501de2a5866b04920264197806f00d23104b0c84a1056e0ad441d88412082210c69f8d3920021df444f838700ee410c6d8815d02fa3afc0408d371a8a00e40f381ed03d634d46a78d43013e043c2ca8fb726ea119c01b407781e201dc69b935b01fa443a6d8d5cb1a6a079c0f88d371a864684aaf91ce98a3354491684b91f3a351426c84e11a8e36c4335845921263142916c815012531467ce8d4501320cbc034866b113e152c22c8387216234dc6a0919d02fe350c04984b909c212846288d4aa43b008c7d3481582fe3502408c66b08b2152c253427b848e0ba413d908d102a20428ffc305224d3d4e26893aa9a5b542c93094e49a4734b469184c31ea534b625d84bf1a594666a9e95990b5616944ee4d698b52304246acd6911a9414e2c98ff89b7305a40b781711b71357607890529ab3356417682e91ab935666ac82eb1c9944beb348b12a1f3053c0c650ed934228340908aca9c6f4aac71b4e39a1da38e42898d4aa1db14642878d48a0c70efc1655051804612da3e4c79d0f913fb60f481449fd3018424b494d81d225327c0c057026d3da6428884709dd3b2602f8136958709c45614e71a5b64b5c18c4e4387760e8a716d00f268637b600b849e9a2f3b7c78282b51a2d28065008dec951717644fe4a019402086c10a89f894032a2c1098a009bdb26644c9821712ed376e7168cbb056e387a6d2c1150355360625e89ce9aef299c5288a8c9aeb130c25d8d249ae701547cf4d6f8bb62fea67fc3eb2a29254e2eb895299c71c242e64c9d9ed23fa47b24c979ae6376a4adc95b0ba6254a648c09d01421cac3968318991b0bb41758dfa99130f747644c83881646aa625c6c7189532063668f8090df028c05091fe8fdb5764161886f0fd931fe161877091a323446e44c7d9aea39c40de8dde98ef4104b214c6f8d92369424395f898db0dcc7644c6b8142027c1b98fc898d306f46bb4c63992e329262ecd6f1bd931266248c5d19320ba464f4c5d85d60bb46724c5b81ae035446c841e98b306e41104c578cd2129a629d0410941314642196b4989b028404f8c4c989f028404f83df07ad31361ee83d69893327467182ef19fd311e364922c988b00d4019837c8cbf1b2432f4c3d86320c6ca1190ce945728ac2ec8ba6987300cc2c785cd2d0e171a50aca1527ca27e2619cbc50bb228c2618d4bb1b1130be2ec8a3e963f2e942ea8a2a957f0f7c55f82d12a052afe01b81a929f5202e05080a322cd1fee16a83df01760c623b7c5fb0e7d1a761b7811f070108f617d8766832b06d48fe4129a646065408d8701025208f434e818d190a13642cf469d847a04a455f876f02361c0434e90ed0b3e12b43fd469d8d3a08f4094870f0e1a1c04617859e8d3b1dbc0ca81870d3a04a40ae870d187e314c63c803d01fe03cc58f423d8ede065411e81871866202c61f47fb8e624f5447487fa901700f40ca876f02521c3455f823d0d3a057462980ff1016323407a8b1f81021dcc139970f0286321c1c384350769202e380859d0b3e15742c147fb8e061c34a008443219a56c234ec129157e1dbc0ca87010972167c2ce855d047a061c6228c3f099a160c64643cd81fe050a125c24504960dfa14dc245056a0a6a11ec70f0e1a1a8464241298ede06540be8c85188a06543b7817d02f630e401e8c8502ba04a464080f501021dcc3bc883910ae08f423985ad0c12320c1e6859909c50f36387870d0d3a166433493c518fd08f63b7819502fa05ec61c815d007a2c7c094c1950ede04a40be817b187200f40ae870f02a2202cb81823d050a31a41e68a6b187a2d3211ec31d08421cc439482e706ba113463b834101e631cc04082b70ff504a60ca815110161dbc0ca817d02f630e401e8c85157e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1425c8fab1a6e13846a580f91c595d56baa86691f5634dc6a8867b0cfa354c6a390672eb3059c6a650678a963e746a283871f5634dc07097631a96138404990671a865d6407b8d411a7e0eac1b257638a96116407c84bb2eb212846a1883f040a08347df92792c72353abaac0e105560abc0108035070e3f3c7cf815d1aa256c67d58d371f3a499c2708d4d1a8a351c6a58fed1f82591a03dc0e1192601ec96882af1a720ae49388d3f2b6234ca03dcd51192601940f280e10cd219ec33e8d531a8e152c03d8d330412080c0fe8d431a6a34dc198809701e23afc3c68d4520925d54154967b048634f416282e706a20d8469f575581b6035462082a524e20e740a984671a7101ee6a8867b1aa619f46a3854b192601ec64980e10552093469c82b91a7e56c61b28c931a820ae469f844308665d5469b407b9a8e354c33481e5070e05143d58843094a129c03d8013002e40b4198832b2b62350aad6c0e122e35cec15550e9992607941268d39007e5d8c8b88d4303fe08241028d371a6649e407890e8a2e3324c126976304aa34f412b83eb22e234dc0fd8d3507b656b28b8c2551a7a324c12697631a7200fc078807f0ef61ff48819170aec734e415c91719aa245c469f57618f56210c25247639a9a03840ae975b19263eac69b8fcf02ce00846998d410ec634ec1cc82a88ec73534bad8c931f5634dc0b38d33040634d419687631aa15d7eb2485e58bca5d7642c883e8ec705c4649815d2736351404984d909c2351c6a580f90ec55d6e6a692a102e207f469b50aba15634fa45ac3872cf634f4195809901c20aa41268d3904b2008415786d103ca22d47cf970d0972351c2a58e2d01f2352c2708684916b324c45a8d510a9619f46a357559aa2324c0788d4303ca03840329755070e4fa4b3d82af1a7234f433e867b1a8e354c2a597310eee3b149a557559aa2324c0788d4301c23104baa8d39057234fc8b88d5306625d646a3867d05564b6c69e90530132353c2a69030a2e3038c070867b232a0d9437592db07c645c2bacc1e50662152cbabd343206202640098d3d094e19a496d57559aa2324c07880e1049a47c49688d470cd219ec6a9854b1d7e49cc6a250c1a18234d2ba9c2f906c11e3e082809703ca03843c755b1ab6234f285ec66921795d4619a92d7055e49c469c574f8a765ac622d84eead0f0d0c2af86eaa71714f4429904125e9419e1a08fab1a6e07a47c68f9f1a8a008422c82ab0cd24e2c0a24fff801e04fa7d5cd512d62351c8338d532e9e35347d585490a7a353c6a584e11f453eae7ce8d452d0e34ec8338d5328ee4bd47d588411a664004858817b070e3ffcba88d38ad631364b585751848a0a5c159974f9a824fec69f574d868a4eac2af802f01cd4dee1df819ca18707d403383890022410c8159059002a0a7a008c00f0022430a75cc29f0f4e3ae27d0cd5301ca15042a5854d0a8e352c6a38d4f1a9212cc2588fa10c7a4dec94f4fa189623f342f48fa0ad070ad4b41574b86220ba415c8a52ae93108c42287bb0f261f441c3839923e6447469983bd1a6a05948168d5d01fa5cd2ba3c1e903d65d16699839f1a855d0e1238327056a0a62803d00701055d0680490a8ae7f05740b291e782b634ca8c4c1f703e607b46998d351a6e479c8c48c92ae7719ec6a8521d9a9644b626a8d508d031a0438547c58d460b9213dc32f225a5cec6a3855104f65cfc3348f8b243a354213dc06d0f9e1f4c82487c51f7e051482a8389000a041493c8d43013e023c10292871a72039c69e833704f634fab9fd2f3011e34e2b9dd12d065e19ac2a5973b259a20442538d491a8a115c28e973d80aa1242b9dc83f10823efc8009055002a0a62896c4b909ae13746a38d4508b2152c4089619107e005489656939a6607a49db84e11aa14ede7c68d451f3e023c7248d391a8e0acc4088d411a7e20fc8c08fbf2d26350a724c0531a720acc69f922d1a66350404981871a6e07a40ae8d51048a01a402a8d4500464eac6a9832f1c92352c8c091b91a8619a41c493b7053d392669981e9012605746a680f91f2e131c30a85411a92155cb0a8d351c9215cc2868e8f1a1e1672724c853109e40cc7244f978a76026c07c84d91f3a024c7cf8d452556008c9d58d5324ce34ec034832f1a8205fc6a68d330c2a131c0f48f96a4cf136433e9267096d5ce600e80a31a9235447cf84e11a961364b4b8d46ae6f01b40735685870e0e541cf8d332d0a407ab9ac1b503555cce69a83bd03555cc604c832920855cbe19083271a7e433c69e5271856a35041cc8d3a88cf119c938572d80e23104b48807f1a7200e41268041006e119c6a2572b83ea5ca66a083991a655a5eb3f9696ae4f353c6d8c6ed1b615c8e8178224ad2f3e7495580f90a7635348ba8c7710a551de18e831f06420c9469e8d3b2d2e354a8c4d67f1a7e03ec15c803f01061dcc41c914d1aa6156cb218d48a29b1bb469f4a058546095c12a824d06220f7c1e9918904aa09341ef83190d8e1b3412b8fc905460a9401a803100e2078c0d68a051a9651dc2fc8924940b09541ef824d06321b2c36682e71a7a19a41de82430a7a28146a9832b2e4612e425d914d1a89281612a824d06220a945028d50ae4b10cc6a05723a11a49843f2571f8a82354ab86c0212dfb3e7cb47c4d91aa143be33e8d509f57) (ReplayFast.packedGroup 6 0x824102820d1a6649e46a7860d2eb235341ce9054801f05046a5814f001e08bc0dd8d3700f634ec03481e5065a43c43e082911a66082c6a7860d08d60a54112446b81c2108421183651a7d0a5610587631a9d0a4603d8d3b0282352c0a7832d218508be0a08d4b029e01ec69d8097019234d410182051a66430c6a141bb8282352c0a7807b1a7607947d581fd03f607fc6498d331a6a49e46a18097065a0e24bad902c829f03d407c822e81b73eac69b400f8cd206ec6a3800f19265a3c7d58d370376351c0a08d4b00f634ec07184b7249e008c230846b1a9214c4048809b255605740a78d33266e350c102820d1a6a173c6a785bd17b1003e007807b1a760cb414a82911a8642dc80480da801f19a40dd8d4701c6003c45acd45236a3542007d75b0282352c03d8d3b00d207940209617116a1dcc1498273108a025c0078d35027e080c69948a180823512432c4bb22e506ee0a08d4b0a7a06ec69982031a6a025c0f2807b1a7601a40fe8d3701f208246a1832d21e2216410584679a9e4afc6a641bb9a9a05046a5853d00f634ec0dd8d371f5607ec0ff8c931a6a350c07a88a0837705046a584c10c2a059c0dd839d8f5621942d64141828235420ddc16700f634ec7f681bb08cd05060a08c931f5634dc03d8d3b188240bc69f832101ee0e72817c4e101c603841b083650b063dc4b45439d8282324c270839d149f0574049439d8282324c270807b1a76423c6a7903b149e025c0078d35040608146998d43073a0e24817508fa11e082c699508f840e34d41068d4300f634ec1c4908f205f1e9c817503b8a9240ec6a3502f9a8601ec69d8141192640e469c824509c203849d9829f056619a46a080931a7e4d441b294350d3d293e0a08c9309c201ec69d806903ca43c47df922d149e34ca808c17f0125293e0a08c931f5634dc03d8d3b073a49e410293371a850e760f2905482830e746a181ff0412081469b8d3324f2293c7df8140949f35441ce8d43041a353c85b82091a66081493c81ff1a6e03c452790111a8e40ec69a809700f634ec03481e50ef242b469c902f21e140ee2a685451aa643a46a4502f80f634ec070832706424302808c39d1a86081469a809703fe34dc078820d1a9e08246999279216e01ec69d81e501c215249c0935d20223efc69f83270ef234f485697531a71293e25c84db1a8a01049e39380873b354403d8d3b03ca0384196903b1a66080c10581fd1a6a353c69b809701e25d6c1ce8d3f205e45943dd8a4ea2cb01ec69d806903ca4b1c4228d490a9a15246a98d4709aa43a623493aa873b5d6c81d8d3303fa34dc078820b1a9e01ec69d81e5056e108c1ce8a4f844a182c6a6439da07634cc0fe8d3701e2080c69a80970416353c03d8d3b065a01a40f287bd0f7641244228a4f0a92354c1ce8d46a0775d6c03d8d3b071207940a2807b1a760e2419681e501c21ea43e8900121d20adc81d8d3ea20710841fe50e980f634ec1c481e501c245949d990d301e634e4860cd3d2ea634fa804d009010d42de0ff82091a6e059469948b5aeb601ec69d806903ca409404b8d350406081445a5067a5a60b92831c51d0afd293e06380d100f634ec0f2854d1a9e082c10688b5a016350a233c3891a850e7606380d100f634ec0f280e30bba15146a484692016080c69a92c926f21a8c69e824920c5095e07b80f3045f34dc7d58c9283770794104820525f234ca0a9c0f32d21036e0ff8209040a34dc8608d3280f708bc03d8c932b9a06ea03dd75b01b608bc0fe8d3701e2080c69a82091a8601ec070807f0ee61dec82e87fd02a60aa4b3d8243049a34f469c9103058a42dc69f4153ab9a08ba06dc22f01c2036c06a8c41007e010469c8d45049a0aa41ce815308cd08be03d8d3304ae354c8338c93149e5d6c45a822ea0cf27dc8338d50a15756646a1506783760e1c12b8d531a6603848558d4720ce19a41558021006a56c47cf50ab81c25c3480fc67d0555293e699807b03ca0384649975b045e03c46a692c11f7e1de4043807f098a00fc6a88d4723e234e212bc2572b5927de69986859f565d6469b42578042095c3428fce84af095c6498d33041e05940c490e884af093412a8d3d04ae01ec69b81fb03fe34d41ed8d431a820efc9fd878f9a7a34e469f831105d2293a117cd3703fe350c1008d4f03f634d4070822f055256b41c38d53203e153419887a90f1e1f4407990aa845f34dc0ff8d4303f634d403d80e301c2036c06a825704aa34f41ed83bf132208bca288a810bb227da97cd27920a91a160dd8fab1882062c1c88685238a5d8a342cfab0316057469981bb070e34dc7f687a30f521ec43e885a11a8e06ec1c88395070e3eac69b807b01c2081c93c973b04aa4b6c97c95ad0cd218f46a990670d095cee1038d351a8634f41ed83bf223a460c10b85f3150106ee7d58d3700f60384154967b04ae34f4b9d820d040e350c69a81db07b60efc0dd89f6ae77038415480211f9e5c340a785a080f70384b9d8d332eaa01ecbb282a90042205640a8fceaecb5cecb945755ae7634cc070815d2eb6324c7e780212b9a0aa2b9dd73b2eaa324cbad807aae77038415480212e7605747e7975b19255cee07082a9006a01ecb9d9763a4ce3542b9dc0e1055e5cec6a380e10552008403d8f9f2cf634f404c8259055e07946a9854b0656)) (q (ReplayFast.packedGroup 6 0x6742a585470b6a351c7e68d488f730b9497b82de81a35734068467389e60ef43e240db98821c2c33b8d5081a300c415440c981920c7401882a9019203446a9833121550346064831d006245c2066c6731aa10326007802b063a032401280e6819334ec1978d530ab635242af8d4708be15846a7802526a2352c1938d3d064234fc1968d4301a2033406580c9063a03f401886e305be0b9417c83bd079e34e469a82450b7a3f143d987b90eb621ac01f85e31926183406d5351865e354c00785552e5d4d1e35a870aa593156c35992c8a66f07e403b83971a85177e2ab88b50bbe324a501c4b90c12053c0fb81f303f234cc69a8d431406585c3be88550bbe4592501c15d1405177e304853f029e585c3b9877d10ce2154459850d1f2a16d42ef52f980ca182429f814f108a213c45991650a1a3e542da80d2a4fb31048298d4f04b235343048d5304aa34f401a802124fa12dcb2784b91a8a3da494285891ff13da62a085651a9238e48b286a508b63da293ecd531a7a155c2568d490d821a9493e92c79f3e324a93ec609099a43ac5f952798d32354284bc375297a531a0ddc5410a96151c6a58d471a92028c446400582ca07a407e800524f25cd484b413f83ea059409f9741029e06ec040413f83ea019c0a780030012001401f813f1a721eac81992d7108619a44458d470d06354c93bc5410662410a8d0cd4303f246846a7527180d234f404c8d430ee61ddc42292c51a9e35048d0cd4303ea34cc0f88d35021e07ac69b800f00ee05f422191a1072608fc0e583d30bd23fea8f8c77310721dd425c918109aa136c6a18d471a8a35341968459238234f4124935b01fa47c419c8d530a9619ac25051f1a38234f48c08d430ef21f043b9905d001e0d941b08f9b08420b9c69b908d058a05c40f583bd1a6a5cd410f51c186665d4a8bfc2b72c61314e30681ed1a8e14f4baf8d4c80db35146a384590a7a01ac05184b9029e003c2ac917f1aa6470469b91f100da5cdc86690cf066e34ec69e8d430cd607ac6299730a3e3159427151c18aca3eac271517f8ab2159400783392e6e138a860c86b1086351486096471a8d430625c8615029e45fc6a7853f03da15cc28690c11f2945fe6a88a0f09721854107814f0abe01cc26c8679236a324c6a281712c2e1de43be87c110aa4594051934722f249dc1125165829e15946a48e390a7615ca874c55f001e0ce4b9b801d2df943062da85e0a07f34ec1228d4725e21f5c42188111ae635123b1cfab1a6e1384049815d08d6353c0f6800f00da5ce48328d530a9a3e7c7ce8d45207234e433490c11a76091419787631a8e3e147248607053247043e947639f5634dc0ae846b1a9e07b481f922d0ec540fe81f92f0a1831384049907b293e0eac6a050658672419285ec2b329d234e2843c4590a9612f433484a110861df402090b71a6e421c69d90ad297634fa843c04108b2152c25e86690942210c3be904100d6421c69f80f30572020469c92a120460e646a1967b00ee5cc469e5087897a010485b90871a6d42de0788171010142b6334849b0da23eac649800f188234ec345832f215a0ad46a08d3923023e6c95c8443060e0be41818d4301ca34f47c98249047e160c0be84db1a6635141c4829f207f40fc40850ad8da234ec3348d411f364ae419982e72de634f444096af0d4a3514a118d48907b20f40fc8d431bdb5c948bf483d8986053c2a5806b0656026487888450f2a3efc3b98843215a20f43358d3b25ae4f7469c8387007e020cba88d331bda58e241ec0990656152c035814f107942b6035814f0f2a210c85e5083866a0d841b2853d0ab21f8c6a490bf108221848418d3d0656423e35286daa1070cd417385591a9242fc41d90492076210c3be84c307c6053c17c967b04aa0bf469c96d32c0200fc20080831a8649c41988d3303ea22da81dd2db055640b669e82431ce30cacae147e38cd21f8c69d833527ba0d941b083e31ce21b2c34c83ad1a811f8e8168c930cd214f40a7806b001e19ac6a9856106721bac39e86a31a863ffc86780e71a7a027c12487e31a693ffe196806f1a6607d41c48d4127f64c2c69b842102ca0ff440d881d20663ffc878502d801e3eac69b97392d2e35242ac90cd2e6e34ec19c866b1aa5402696d8d3a88d735346a88553045e351c7d58d3700da003c81c8d3908d634fc8678f9d1a7a5ce46a280e7219a45ec22c84bd067234ec6a18d5303d658ac6288763a76e34ca235cf8d2072154c1178d4700da003c6a28459097a1d8c6a480a301ce3504a3b8fab1a6e03dc1a38d39202234cc0f48bd90a96354c1a1833f1a7634f418882b308d52f669a1849e8ec708bc6a38d45097a51dc7d58d3701ee026c2a18d41202234cc0f48e2c88d70ba4529422f845e354414ac023111d08bead9822f052343bc69d427b801e0c74b9b422f8aba166469985932b6619a40078c4104f6352c117814f1aa219e47de8d53065e58548618d3524fa350a117c27b1a961504117427b8b320504117cd53275635420a0cfab1a6e34cc0f4969304f5003e1178c93001e12e40a08d4b1a9a35cc2638d44845f003c0a08d4b037713346a6407bac2e3512007cd4d00f634ec0a08d4b001e14fc6a7820d1a86082c6998389040234dc1039279029e18540b3846b2105003e0a08d4b03ca06ec69b800f1a86) (q (ReplayFast.packedGroup 6 0x43c69a80970b6a0a1c3ba878d0a8614f424e8d491a9645fc7c388a0850f16d403b80791aa60ce41a28111021e0cfc1ed8d351a8634f41df801f1a7e0d0c69d80db0f1e350412480c91aa219cc64980e5006600c48248831058a0b2c17386a3050e142c324865d1a92351422f84eb097e010423c467382fe3f3a06dc2b7102a324a068c07700f2354c1a18d3b00d2043c69a83451a860cfc69e83bf04920ce469f8257019a039404b80c901fa00cc3e7905920921ec482182cb033a150c35180da80f3033403b810f1a6a025c0898111019231040688d3f06660cd469e8d3b0ce601e46288c931aa21a2c7dd8d468d1734ec034854b0f1a053c0788d4b1a6e42b46a640798ce61f3c03b80d11a7e0cd469d8069021e34d419b8d43066634f41df824902220f6c0668097019242ac3c6868b1a8e19ac9788c511a82324c07880791a6e05f44e3468b80ee034469f810f066e04443688fd10e8d19ce0878d3500ee034469f83371a860ccc69e83bf066a34ec12480cd01ca032407e803320921ec4165819d0d461a9406dc5b50a163522068c0d11a763504088811300620e6406d82ac81a352ec12b80cd00ee03940878d35012e00cc0688d4f0a9a19cc649868b1a8e1e2c33487c5ad1e12da3c5c68b1a8e095c97f8d392d1e023a345c2570cd64bfc69c86ed29d2352a339c0cd00d2043c69a80970192410c8208793200219cc6a3866b26064bc2339c0cd021e34d404b80c900ee039408981110066310427985cf89723ef46a844f38f1642e4334804111690346855828f04ae01dc0728113022200cc62080d119261bb46a88d4b2072138469c8fbd207d03460668069021e34d404b80c9208616646a38ec5295d033603b80e5021e34d406480250056030c0f981e703e2353c69b8d4322f23eaca0083411aa6324c69f8d3b056e16646a38ec525f901de0158025001e039c0668d4301a234ec034810f1a6a025c08880c9005614e4339807709e6173c6a3868b1aa6445c2b0855b17da352a345d4bb1a7e35048cd84331f920d7a2e7c4f301a234ec33980771a7a092429c80cd1a8601a40878d35012e032407e855d0aae157c6a78d491aa607cc2de86a50f2a420442683bd1162557c64982b71a82466c69f44f381a234ec33980771a7a043c69a81130d16351c2ae85570abe353c2e78d491aa607cc2de86a509e62aea345c68b1a96034469d867300ee34f429c8069021e34d404b80c90f8a354c2b0855b17db353c6a481f32cfe43823e2c2490a72043c69a80c925e219ac3eb9359108607cc8498d4f08be15646a4468b8ce601dc69e8539019a350c0688d3b021e34d4064802b0aa2445c2a98d471aa6353c33581f326b119ce0668d4301a234ec0878d350226053c8b88d4b1aa615442a9854f1a8e353c2e78d490cd616f4339868b192603cc0788d3f1a6e353426290ad17da052c2bc91ce8d1734d40a78d4b0a9e35242a98d4f0b7a15446a98fab1a6e03dc69f87c50ec61a2a3e2cd3b029e352c2a88d470cd62ae2339d4bb1bda34fa03bc0cd1a8619cc6a0839700ed19ce29c80cd1a86034469d8069021e34d404b80c921e21e4c821879520424004820884d0ce6354c3e285570a9e351c6a5866b2126006497894bb1a7e5c941b250938a7259fc25047c5821e34d404b80c90a72034469d806921e240843ca884d0ce6354c8219041019a350c07e801f0062352427982e5077a3f146a7855d0aa6351c6a5866b08be42fc2508c930972424c0a4809089e735246a98539012e03240348795109a410c82086a3246e13cc2de8d4f0aba154c6a38d4b0cd6117c250856b09dd13ce29c8033003e13cc278845f08b614346a38d45092613446a846738a7203f4018855f0ac2156c6a38d4f1a9216f47e2845f0ce503360688d3b00d2043c69a80970222032407e803107d607c43e29171259a408406685390abe15842ad87951a8e353c6a4884d0b7a3f1422f83bf257e13ca066c7c50226044462080cd259a40843e29171021e34d40f883eb01a234ec089811101fa00cc01892cb268e4bdc6a493510f723ed469e85b526f54bde01987c522e2043c69a81f101a234ec088811325964b3481083eb01fa00c497b87b91a7a0efc2dd819ca5ef01a462086a30e161ad497b53478f8a45c40878d3501a234ec019811102264b2c966902107d603f40188c411a9e4d6c6a48fc5077e34f49a387b8a6b734d49a885c90a154d4603486a30d6e4bdeabd8d3ca59731049658d4f0a8a3524964d2c90e154b2e62085991a8e4b2c2a18d48a59b1f140878d3503e2025c06480d11a7601a48b890f100560094007853901cd4b2e37586b30e1545c6012802b001e053c07385551a951f160878d3501a234ec012802b001e354c3e2814f01ce352c2a885530a9e351c6a78d490b7a45c295fc6a30f7234f28b8d2cd2eba179a3e2cd53021e34d40f880d11a7601a404b80c90f8a42ac878904310b241040a591711a8e20449658d45097257fc79d5171821e34d40f88033004a00ac00785991a9e35342f392bf0b6a16f46a58d49237255247ca47c59aa6043c69a81f107d6034469d8069012e044c08880c901fa00cc0188c410e1618f43dc8d3d04920efc3e282cb0d4a352485590f1204206742da8fb50e8d42ae088810f0a9a152c6a78fd11a8d1f1604b80c901fa1f9c82490210f1a) (ReplayFast.packedGroup 6 0x34eca5d92fc8ce73534262902327a6350c1cc8d33254207d471640db864a095c06d92db297634ea2e7c4c50996351c6a28551236905060a08d3a89d718dc3324299807e0c9412b92fd010634ec3b9807120ba0a6224ecd3d03d65cc214cc00f064a49a497e8d3d2c8a34ea06dc4c525fa4022064c5551aa2003c24e8d4d1aa2350406d8d3f0b9e19cc649832100d20a6469b82570aaa003c0b884eb010e1de43e080c909b6351402086850d02350c46180e70d16027c0f38d348d17155400780e72a7201dc812468182e21a02342c257068a350c340c1eb0846184411240c984ae1554007858311de4d3430380e7068a350c0f580c88ce73e9c2708093004640440ae93ab08d616822e7c555001e0d7c69d82b7217a324a14cc555001e3eac6498299056e127669d835f868619ec6db42999a9a095c2aa835f0b9e34f43b9905d093a34ec1a182988b9f3eac649855500063104275808701064a8401c8041007e443c6a28d390726136c32e916a89d7132c2628d451a8e19e48da449d8006003c80e904521a619a41c3910f1a660e246a18345086a1bac351913e86bf003c154d34d2d750a6600780710cf6591496886eb1a7a34e43519268828f11847a940db9aa21554620833901b6051c2bf82919a820d9422286cd06c1051e33d8d3b0ec6324c33484b909b635346a280411a824fec8c08d371a8603c485b832d0ee647c480e96831a71036e19c8c4123d20d948be836081a30e1c1cf83652206350a016d6fb1a6d0046368800f0682004469e80d11a8e19f4155802d24fa22346a540118a8e4b6c41c86690cfa00446a340d18682117c41c905d0a8e1a9406892691a72315c96840d18a8e20b422f88a90b6a20e469f8c570d4a0d04139905d0006003c9ee82ab2076090c17382cb077a0d7c7fd84371a6a5a1469b40cd9ff634d2064c423044901de001802d003a00bc0518d491aa2150c6a3867909aa49ea012c6b72d65000e03b80032cc1004622f84a68007033464980030cd200441c380771a66032401980250056310406d8d3b0712350c6a080d1018607dc0f481ef027a353c69b8d350aba10d408a811724ca500469e8d3f04920adc14c901d0ee6173c04340d180ee34cc00880db1a7635041c48d43019a324c06880030cd20e1c03380c90066007c012802b001e31040a382911a7e22342198d4b083e053ca7a82a9056a354469c86750cf21c2c6a981171a6a025c3c988610db61a8c1b383df1fa90aa6019802b004a007c03b8d3300220e246a180c9000619a406880cd1926051c1c3800f1a820a4469f8433083e53d44468d4b029e4d6469e9265285d0a46064825701a2000c33480cd19260adc9ac8d3d00ee34cc00883891a86051c6a880030cea00441c38033003e00940158031001e31042c69433083e5a548be82e4828f0cdc19e8d3f1a7a095c15b935881b743bc00140cd800612c40668077045e16342ce40d181b603446a140db800600441c380771a6600c41c48d3b0d0659ec7d082a881a314e400180250056003c0739287068a3e82066c07713ed01ee6a192871a79000e019807b096e487403d80771a66009401580cd1a9e000c0f481f51a6e350ca008db11a7d000e019807701a2324c950814f1a6603f482a80031f7e15043bc8d532c2e35147a98d5081a300cc03d87c4819b163403b85dd0b39000e019807b096e12e403b8d33019203f40669055201e3efc001962e819b01dc950407b80ee34cc06480fd0a7215742ab85511a9e35246a581f70136053c8078d330d0a4a84649401180ee34cc06480fd002214e42ae85570aa2353c6a48d4b03ee026c0a7902a8023007c03d92c7002234fc12b803300f612dc334807701924a840a38fbf26020a42008c0111a9600cc03d84b7004a00ac00780d1111a41948678fa0802300cc03d84b70cd201dc69980c9029e00446a78d4d093a324c06d81472542133469f87a91f7e033480087791a760204003829e893b3eac11781671a6d036e6a680770192051c3d48fbf25424004266877909d60a1c69d4011829e00cc03d84b70cd2163403b8d33019203f462081f70a7e40ac04b80111a6a34ec08a868080f701dc06d8fbf0ef21274649807b1a76033469f912d1a964a84275c2572c2e3514b278d50819b00c400780d1066a033203dc49d1926036c7df87790f52400425c80c9050e01ec69f80c701a1127606d87ab10aa12e47d584d709a634dc6a58d451a9a18548b290c11a7e0344874971e80f701dc6a884d509a24a8403d8d4a833b06740414287856e45fc0cec007052d036e03b8d3301b607a469b8fab1926051e03b8d3301fa4a840a140db80ee34cc07e814681a301dc6998067019203f401980d1066a0cdc1998d3b1a8634f40fa80992166410c0a78d4b225a12dc3348e850f4e3a22068c0250056003c07340cd8376354c34182aa80f30e1c1564077819203f40198c41021e04440898d35012e01dc06680791aa60ce41a2833f068634fc6a18d3d1a76095c1df806901a2351c2cc8d4f259235247e285452031034603b80791aa60d0c69d833f1a7a092400f83391a7e036c6a8810f1a6a0d146a183bf02220f6c066811301fa00c4620878f01a206743db87e9058a0b9c8b040d1803e01dc03c8d53068634ec19c8d3f01b60cfc69e80d11a82092406482990ce6324c0348257019a)))) (q (q (ReplayFast.packedGroup 6 0x14e46a3806d19260be40168d4b029e130c3ab932d01ca31046a992f11a7603446a485591a9e20f469e917706ca037e2228d4081a314e46a382f900da324c0168d4b0986053c99687571aa64bc469d8d5109d2420c2b1402d85f214e407280df01b235440368c93001e03241b290e70a9e354c1b08d4f1a920f8c0168041007e351469c84db0cba0c1c09c86a0805b0b9c1b2802d1a76034469c91c11a7a1a9444040d1a5e64e8c2f2402d88be0d940368c93094e20ec41f90491f7e20741cf838702ca034469990a900590e7e839967b205903460b280d1073e0cc46a145e588be0b9c97982452c561f3c13e84b9209219243508e7128d20bf469e439189865b8213dc27b1a850be61c88d3b0cd2354417c87a51aa619ac6a385e5249e1e2c6a5961d1f1e477c1b3478b85f2503c6a882f90f4a354c1c88d3b0cd6351c33485e5249e35240368c931a7a1e2c6a291b50f1f03941b2478b8d4a15942a38041099238e494786490d35179625c83911a76354417c87a51aa60cbc007807309aa13446a58d450bca433c3c58d3d1a9e02643c7478b801e01cc8678d3d00da324c0208d4b029e35341c88d3b0a821e2c05180e70b320cdc950927101011e2e6a58541029e01b4649800f1a9238e47b4845b0d4a181c30a84ef1a6e212411f877702ba585a2f2c55d0aae353c6a4809b0f1d0be61c88d3b0cd235440368c9305f246541b08d5301ca0c7419b83330cd6351c8da8d45008217949fa869e8bcb35440368c93097213546a58d4d029e1504938846ba16e00b217cc3911a7635440368c9300ca003c1ae85e51a96053c23582f91a8e01cc2688d4500821e2c69e8099064e09243c78d4f0aba039c04f80a31a6a35242cc853b08b64054699478f89a235146a684b900da324c50192f88f1701cc00784ad219d0be623583911a760d742f28d4b0cd235443f18d4f05f21e2c93c42f99a9614f425c814f05ce35440368c930c921d8c69c865d05f2351469e845901325c946a1939d258911ae1c88d3b06ba17946a586691aa21a7c2358d470fc61e2eb9294668ec70ad4122803f2dc209f43e5877a88d73544334869f001e11ac2ae87630abe354a3b1c6d1299911ae039846b01cd17963348d51001e03246a9866b1a8e154444684d508d700bc25b43918cd20cd496b92db27ba0d941b083e306321b2c392927885370a6c01f9006852b05740ad427b886e34da117c0551f9d01b60368d50844734fc8e08d3880f30d841738e7080db08bc6a9806d1a8e136414a93aa80db01b469f947700f2352c0a78fab1a6e088c6998d4d028314f40f48167098205040098e2c845f01b469f80792e0505060b384c1072101b67d58d372e7205040368d52828301e46a58fab1a6e003c87487a71a8e5a5c6a4406d9f3a35147d58d372e7201e46a5806d1f3e293c0118d4d0c2a131c0a08d47045e499c31087c4828301e46a58d4d098e15040a78fab1a6e088c69981e909365a5c22c8bd902821682036cf9d1a8a01e46a58fab1a6e13646a38c532d2e353c0368d48828335242ac827a80f3088c2708a4f08d601e469f85e50b4101e603c80c91aa6088c2708a4f1f3e008c933814080f351dc12b80c91aa613841118d331f5634dc527846b1a9e15340f48d471f4e008402a93431a8a204422c8d3b094e19a403c97568447088c6a584e1245917962a884e10ec6414444742239f5634dc11181ed1a9e16646a3969726463522111cfab1a6e003c1118d3f2e721e2c3d385e51aa6353c2ac96f68f173eac69b8d492d2e1e3c6a345e58bba3e746a28fab0f1615942f284d9111e11a46a6862124ce131c3e2ca9b1c9234ea2f2c53f1f3a35143c58d47097611642f2849e8f4f156c19c97368f1f35247d58f971a6d088e1118d471a82136480842238446351402a84df1a8205fc048478b9f5634dc30a8d4c8447116425d8fab1a6e14f4a3b814f1a9a18546a0806b1f5634dc001800f02fe056c83083871a86127c211883f20821f0440e9043044647cc04b81b52e651a160d58d34872307a45ec42558a7a12ec89c419d9a8e34ec190806b029e14e43768d530ab615846a48d4f0136117cb3f901b0006003c0f681f71a6e34cc7d58c932c86210442190010efa021c0ce815d0d0906ee1a38d530ab635242b08d4f2cfe117c04d806b029e14e412682551a7234f418f901b231205960fb81f92e8904fe09f855f1aa249f480f413f801e36da002cd41000a34fc194809902ca03c41c38399027e34cc6a59031066a003c29c81bb219a01dc6a9400586520b0404c81652e8e03c41c3807100ca000c0078347000a0ae46a08d511a720e64ba4824d1a6614e41c8878f01020e546a280610f151e3e29c8071000600e40208d450f17366cb278d490a86351a1c8c4230ee60e4440b83bd23e50e562658d4c8723000c00787730ef2205c3e0911d1aba5cd469a400582ca5d1c1c38d3f04ae000c00795991a86108c3c583951a820e641c88d332e5a001496c478b9a8634f404f8d3529520efc475439582ca0e1c12b8003077a0dcc8f9881b0eee5cb20b2c1652e5104fe1c38399072a34cc09f8d428d17000c0ae92a120c23502143c2b70642095c001800f0eee4164043828702ba4a84342c38702b51a062308d510dda3d4c6a946739a6607d480540db8a9635341928257098a036c69e80990ce6) (q (ReplayFast.packedGroup 6 0x1a9401380e5000a01b464980d100e234e4016829881a301b464982b91a7201c61269272804f01b46498d45097e009c008833b1a7a00141a3807127a65d2c69c407180da324c6a284bf0082009c00883431aa6152c19d8d3d01320d046a1831d000a01c415c8d3901b63502038c25700da324cb9590b8804f00441a18d530a960cec072800504ae01b464986690cee0a8c0388d4906be35140208459097e009c8fd40719aa634f41a3806d192613a435286c1004e2a7425f8d4524e634e418882e914bd009e0368c93057234e46a092731a8a421c6a6401180e2001412b806d1926019400780271a9640dc6a4809b01a2351c008854308be0ae40648d391a82354c968902327d20e6419286691a8634cc0fa933281a3009c6a58071001e1544073802f1aa219f426a91b88023009c6a58071000a01b4649800f0022353c2a9964501ce34f40648d530d4a034425c82991a724b4443788fe81a301b46498ec511dd00460368c931d8a150c04d80271a96001412b806d192635440648d53064a00443ae90b90cd200fc9688d38802301b46498003001e05940fc81f71a8634cc008815b0ee60574043407981be3502013cd51000a009c33d8a0e804f03446a38005068e003c8a682ab037636da002cd3f1aa200140138d4b00f234ec19a80d18cfa04fa03cc0271a9634fc0028073001e01e406885410a76354c6a483390146039a068c22300f2034469e8327013201b46498d41004e352c0a78d3f000a01cc17c8065001e410c82c8e89070e0a446a983390f4a039c216843318990a4669f82f901a234f419380271a96053c0368c9300ca088c04c904320b23a243ca886b00f20014039800f0522352405180e7066e350c1c48d330b32119a148cd3f05f2034469e8327004e352c0a7806d1926019411180990f2a21b4847422381a235040138d4b029e34fc8c091a080f3034469e8249064e01b46498d41004e352c0a78d3f000a019407285390aba155c2af8d4f1a92354c03c80dfa66e07dc699407981321e4c3f4807881a301b464980d1056a088a068c0271a96053c69f800500e60be40078d4101be433c06885390aba155c2af8d391a9e35246a9824501364bcc197900106060b8206fcd41004e352c0a78d3f000a01cc17c8d5100da324c032800f1a7a0264193904520b2400414880df01ce14e42ae87931a9e0c0e99b8ea71a65037e69e80a311fa037c6a442919a7a02640a7806d1926019419c83371aa6350c8d0927681bf19d433c86c11aa61a9447f40d1a38234fa013cd3f001e3544002855101a234ec0138073219e34f412484d50b0603246a9961d05f20d941b39657066e0b9c6a180df0f9e1f4c82488591ce20b146a48d35249e354c33a96f3250a50242da85e71a9d037e1b3806d19265d0c7448d39070e0c0c6a094570769034619a867d1b6d009e6a880050aa203246a9800f00e6433c69e832b2c3a143417c80d10a3e149c6a48d450a8e1a9422d84ef1096218436d400585f235446208d47000a009c0648d5301be0c1c2bf839f052214342a5806d19260ccc69e80d10a3e149c6a48d450d4a12fc27790d109410e7e22f84591a920d7c6a2430789b6351422c806d1926136c6a280411a9a12e42a584a110861df4235427b8afe3dc42c140df8bca354401380051a8e01b4649827b1a920d7c6a284bf1a8e3544002802704f635241af8d4508b203246a9854b05f201b464980650942037c8208ded060e0d946a18d37066603c424e435f89b6418a183cd47004e03246a9854b1aa2001417c806d1926003c62082b51bda0d9c69c8d411a860c1c1818f930b0608fc26d817d1a9a35146998459071207d42538fc1258109ee6a380270192354c2a582f908be00b4250883b20920d941b3833305ce34f41248e7081bf152cb0c962b049234e48e08d3c805b01b479d4027800a351c17c800f1a96009c6a4835f1a7a028486790cd1a7600b40378d3300da324c13d88b7065a037a13dc1e903ea09ea1afcd4705f201b46498d4b004e352485f88412002053c2b1835f1a760c9c744839f116e0e1c9458d3286bf158c1608d4705f201b46498d4b004e352485f883b108e00146a8800f00e24e9419a892506be43343608dd11aa6027c19586a5115234d445b81971289158e0138d491a8e352c2b185e5a0f634ea2b1c2c105f201b464990bf107641240a78249064e22dc3d28d411aa6468473883372149009e6a38d4b0a7a01b464984c3029e001417c8065004e00b469e83651a820cdc6a191a124c25cc2016c00f2616433a013c005001e028c8668d3b1a8e14f40a782f900da324c032802d1aa60ce4073802700de34cc1cf8d3d0d6e0b942038fff1a850e7e29e806d1926053c03282c11a8210cc6a191a107125cc482c8e88805b14f40368c930986053c17c80650006003c197802d056a34e46a08443086634dc6a181eb238234f4938973120824164250889f00120e1cb9f808081bf5c946a1402d80da324c0a7943c800b351c072802d06c214e4072806d19260194001800f05ce037c399836505fa0c1c69e8d390132091c15a8d3b1a823e6c2198d3703c6350c07881eb000a0ca43c993dd20e61fa450282c50d09037e072836501a3310406f402d85f2351c0368c93188200b46a580d1232a1e942ad8d49217e210c3be8391007e34e418380de81a3) (ReplayFast.packedGroup 6 0x216c42f88390f7e127c06780c704411e4e2a4860b093e1e2e61d85ac8ef744ec3a1475d90761dd424f80c701011d5e0bc909d2daa056a36dc54f0a051a2e2a2860b0bc11a16265963f20ae42da340c16d22aa4014944467782021e62339c545252517be0ef805703b9179e02e805903c1179616194fc8bbf17bc31085510b41173e36394688aeb04240d64563821207ec0d6450980ae02ea279c0e506720ccc94f44f18d7e0c642ad910689431b1499c449d806a0b74171833f13e5124e249849d19ba0ad4750449d85720acc66d44939d3a336415b8e9888db0f3c2e0446b80a60242233c5750c990e7e9148662872b1b1c16a83df06310d7ea3f8dd10802043c96d83a886b71c6c1aa908a868718d434888908677301c14cc29921d50c1e1f381dc86071cb4b8442f9a5361bc214ed34d01cd0a6614c8c070dce1ba4389829d23560be449a893316ca103c07342f98be2360c5e142a3a6be0f4a14ec6d1270e1594377889b105646ac90c93fe85331c44605412f8066008c0974297947604845a442958a9e148428342918146156495b4027804e368c6c882e91b390a1e2bd853684af0dccaef424d9cca09346e0816f198909360b48163195d088e3a983e5246906ee19287f8833b348c2648d28832f0f941ee81aa82cb18f431b8696829f1b342bf413f8da61bba09ec6cb0cc9037e368963281b7041485140d18d8e0b5435f40cd89fa467a064ca450bb2305a041c6c50d9a037203dc6cd2b1d01e636986330fd901de29f81f9108901ce1a292ba80e3148c284406f8212594a036c3e508a1009e0138f1d05da3b62013c2ef05d63b2a008c45b2519003e02d8d9a80130bec95a40078a4202fa002c6c523dd000e00282570012351c00380030aba01e46a740038006352c0048d4700e601b46498005002234ec15b8257001e01bc6a192871a7a009c3349045203a1dcc6a6868b2295009e0378d43000e000c6a58005004e34cc0fb9726804f01bc6a180031a96009c0048d47002234ec002825700da324c2cc8d4d1a9e1a2c26686090bbe0a1c6a488530ae61a04955406f800e00240418d46800f001c69e80a10006352c0048d4700e60014007806f01ce0cfc507406f800a00246a380031a96157c50740078006352c01380091a8e00140088d3b064201b464982b704ae019404c9359208619a43bb80071a8a1184037925f141d01be0368c93000a004469d84b9050d001e02084c92dc1000e06480091a8e1544039806d192600140088d3b056e095c007800701a24a1c69e80030cd23e3c6a2804100e221243bb905900fe01bc869407180ee00246a38551000619a425b845700e235246a9800f00e6001c06892871a7a1a9401390d709dd000e0388d491aa600246a38551001e01cc03b800701a24a1c69e86a5002234ec1248027000a0c840368c93056e000c82287cf2092211c16583bd0afe143427885b5032e0332003c0711a92026c0048d470aa2009c0398005002234ec190806d19260adc12b800f01b64d64003807a81b700140088d3b0642095c0388d49013601b464980270012351c2a882b709e6354433485cf1a99001e0138005002234ec190806d19260adc12b80650006003c170829d000e0e1c1c49025052a34ca068cd43010707d40fc937480ef00248968d4680e300246a380710cd200440048d47000a01dc6a180271a760c8412b90c31a6616643a340778012351c2a8807300da324c00280111a760adc00792871a7a354426a924f0cd20d7c8228d45203a01043b9839522fd009e0048d47004e352c03b80831aa6151c6a48071a25a493a013c0271a9e00140088d3b0642095c0368c93056e01c43398d430012351c03985410a76354c6a480a322f1020e00780091a8e01cc03b8d530a8e352481b8539000a004469d832104ae01b464982b700e219cc6a192871f4101de0138d4f000a004469d832104ae01b464982b700e219cc6a180091a8e01cc03b917880e300246a385991a9e009e29f854d004e352a037c3870006003c0ae813d23cd00b62a7835e801301b46498ec50012352c00280111a760c840368c93056e095c97e80278192354a004c49b000a004469d832100da324c15b8257001e52ac0ce84c30a7a354c0048d3d01420cfc073806f1a6600b445d8026805b07d40418d428013004469d806d1926001415b94ab1aa6126c0ce80091a860d1401680831a6646cc04f8d3503e601c2041c1f700e31cf46a7402d802234ec04c853d00da324c261800506420adc12b802780ca4522004c0111a76092404c853d00da324c261800506420adc12b8065229214f40368c93098600140088d3b06420adc01382970fae40743b9917f0012470a013c1f51a66001412b83872515004600280110686354cb8180110682350c19d8d3d0686354c18e800504ae01b46498027097200b469c80711aa2350426a84db1a8e35346a2908701b501c625c83431aa6095c0368c931aa2135426d8d471a8a152c22c80412652020a016c09900ca00fc15c82e9048e020c3b9877b20ba1ff4934908d06b60fc436a8844804f354462080271a8e19f48dc846d2a5a4f5c6a0402780220cec69e80990682350c1a18d53063a001412b806d192601942a58027005a3524a1184630a3a3e1c351963309264f5403087931a721fa4934402d80220cec69e83431aa6))) (q (ReplayFast.packedGroup 6 0x390c18181af02a205747b483870c0e1cb43998cbb0be21d0c875938727fe106c94c92310b423ebc1f596bb0abe2fb490390370d7e007437586830cd219e425893c927f63e7c18882611b8e050c82f8cd71d1a0adc47341439cde04042f081431996357c72c8e55007a0adc0de87868bc31ea43d58fbf200221ac3bc85e120963a2468045e19e3217847894dc79de63a547308f1d064e3a9a65dc5f107be392c1f38e43060606bc0a8872d07c61ccc30f8623253248c42d08faf0aa23b142c6815102ba0e1c3a190eb08362a749439207003a1afc09b86eb0d06000c25886791f3e377465d8dc706ca376c88f4e4387ce0f8c3968f4f0be2188c74c815903fe59ac7214f4f87ce1cb439883e30be23d3a7a9c5d513b53d3e30f862327f246347a9966b0b423a640ff8f4e9ee300cc01181369ed30f7c72583e7163d3d66ad9933e9ea7188c0be81fd1d313d3e92b93f9238a13548dc867d236d3d3651885d517853b0e76187be9e7f3e54ae0859e9e7717c489d4edb89aa4eaa765c0970b7a151406945e18b7a15142f04ec58e5a1ccc81b84691f2a3f34a0f82cf0d761b848dc4ec3a0660c5275ccfd91d910a5e14b89da9d4314447504ea784923ae2750c53b204d3a6611c86229d0b1d0c9c38bed27fd39de2c4859c87870fb41e14e4b87ce0f7c1f1872d0bf64efc3a185a31c95399650c85d916950e8e38383a29caf0db498d4da58bb230522d1c5890e621cb42fd876f277e1d0c6d2841b0b8e156c8f086b31cae168a6f6c5890bf637b272bc67f0dd5392e102877a9c930cb41948ee49bdb48948f0859c8f8f0c7c3e34da58b1217ec9df87430e1608146d24dc18c064a5a62cc1e718b11b0631e86c0995f0d5c657435f86ee0d7a40ec1e710391d5e08387568d0b0104342414181f205026dbc1671fd936c60f490a8987313e461c4d9d87be39da6c8c0992d99357610091b09a7300c469c419983e206626adc54326613566287974e9aa71d4cb8e48658a7a219214cc60705311a0e341968681ab0354b834d518c7a3b0a6a7c0e92d19353601d96b69a97058cb254d49836e59026a3c74f283d1fe63a587f88ac7071c2b141b3840606ca6a2c4172c11350e25d939e9a8303fc8914d3f87c2576a69ec5892bd134ee1f196009a73007c7dc4d378e5a56ea670c16319c134d61ee8fe49a671804a4e4d29a35a4e0a693c3dd29f5348e82d936f26e1208e02e882298b303ac62c4d2185d65aa268fc54f20c510e61029286885f10bc21c4cdd8b863ed235bc33f0d6e483a2f1c5e310ce1eea0cec19d1a46131426084bd1a4106760ce8cdd0996131c6934cdd9e9a133468f419d833a3d3a66dc74f0c3d14be364857b090e14ba1a0c341055d33161a385650de932be06e86cd1fe9324e3a687432916166c206954688531d342144c57849e5aca629c7f305ed0cbe197829e8f8b0f943e242a5a3ba167a12fc2a504bd31462b2942084471d4c1f2925b04453106954871a8cdb12ec3364c178d9a488a337c62b0cdd2fb62aa8072953b46ac03990ea941f156c8754a0588361d02336c62b0cd906760ce8f58940715fc30f49f784ee49624e3c2772639251636484f9090a14d249ac5550b0524ce3e787812d8243fa492c3a102b5242627e872b0d7e1af438287370b8d23fe30085cb040a1d1a073c8ff01ce18046bf48ff8bfe1b8ca2348fdabd213fc07385fd8bfa38c2360c6dd23de1b043638f788fc71f8c6ac8d5a91d731148e248c3a926496245dc27129264f921d1c3a3074a0d04b5648b79dca0efc77b444f86aa4362214c44f0e850d5e3628ff4857b10a41ab82bd15ee1a543498b0d14ae2c3c31588b7112621cc9f28aca916f183c37a48b58bb22832454c40106e648ea214c607085252ca450c407089e4bb2214c42915d61d3415e8af70bf64f04a12876f0e8612b41a286eb070621c62eb8b0088532c4c1ab887115b21c4c38d88ab115e1dac41586f10dea228436886150bf610a41f587469143181ca5948718c0e44bc3038569296513ae36184ea8ad317eca0243838bf616249194357857a2bdc52b96d106ae0d2c57585690d2a1a4c3928b0d161e2b6431587150526494c4d08acb04e24f941b5887110f22024403838f02c60e0a2b4ca57057a181c89788a1161e2b2c2b48ad907564f8c205958d101e566a2b4cb130e221c6c451880911561dac43d829306d654541c783eb03ea15a4338c6d1231515a658987110b5224243388e2d0ad21bba450c2bd15ee1a4458686f39626295cb6e8aca857b169c2d28b131342494c57596d10b4a2c4c2d389a10ade43f492983af15b22b2c52b8367057a1a3c586827129061bd43b58804857b295c56c84b90d362c3c38a8293057a1b443698b110d8618dcb199237299a17ec450967b249e3e1c77684bd1dd50af637988950fb621f415e84c50ce1228652b8b0f15b20a4c777967b2ce61aec79f86d31621227e02384772d0202aa448c27710e63fcc440c9630c9921b60668705247921862e1853290b314f4951484b83d20882420c16d22a920f60b69288903b05acb26481586da55ca408c637019a1b242758d6500b24dda3fec67b2ce51fe62fa87ed8dce1cfa227c74d089e1134b0287408023151c00847e3814a356472582ef1cad1f5e1a091868fa729044f08121169d1f2e3a98d988f8b0eac76d47a78b5a) (q (ReplayFast.packedGroup 6 0x4d347a74d61a69a3582759d34d1d653d469a68f5095274d34549458fa69a163a450d34d11413a169a68e8490474d344114ea7a69a3a9a693d34d1a4d2a769a68a9c91fb4d3447e4439a69a10e2111d34d0445039e9a680e688534d34214439fa69a0e7a148d34d0521378e9a68de28c7f4d3431f517da69a5d3281bd34d206d003e9a6800ea0cb4d348324073a69a01ca55fd34d157d45ee9a695aaa2f34d349145177a69a50ca8b8d34d2d1135fe9a68d7ea2d74d34b515165a69a540a8b0d34d2c25456e9a69602a06b4d3481a514da69a47e28a5d34d2c0945269a695dc9a7f4d3469f513fa69a514269ed34d1a79366e9a68d9aa2774d34aea4403a69a100a89cd34d299544b69a6959ea2474d34aa4511fa69a53d2623d34d188d31ee9a68c7a9acf4d346b350cfa69a433a87dd34d250d43a69a692aca1cf4d34a0050d1a69a481a85cd34d240542969a691789edb4d348bd4be9a69a43ea501d34d21cd25469a68f6c806f4d3401b45eb92a22f8c89185eb21721c34501495192a228d42ea908317c1254685c89510bd52e669a685f121492a5e109842a94071d2465782d692a31d242f894752805237e87585f10e964e1c2aa8a0284574d343a5822a86af305c1ab956a8bd72e644a890b921d22f9486885eb17c6448c85e8af721b22fa41618b4106da09dc46f87f12a2e2a5a868cbe521d242e45cc895121a22f8c88f91238bb228d288fcbb50e921c346408af706a60e0c5f48b4104ee55122f5cc550bd544768e885caa07f4d349f69065207d442e3668fc6a2074d3405b925d266a587c81a81e0a1ff1094877c2c1068e334a874c95121060b5a870c5fb1b0543769a687f91afd434684189508bd74d342f6921b28ce103c6bf94cb29fe17ac9f691d0a147164cb4f42e585ca5acc19e8740971318f4afe4951a14625445c48be292a3254486850d987ca5992869c6c52dd543469a6936ca1871fcca8b50bd8d9a51a2851d0b90e921c348518be117322f945da8b4106da175451a8c8115ee09dc835880504ee4c745f3931b17d21b1436e90bca1831b146e150bfa1d61b4485650b9a1722f9285ec7f310ee3d8c32682c10c521aea85ccbeb16825b7454b50b38d9a02dc18c50ad8ed6553437850ab82224182854c5f1269a1d2c93687f91d021b441a294491bc5429674290eaa1472f5c2e98be08e730f7c39c40c18182319402c84ea83530dec0a581a89feb0d54aac43c9a69a1b0c7fa880b0c6e44ac1e48810a143224ca78509d89fa0334b4d85caa127083c98843c9819a123416d83c91525423e9a6858f2cc600da359c5ed0e0a171c359907ca1171c2c843d34d2215420e9a685ed18aa3a1483e508186a6294a83ec5ed24d941ee20b86e50e8141cea9d94f081bf0b0406f50718dba1cfa831c5fb28cd417e27e86c52466172c7bf85910355416e20593a6a0a317b43a58622a09b1b1c39a504b8bf61672570c3e107ce2b82354c7430e7e0fac36883c10df61aa2823c63d0dba1aec395873ea08b57940f14bb98bda2ee2162c1fb038e08e2022c04505da091c054907d058940fe3a983e5208d40ee4aa8360a0631d3439a502d8242374a72fce0d195a0ad46fd4cc19cbe38aa65fccc1056632fa6dfc16f02d236fa815c6d329e140961f09348a04714f424f501f8b6a066a6bcc5e91af1406e1f695a51ec94066388901892c721cc7f9896327c940663698c409bb70dac6ed501587ce02dc808c6cd0635402e1f386cb28ad40260618080a00f1d2c3a05005a2b6353a7ffc3ed084d3fbe0f682209fdb341c9a98d0c9fcb18aca824fd58c7a1b743464fd189421c149194fc9857233ea39cc6c705aa48e41eb87030e0e1cd439c92169eb71c2c1e8969e91430f7420394f911413d46b0184289a5734ac69796251eb535d635c86bf067e5a7a695cf511aea34aa7cbd2db27cd38b6243865e9be3045c8264821aab620843784c7da1ba0e3a52dc0511f3d27964f28a5a91a331f44684d859b0a06f40dc8df09b0b000c0db8d849ac3027ca094c7d98fa06fc0db8d6097b3125424886c92681107ea23841e8977146402384bb08b20954b8a8478828b3e5c0a240139c5a004c5ec4fc5821216fe2e18256854716fc2ac95c084af095c1518ffa9f735d8482a4fab9f8236da6acc6a51ab13ace2cf933f0e123eaa6d9cdb31c7647dc7594fabaa5a57ca23dc04b08f53e86025845908f53e6e3a5960e95271c2c2c7c5910b1e00da143c6cd050d2986530835315253e5e2a597609ed342841b24e858e963a1225ac71109693d6602c8288864f092419382c68c8b3524af68e9487b71b1c32282d30d750a8e15183da835306a42c881189e9f02849f74f1d87ba0f4a78ccf591f5d395603380691ca93c4e2ed8a349d8b015424b4c8d991a000a2f5c5eb0b953a9e3a096050e853a867e083149d2b00f4078816b00fd3a366ad90d12c8539ee83882be9cdf02dc366946c9cc3156c8344ccb8326332a72cd3cd090e1a7a45dc62b1175392e1f68fef1cf5390e23095a09bbb081c0d74ddb8e26374a6e3c4611b8212da6e1c6dd23dd357e34893409a031a7c9e64cd781de3a82665d629084d32ee24384ea8287050c72583e729592fb62ad85028287050c1ef83e30e5a21ae2f8874327fe07fc3bd4683996205a46e145e182ce3282181c09d0621050e1ef8e4b07ce) (ReplayFast.packedGroup 6 0x1c4c38c88af105622ac3b58aad15430d5437886d10e964f82519c6d7142b1b5480945b9935619b42dc87130e3227e6455876b13970d54ab286f08b7326ac3898719114a220c4398d891afa228c40488131fe616e453549ab978e1c4c38c88a510e635f454382711669264e18c9463063519b638b83b9135627e43368aa12dba25ec2ec89ae8cdb1c5c1dc89ab0482264c4e5866d1d59272e38b83b913f20904b6e89cb1d59264e3898719114a3fcc4398a33132618b450a85d9166d27a65d0856d174d26ae5998bd50e261c64457882b114a220c4cb89e929465b744d5899c93d327a4a9b8613264926aeb6e8c31135e175c4d54bd596662f543898719115e20ac1aa842b04363044b6e8b4a97ab2ccc3898719114a204c5368bd501ba29ba5eac7130e3222bc41588a511063fcc8e18c3114e12cce3898719114a21cc7f98bfd11062ccc5e34b3797aa3cb459b4b3398622cca500cff321dd27e61208a011d59264e4c98a6712ae27e2537ca5726c629f24c8c9912582262a532ca65131a48b453751fba66a366c03d50ef932e33164ab89fc966718b43898a8721ee2cca5fecbfd151a2bbca6c8b3897fb35f4528ca511aee09b456447e9998a40523b2cbfd0bae30523afcb0f26c62eaa38ecb9901b237aa2dcd485009a4834316871306d63fac133871d2cea117408187610ebe1fa43b285b70b7255a490583c306564232302c60523f528ce59c8957146530c6aa1862d18622b9e130847315cd286e07c92609397522450d44b5896a43bc80c498583824df2336c98528de272c5ea413f8da619b409f514d81ca45328d3c0e9234d47c631a91f0a3ef101c8fb4d2181d234828bac0f922e94ce607c933890b303c442c4c47a576311a913c691244d34e60198d38883b1d2c20e52bb8c724aea278c4f10d75453606c914c9a8b03846a251a7808e469a9a1c1f32ccd23f62c488fc8d1707b4345467782de19da9a0c5492ebd0a6e15a829a8ff71b1c3fd51758a7a45d299cc1ed2d9d4cde04d96548f3305bc3cc4c4f8b4a2c4a55fcc4f157d45ae405916aa2cb53e48b2533387d6401a573d0b32ade587a524c3ed15cd261651989850436292250dd40d14352bde3a5893a8b4b2bdc2d28b0a8b5727242d58bb4a6631b9c7a84e6d82c239b231fc9750c7d4b5e5bc85d5144524ee457882b11561dac1a9893b29e112ce01984b325ad4cb65d285d1174d2b6e56d8c1090d71d2c43550e98832105c8745323a316180c8ad5311846a57ac08496a09be31c2c8948df0a6172e045938ad92dea2d72550c9e90bb22612536caab0bae2a82534ca690ba629b2981c30501794c062f891ab086a188297fd1dd0e1541e652b937d150d23ee3a99078846f1d4c11b88fa96f72dec2d489baa5fb17545fa52f9982617645204b439432176c5a152f79486176c5fe526d846e064290fd60d08a139ce2a9841f8aaa107a6f5d1ab243e43aa471c4b12bce18d4a2788e2971f1c4c3888b8e98d337ac6b18c691ce51dee94b85fb0ef535be9368c1097f32fe451f4d699ade29024efcd6913bd4bc6a8f8b4a96e32dec2eb8b70a5b300cc96bc58b2ae14b465bd85d91445100e1ee8402a59b2dc42ed8a22985f30bc6084a8b95162aaa965c3e70d96405418d80b12bdd4b2657a85d315f146061039180a58f1c3c3649118a58b456c8d5463f8b1218fa960c2c319392cce59b85d716653ed67da873ea57f0f9c4aa52bb890a197a95bd63322ce1b8c28142aba5b60aaa186c6cb0e1e121c88c830d050d4ab602c805d03c54aae01b91792a593906b2e8e410edd4526387951b0c764522954c7531ef94a8e2c785c6a4fb4764a39927c97f72fec6094413821a561219acaa10bb627f2155c2ab066a0c4a1d3d51b110905360a68413074d38be68a8e2f02d63ab2333c46b2bfe199a950c08f031947c631c8f18883b10748f8529b8ba2302a5fdc5d717f5486690c902497f3176c5fc529984520f940d085ef8bde02f4b5052978b1217f2949c18b031e04b47cf51b3a97e29b220dc41b05391046208841305390e961d083a5082246ca947c14306313d661898f59062d4a362ed85d314754a2e106829ca4f71fe47cd927aa433486498852879b0615849f1505b8756416a93ec5e9292149ee3a5970905393a163a58e84a4f31d2c115970912a149ce20a9024a4e3158414e526d8bae2fe2933c58b0c7d2f8e5f18a349e273c4c5eb4bf397e6175c5ef440388064592505ca0b0baa2be2930c15f29d52f8e2ec8be28a03140435c4b9d973a175c5cb525b8ea608d40364223846a23dc1118d52a4a728d42ea8be0a4771b7c370829ca4734b4c1715235880e0f746c193e32dde3742916c21b282d48a61618b50a43b555c3a04d338e9634cc2f68e989d0b3a1439f520f8e5a1d02903c6dd0e8d480e0718238a3f7180c14e51f986da5442753c74d086e3a9a8fbc40b18b6456a8f8c5f70e8547be30187eca08b41140f051e9ab925b547fd51e79ff65a828efc5f50bee103414e51d191d20a72662ccc52669470ea418feb04c2470608d91b09f37106c7cd51b79d0a5332860c4fd218146d657d85d115f146c692e948d202946b62eb8afaa3430d1c80a4b3d967a2d428cdc36d263946261f380b72b2142ce1f390b2a30f0d941894a5385de294a8c0d1dd035a0deca76517f9aa608ac2fb8a029e9f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f0245ed5d7178922b6044806290d70984a3c47c98c6a2a4a3b6c3ed20dd1c6649d8aca84fb1c4c38d88a51fe61c6413e94d914f91c6613e8ae2871b175c5d0427d91b61c4c38d88a51fe63fac024836b1146202440992c107da0f0c64e8219071a0414123827d0f9204922d5c3ed078606dcb8242138d924cf4b5f4173a2c61e5a08ec11d13c605cc2d4811d12d22e6460a411d82e604745bd89311731059eb6e8a76823b1c4c08e8167042616ac38d88a51342204c9b18983138a4ef42ec8d3313b9084e0b3811d02e616ac10988cd1731084e389871b114a204c38b912f01ba4d8c4e2416782e604740b385ab0e321c4c38d88af105616a45858a3d0426422455541678b5605cc08e85a902ce1a7443583e107e51a7606e8ba68b570474108c71315d61c6c4528ff3177a2cd208ec11d04221db42d589ac80371c4c38d88a51fe63fac46d8049114620241b59675110618b490692af04ce040c3ea869d0baa006a3b6c211023a260c2ec89dc8423047410887198b56247c5cc45ab8e260dac6e98de5173108460b985a9023a1c4c51e8b4b06d640b208ec3e7042204741f985aa8207012438d88a5110618b490692af04ce1f54081845d22824a222d5c9ad0e261c6c457882b114a3fcc8e189d50bae277208ec11d0e1e1b2c1f3817304221c4c38d88a51fe622bc4158167223216a45a58ba723862fdc2e98283180d04760b9821107ea04720b3c7130e36228c404837107da0e340b3970487eb0f9c1f9cde9173104762d487130e3622bc41588a51fe6277c5a5896112ba18b49578f7706d63fac8e1804d04ce1f5408e8bf70ba6006a108c1730e262a1c59a85ab0e3622ac43d942b178e238caad8bc882e705cc5c087130e3222947f9817304222d4483a8fea842308443898719114a3fcc0b98b511622536455843b9a9060ee410c94d914910ee652f901b150508460b98b5107ce08443898719115e20ac4528ff302e6470c1dc870f0d9644643b243b98e261c644528ff302e60b8660d81c1156108460b98bca838309c4a414173838205cc4da898f0e3e229445787ef105608444cf834f21120b844be81c305ee09a44d342e1838205cc4da898f0e3e22bc4158211133e542c84481eb11561dac46488c7036a54dca7880f90c2628ca108c1c102e626d438f88af1056263c38b83b906aa54dc2b2821112fa176421585d5137e083c31289bc84230d5480c89c32a6e0f9c10889c10e1e1b2c88c88f3137e15bc4db42118422269a0b9c8bd03820b841fa8a770e3e22bc41588ad0eda22947f98173069e0fcc54b8a1282e7281c5638213152e04840b98384917b0fd417081c1144229d456b8b25024209a473e43f585c207045b183f5117a1c7c457882b11561dac56390892a1653c410d83eb0da2401c59443f5917a1c7c457882b11561dac4528ff315420fd21f9c71f115e20ac45587dd07e50fd606e83f52112568c10d8b6087eb0fd456e48bd8e3e22bc41588ab0ed629341a994f126fa1094368821b07d6401c53c43f3869e422413482bf02d639f2170c2e107e607049688a7713f21c7a0b9c2b902e50fce1f986cb0e1e0b841f381c10e2e0ee488c8a770e3e22bc41588bd0e1e22fca9b9325096a1594107821b171a504492e86352ce122fe1fa8b74917b175c53c83552a6e40642b58b8d11e62dba1f9c1c114ee0fcc5be43f584364c921f9c211164d0b860e08b62842318b4138936683830b8410889c90e261c64457882b11462024455876b114a3fcc1f985d903822a841fa45b98da24cca1faca01131907064d789991fd6070499243f392f622fc4bb88bd264a08641aa95370c2603e41fa83f3142a1bc2170c2110e2e0ee417085b906ce3f843898719118222922dcc2e1042216e446287130e3222ac3b588a513962302479c6911e91231638b83b904821c4c38c88ab10f6229409988c12ab64be447180931c5d23067f98cc514d50b8610887130e3222947f98a3112ae2cd2108c5b90e2e0ee410882e111e60d9c7f081b50e261c64457882b11561dac46289911182262c06e937d06a653c47b38607084a03e436b86d507ea404a479c70f0e261c64457882b115621ec4528ff307ce1b2c479955b2a6e44644ca856528b2238c48c499593ba15b42b789a92386273248cc9eb0ada2762479c6cb07ce1c3c3898719115e20ac4528ff3223226642eb8995238626321c7c65d26690b8610889c884331c4ca41876905665452108c7130e3222ac3b589e91232272c53289190e261c64457882b11462024455876b114a3fcc535836b29060864479907914ae084483694f104ca40ac1c786d70daa0b8248cc9e90e261c64455876b10f629945378b372ab624648548b3a966f29945338a6f8e261c644528ff317a929964f489ab0b7127a64f48a6f0b722cdc06e83670e2e0ee47f08a64966f1c4c38c88ab0ed621ec53583552ab654dc37886d1166e2d2c2b78b40966f1594a2c922716ae15b45a34a6f966a27a62dc87130e3222bc41588a510263fcc59b89e901ba29bca6c932504362c2a4f4cfeb0236520c13083e70d96470ca3c8a6d110a54dc992909313d12cde3898719114a3fcc59b8bd595d62ef6a6c8a86966f1c4c38c88a51fe6520c5e285d704c22ef4599d015281e42ca471c69111c526ae38783e70d964462336c69f1e9116e62dc89ab0cda) (ReplayFast.packedGroup 6 0xd4457947d78dba59ecb7987d6895f12bc52385d3147112be2ed85d5180512ae25584ae949313f491e85cb0e0a1cdc2504a439cb213aa51fd0c72e6d28de2e885d7154528ce4fe85d5155128c61a88c40944f15ec36d4a218e3a235e46b8b988c57486c37544678c56119a50ac55b0e7d281e95b846322cd28062c68fe293f335b46ea80028adb468c2b649eb9ef60a343a0469789c61a5a2b6d0610e8515ae2b5856c872300fc1c849e9991a37e2280c91f0142421c280803693c73ebc35f49d9941a175458447d78c7a1b747bc90470d761f5ca7749d7858221b23dac1e7020a066c3da83268d6717b4359909d1d01275694d8c12840b0f4c10283d893a3493c89e86b8934f269c31149cba8e214d24e4c0bd20891276321849d136d27165f297011839270e60785d5148924de362919f126e1ae24dfd5b32cd526e60fb8e96936f13ec8cf45f989fe17e2257c4af0c7a4a7a4dac31106361b1c83349afa38a167a4d4c6a123323d2248ec48f1239255e4dc829313b121ae4ab886a918b23144d484cb099a3cda4d4cd0b098e341a462c8c51a19269e2a9857e934338f47368d30933f081c2d0497b92f632522b8c5712bed265631e89949333132c64a49878526261a4cad43124ce00da4c8d24f24be48da4c7ce391c6e38d24c6cca7056632a24c0c981131a132c2638d2e931b34942668f549313062c97249819eae3d842648d3092ff456c90f456d939a15b44e8497b91a20ad4634456b8ade15ac4eb4977acf61ff4b1944c3898633ca4b4cf0102d239424b0ccf7097a33d24aec4eb1b36459a4abc95719f2132c7864957899a131c67a493992fe26244c0856b254d130e77d84c31dfd24de19f82dc923f1aec35e80a3210d247669585ea919b233498f8ced056e3b5a466cef11f923b02464c05f092905860b082b71981058670d81611ca5231679c8f3c90d721ac67d48c181d203c46bd486b9e1e132478a42ed9d7a36541768ee4897f12fc67d47e984da33a225fcf0f097e3c423e3c0e104751dee28c894c8ebf42d411d46d7807a00ec001469d81e208922b8cf5d26a9159e26584c51e6a0ae477044f98d9a364a25ac3390dd50f0694692fd146d0ee650c85d516910b8660485d5147d0a0e1b98c39225909f60d28036820727242d48bc48037006c0818b8083530a0c3bd411d8af65162081c11d0036040cab1908325ad05ceb6f8a06820706a4081801b0e2e05cc96895bf16c651045bf84b520320d4c56c4219944e17545c241738352040c00d811d0e3e22947f992d1043203740b98b2720d62d720b9c01b020606a4968811d04320374a5a85b5036a1c7c45288131fe6057456c8b63164e2d74985827506da3f2c16183c1020205ca10cd4b525a205741f380b718de251410c828104fe578401b4219a5a206d438f88af105622ac3b590150fd20d1c24392a70de22dac2b385710dae15bc5b38939126e10ac21281eb202505ce09283f102e506a600d8b7d02ce2c9a081c01b16e103565b994de803706a413e810300361c4c5a8871b06d6374c457882b1192035410c8b11130a290a10cc64904322eb43a594e2835306a400d810316a21c4c38d88a51fe622bc41588a31012204c1dc82e084331c4c38d88a51fe6520c457882b1026406c10c42e195e2536454841a98036040c06e94d4820706a4173801b16a209f432480d5020608641708bac84331c4c38d88af1056228c40488a510263fcc46d836b1ba601241f68f65084a08643e342e187be4b1a081c01b1b4a006c0818a4284fb006c5a887130e3622947f982e0842f162482541a98206006c97b410380361c4c06a871b114a22bc7f9882b118a470c5a840d59796006e08180d5119a09f408e88c90036035438981030e3622bc41581a912ba085a0d4c7130e3622944418ff31cca52b463788db1fd6098408d81a9295a1624364965d29ce13a427c8d55006e4be4246933a84fb2304464811d00360354081815d01ba06d432487130e36229444188130d3a247cb2e93bf09d2064c6aa83c30ebe2cbca208dc504f9006e08e810301aa21ac00d88cd8e261c6c5cc874b1276242a435c11d01aa040cab180dd0e261c6c45288130d3a247c9df819307862b8c5d4891d165d0356466811d119203540a18103258e1b340a189570e261c6c457882b114a204c732886b1455255e389871b114a220c7f98e65295a31bc7f58589023659740d494e709d213e46aa803712ae4be2466c103119203540a188cd05061c4c38d88af105622947f991c310264efc0c983c3165d233696387130e3622bc41588a51fe6470ca9340d5919a232408e801b0d9a050c88c91ab01aa2e62466c8c902061c4c38d88af105622947f991c3119a2d32495c92b1731085e5068b0b15c6085c7ff495d8e261c6c452881326c628aa48fd4b30ba24d8c5d2486b90d6236a48cd3f719e5006e0ae8e65003630ba466c71b114a220c43988cc842325245cc4103842223240818919123e30ca4abc6352829247e0a192c692332324389871b114a3fcc59a948311c7098459941039192040c61986cd0e262f1c95784732bf22e62081c11d02ba2cd41b587130e36228c4049675114a3fcc0da8b35178e374c0819482919b18b49578ae71af9232645f88c78be23a14841895a918b22fc460d56302391a7658593630d3922fe442965d28e6)) (q (ReplayFast.packedGroup 6 0xe7a225c69f070e1c3ca3284090cc24904333961123e248e41cc878688131a7ca32805b2bdd0d66116947c849b08d498891e6845b320c1e540c18dc213ac9e683cb018229847ce88850e2e08b48cc823107564eba060c6e101822212116c48b09061c3c405863722750306060870f101618dc27584830796122c89d40c189d618dc40593cd0d860f2c3878717160203041f18f9d0d3e08b412685f909e20bec8de8fd9275e56140f1424d8d860f8c275880b0636492c91b923b04521022116c3cb279a030436184eb1f3a2c047ec86e10c6e202c3878eb90ff60d641a39201045a06c48de8717032213fa116d2011d720b9cae983470b0a1c5c34f8387045a112c7e190f50499112e38b844b23c213fe71785a48897161466f856b1b6639aa116d5d30322063411690f5247613fc35c435989d61b0c4bb40c18c6e1b0cafd83cb279a1c5c58084eb0dc21c3c060850106e646fc02a8b61146d030638786c301820f941e593cd0c6e2c0438b869f166e4a640da84eb1fb22d6440584210fc25614a908359039248ecb198f7921890d661f284eb03c6112c02d835912b91f8638786c3279a18dc59b965f16e60d64096895c81832c042758b590dc218dc9e686c307961c3c38b8eb9018228642c28b7b166e1f84ae896ea96f73f6431b870f0a020dcca3f870b1ede06b23f0c70f0d864f3431b8b3709d61a8c2108b732bfe2dec3e382dd2c66363c33d90ed2b7a38ac71d8e071c4603ec3f04b7b901610242258359247658ca5b9d3cd09d63e74b614b3786e61004a3f93e70e1619ec2e286b896030f2c58083e309d61b0c38784450636016c24891bf08ca390a580c4eb1fb20f2c1d595850d861c3c53083e50e6a111c96a81e294c31b84a3e4a198e2e34024bbc3e324020c6a370c80b07964f8c943841d0dca0a7236fc40b0851140631b86c30d3e2d6453086df0dc241a416e86be879714041e58b7092df122c2418d3e91bb1b2c5b945018796140453647f98b1217ec649876e87970f2c5b38ff100351f5e16096328a0314041e588dd135622123b1c3e712dd140646e85010e1e1b2c7e3801a8a03237438983cb07ce255438d8a19115e20ac64887f90e1e1c5c9e684eb0ec61f5c9a2811b0a02083c99289771cd114061f383071b4206940d080b10e6e0f6c280497789a24f023ebc3e712aa324436585f9a52e17e23b1c4eb0796237401493cd12ee1c4c1f389550e3622947f986cb0ff21c5c3b18f9d16021f5ca5c83068faf32440d085f987ce17e23b1c63709d61c3c3b187d68bf317e447e9161059e0c4a580c449088e339a50cc9ab079525be387911891bb237444283cb12de006c3fc87131fce159438d924d114a228c1a38ff31012496c1f595150566520a46ec7f90e262374841887092df1c5c1e5896f0ff21c4c38d88a51fe6536458087130e3622947f994d90bae2c2a4b7d3cd12ee13ac361870f25520ed41b38b371ae6339a3fcd2f12106379a24cc6c30ff10f2e96683cb16861c4c1b5871b114a3fcca3e87530932176c19a94e512de2c0224cc3cb28fa1d4c389871b114a3fcc38789fd14320f8c24c47f98ff21b746e1907d20d12dd6348936096e71c3c7e34b6f98a620125b0cedd1a2a0ae4795495b8d960c6a49cc95b1731169646a8938849b3d14126856a87971c5c00d83cb0b4a13ac9e686c3090e050c2428637282a202c3878a0709e20b3c34f8dc30a462b661b2831a940f13f406682d3006e163c3d685cc8b4b006c27583cb0ff637b400d84eb279a169426883cb0c6e202c3878a0705a631ec541c58d2af9169600d84eb07961fec6f6801b09d60f2c2d287fb8ff6016c1ca476385ce4f3427586490972136c26f83b512ee1d8a3ebcb591fb20df4a8d47639dba3c047a287631a2916969e687170d3e1b0c31b87d68797006c2d293cd12ee2d843878ae70b1217ec56c920707962a0a5b0c01b0b4a1b7487594ac9433286450694d914452a9613488da8b4b1694384801b09d61b0c31b880b0e1e2a94242848d223e0fa46ba911909fa52b2552cb7316c11696552801b09d62dbc2438485091a006c31b880b0e1e1c5c5cc85a51cd256fca2283530e1631043b4858d0da20fb401b963305b637125b7cb6f28f92dce00d93cd0e2e0ed44bb8b3706692dbe00d8b6790162e62552c01b0c6e1c5c552801b279a13ac324871718ca2d8425c84db09be0ed44bb83671e8a345476e8dab1e023cac177876296c31c5c680801a85434b6c150918696770d5480c46638d3e198a59bd3cd09d6137c1b38ce69653384465882b51bf92c960fb8d2894c358cc91b82dd01ca41a23c3cdb51a6238f47918f171e82010c15b8786947328e45304af3a24614da578d11b2dfe14c22b8c0a1013a035c97544e589ca15c2552c6c9154a1982573c6dd2c65260640587368ae317ac2b891b9130217aa3a2c5550aa61d1256ec95f19ee0acc6844a3986aa28e256cc63d0dba35447dd868c95af0bc4917950a954b506c34f4aa38e561992550c2d905392a467db91ca9507411cb4a92068a031b1c28087348e6f1b94371829c8a03423c39b850090e321c45854a7980b24c0a51bca3715491f5e36e87d71b863e543464a6fa5a60b9252fc74d081a583a360c38314bd1a1e31e86dd0d821a1a532c71306e24b7252fc5890bf61dbc3a183450dd637042ad8c8e9473) (q (ReplayFast.packedGroup 6 0x28ca2adcb510ab639922d2c63d0dba5bb425896e481cf1d341f186cd09fa44ac73a86ff0d7e0b3c073455b8ab6145a2b8c5712dbe5b7452b45719cca15ac2b896bd13b115c6b6f856b0a2e2d443a983dd22561c0c7e994d123ca4bb22b5c8d91731156e35983b8843308642ec85d11449122e24583b88a2f13fc5a14501863e1fda27fc2a709e30984400441b8e96106a24cc14307d1106e20e87370e7e1d042fa841a89175b7c4ec44838e1a54b2232c3e72205096e320825a889b18f486943cb8c8626da1e4c70f07910f060f98eca874f48d4a3f43a391ee45fa1bac92d211d0d661038fc4849b09341ac82a727c60ce41f28d830e9a102c3e28de90c090d66153824d0816496c225424d81820a9c1ba83a3080e0d649588717049a0e9c219873d081e236481f8884874f10cc39e840d081e0f940da84210b6a0e9c496844d20ca4cc429c86991e963abc7a381ed0c1a178c99c4359874609341ba82a707ca24bc1ac86e722b50d6606082a707ca0dd438b892f0746093439e86992ce60d646bf855527da0f2c1d1824d0e7a030415383e506ea1c5c4978d7f0aaa157c34c83c109ce24721e0d19d0b410d6620683a70dd6156cb2e424d854e0dd41d1840707824ac43a6824d081e1cfc1ac8409089b101c20783e522b6027c04e96cb18790d663638c4b2da64582126c0c1054e0dd41d1840706b20f04219840f0e2e1a64642824d110910263019446849b093418592a8879737cc51b43c186b20a9c1d183e506ea24bc8ad88850bea354a1d3c6c71cea039a1d1c375054e1d3438b82a1068e0d748c586d10e86310438989310c090dd615383a3074e0f042078407110a0dd412643c18e9a1c5c15092e3216a41947f38884874f0e8c06082a70e9a1c5c1d386cf1efa1c0437f83c1081a1cf42e394730ab61414375803525021a243fc86a087831d3490a43a7854e0e8c37191f70e2e1b943a6836105410e8e1ac90eb11090e7e1a0869906c237ca1bac0bd073e007cae443598e9a1dba153c335054e03045fc43439b3a1d0a189c6dd21d50ba637c88931fe65392155c51701ea227a153d6dd16850a861f2806d1c7e1132146cd6f2dba4bc2116cc7118ea0ad461f4149868a1142060c0270c6a036409e80c10d96357c1e5870f029208b43658d5f0c6a04f436e8dc31aae492c0a18ad8845b050c5ac899300b60dd4248831308c20d943d282a70d190526013863501b204f43658d5f07960304387837307be46fc02d831906360b341b240d9804e0a846af87330e561a449e68b7501b20f2c31a80c10e1e1c5c1b383bb1dbe3cbc98389eb1e420ba40a496692b2647bc7cd841d0be23a64ac291d082931c5c06c80c10776009c47982a081b305241e580270c6a08b41508b750d220d0c6af872b0e660a344f5825b09fe027c04e80d9101a23a4b6585810962060427342a1845a237c45f428d86e6037463694d124f1097e1f094da845b13ac01386c31abe052431a8b590dba5bac6e184632496582cb37872d03c2498c3a381578bf65a620a4c28d09d6009c24c947c8163366c951402784be0e9c1f386cb004e03041e5870f0e2e0d641d184eb027a15c415087070c7605241dd822d0742055cae2917901620c620a4c13d0e0e1c142b882ab22f24afc0a483a90e7648c21acc25f074e0f9c01380c107961c5c635841529b6119424582ab07760d621d3c0c107820e8c275840909e10e8e1e088850796097c01383a7074510263b28bfb14da0d4480c43a392ea0e8a1d3c3c1004e122c24183cb0e1e202c31b912d074d009e01386cb0e2e519412f80270d96286406083cb0e1e1c5c5ac850107ce1b2c34f84092596518c18c450187ce0dcca6d91bf0162503c18d4027804e0f0438b94650cc61cac7208884804f03041b387170d3e28641e0825f01ba2d64171888509e2009c925965c89e31d945fd8a6d16762baa1e0cb670e390aae058812d11590a8615082aa845b0eec116435987be10547cb94da84bf097c146d47d24fa0f0212fcb6728f905664af8add19d503061e580c102b20d641f2825f0c6a2dd434883431abe5b647f880dd09e20a3412d84ff013e027478f8de889ff120c387912d1be231ea278c72b090618d41f2870f0f8a37a48bd912d082637c431f89c888cb0b4469f896f0c7204f212fc3cb081603041e5825f06b2496c1e5844ba1c222121d1c48b0906112a116c7050745067e33284df0cc105661e593e30816056438b822d23320eac0a8880f2b1a57c4b10859e82b30f2c060815927c6360c19c83590e2e1194365946516b2067c69d809d0c09067e943905b28fe067c8b888a088cb0f2c0ac919527c5112e8969148873f08d41f285ee87270eac454425f8e9a102c9f183392aad056606083cb0e1e056431a835907ca097c3658313063604f4058837596b21244232846124d6502cb59868c84bf05641ac83cb0e9a102c9f18d83250e297c92d806d04523d3c868829d1b1e254c487425b86ea097a12bc28d1fba0b8c7bd923904b6425c2cb83a882b31c5c1ac81590d3e4b2a0acc7170cda08b4060835901ba0f941e587170756161434f8f610ad61a7c7a08ee3036a112c6f4839f05c63c8c17481590cc63d5c382863923e256d41cc8f5f1e2e143c1598a5482b31c3c7ec96110caa57fc4d09521072e0e4c0ac951b04ad0e7e010803116b2) (ReplayFast.packedGroup 6 0x2a623c8c53b0a1e22ca0ffc1ff0402519a3c3c16f262e05a46de45e1999236e42f08ce102da32f22f0cdb90bc232923b7c35506a22baa3b0c34f15ad1cfe2b3873f097a341a3abc98712f91a0e68d868302de058c6634755a14e08fa188d67b27ba0c423a9c33727e91cfe56e8ed28e5f0d04b3993f48e3b03a4b8887ce8dcb26cc4d246e39df6152478146e186aa0d4c52e46c1806602dc4a291888c5718aca6646b39b0a39fc6c28d711bb11a5e36584eb13250f4e96d95b907a51a26af380370502311a31dc6cb0c7609fc3324687a7ee14c2336c70f0c6e505450346678e1a1d2464045ab8b121c3c31b85aa8cc71b4432ac6370941192e204835329651906242848d225918fe34c8ed88c530d9c3508ed88c0711cc6b245f98aca25022fbc8b51615172e2fb826d0b9517de52b8271159517be8d994bf04da2b322f1c5d9130516164e585848b9709dc53545a5800632341778e20893b16944c5827113390dde1bb95f4891318046c140b3891202cc6b2445d893a0f9436284fd004202cc49b8d650a661c1422e8fa3246513ee27d961e8b5713f46ba45a584ee25622bbc7172a121e445a745718c9229422add23b2505145e05a8489050d0a361468a6c8a03007401784952bf1122e20a93e686070284181445d892a2324aaa4455816650621d1c0d10746235c00d4429816e0f9c92e857703bd0b4e16990b285170a2c1279130881b42cc80a82cf06c90e8e068801b0706034400d8455085210341d1445581a2006c1c180e707460344a5a952711c63332214c6c50e2e1c4ca2285a52b7d103638d80e701a252d4a9388af105622947f991c30813516c5e143a381a2006c1c183a287971b141f083cb290248fa1e5c1a714910e8ea5996df2a4d0dd6abc837485ab17fcb034217a8d63fea0eec2911429034607380d10e2e192416a81dd0d9a442c73a8703072a085c1d1839f8d9a39d41f2874d22161c0c1ca8fdf1f0602dc92e96a102120e7c1e58450873f5724250873d24650e563a683e5080e53cca6892ed24e21d0210bc74d0d9a39d488580b702ce3a9c92e96a1021216ac8ad83ca82cf334c0b3901483bb1d3407383e50e2e19240ee82311bd20edc10b8735190a3d448f78698842f1c5c07381dd04620edc324828507ca03446f482290e9a0b54210872f0d8a020c1ca8ea708523d444f5840d0c0639e48f784551ce6102485d8699073e59cc2ad8f211e5e3a4c7a38f4b1caa117410b850088ab056c0888516842f085c4dc8e44842f07bc0f98e6683bb1d3407380d107ca077439a87170ae211541db848b080e316c207840d042e47dc2d5c6031cf237040d9938e842f0f943a68455217255443028dc1271d077638b80e707ca1d342b88455076e122c203840f03ba078cb5087570256085c7fd44e58bfe1fb20eec0d10d8a1cbc38b80e707ca1d342b88455076e122c2038c5b081e1034324852d0a5614948fb855b09ca07722bbc1092b0915c68ed848a89cb1c5c30291ef1b82166c2c585a102ee1a5c272455bacba47bc8f492751401145e8f78a0089171d3407383e508a20d8419c918a88bb5b7c59e96df29290f2e3a18741040e0ce450188611ff50e8e1f282311bd208a41db89a907460d748b0912309ee01ea1d1c6cd016e334c80a82d3059e0a242448af2872b1c5c89796df064f26b42d48b4a85cb13f40d085ca85ab034407382d50be20b9216ac8f705aa17d42fb91f70e6e462a172c8f7046a1d4c1f293ed21ba15dc4bf42d591ee4fb42bb8d7e81a3192409f824d04c209e43a682d505ca200438b8649164e5424a4c8713169e3ddca1291ef0c5218b42818b5101a21a1a172c71f114a3fcc126826105ca21cc44042e5a5e20b560738649027e0816102835d074509e601a9428840b23dc6a991df24b5047e08f8d3e82e7572c0ad837b2c59059e12782e4827f0a1412640e78a2e039c00d813f040a09e416a87130e365b7c46d826102ce122c455876b114a21cc36286b309fa05cc6e184730c96176459042d58e261c6cb6f88db114a22ac13088730ed6059c24586c509fa05cc6e184730c96284213cc2d5040a04fc38980e70036145c38d8ddb114a204c1c182790b562c7a16ac0e70036145c1c194ad040a039cb6f801b0d4604fc28b838304f2181c58f87130e36228c40488a51026376c1f6838b1eca2994b828769064e057c07b87e70f82212a13cc0e71e990816073851700360e0c1dc417389fa1b147ed95f90aca1bbc3688fd111fe1af42ff8aa082cf1b141ef82d5072a02d41e5809d223e459410290e90e6e13dc35e413fa5ae145c073801b0d664b4208fc2db22c9039e073811f027e18b4968871321ee2a2a09fce65023f5584073811f027e059c0b985d92a962aaa0b9d54b13f9059e08f92d0827f399408fc51702e61b34073850d0ab615c40b3836b2636099c13c954b0e261d4c1f1862d1bb61c6c957811f114a22ac45188830faa21ec3b58809241a1174b3a87550ec24004856813f0da24bcc67f87408ae3156c28b817307c61b3407385710e261c6c85f88aa8ae3287c1b6931b04e227d20b9c0e70ae2178c0b996df0bb22c2a0b9c17306d6544450645e39cca15c646c85170ea6156cb6f89d90bda4374360455b8a2e23649628e790771039e2b8855b01ce5b7455840e78bc6145c07394ac8bc7145c35985d1adba)))) (q (q (ReplayFast.packedGroup 6 0x904545427d869e20ac3ef908904fa0afa12ec269069e0a02120c269069e51f4286825d185e0904140c893112a226c3f78ff30fb620ac17b94e5070a0afc844836f04fb05ac9b5425d869e4f7cb6e955901910906a3e94ad205653c433194d4843730cc1ee85a32959085e10d8c3307c60f7410b85f714565b6ca6a88751515086e10d8227828617da10dca8b05ce10841f48241044e086a120c2e708420fa41b98731295a18d4a8d42279cca30bcb6e80c90bb20d3c44887d9104a569c2128a97051e0fac4ee83af27cd086e732826906e60b9c51e8e6508421cc439694ad2a3618d461782852dba29147d28ff70482178c5f185a704363a7a10bc3e51cc9068e4e78a3502422d020c1c9fd14d604844cb4119a406523c6b090f5023104ae89683a0823b26043754029805249741f391cd021204ac04f84a5016e06d428682e70c92060c8598cd3050209fc471917923f6429c3c78457257612144a28365219a41947fd90392c3e4a1434694b72522006c0ae811d1ed212e434a83b51842142c68988c1265622746d3411d894a060c66990b30f1e0f9c01491cd013e429c140925d021209fc8fd90cd22f2238c242961f016e251483292850d1a4aec08e900b0d3d060e014925d07ce4734084812b013e02dc387818311c612144a2961f1d220f44a2192748307405419984a506c900be03d8be90b8d00a6017802902561c3c31b9128825704ac31b94151016238c16980368257121427d4029935600bc014812b0d821192095c3e7016e0784017880b0e1e18dc35781170f5900be25280b707ce1b2c13e8227005e504499a8533101e121409581e1166609fc47181a3034a085ca3080e506ca334a095c27d0d9600bc99a8485101e04ac357402f84fa08cc63784a5005e11bc017827d046631bcaf3868904fa00bc05b83e70d9604ac0f0810f034606944c98e6f090e4a8413e823318de129405b83e70d96060c0f08b3311c60e3c0d281a31cde121c2c18f6901ca0974669446f96660e3e05b83e70cba238caf08e6e805f09f4113823302ba129405b83e7036a1b2c173802f2576121431c89452c3e04f47e690370a9e40e42c2838f0972510423782cd19a6097c86687a5076a006c610850b1a2622746d4866b1b29142e68c889d1b5911be2378fcd006641140ba859e84fb1b2c3b184a518de56042d284650a1609f4a0886bd2bce163c2fe823e8d7b4cd4252865d166509f62528c6f1aba55e413e4465894a00cc0118485047e038409a8464871f129434a8583071e2cca357c4a504fb238c5994217842e251413e45a580f6587c2438582894b1c3c885444784c220ac8e044018802046c7e587ff1fe6413c41290ff22bd100605b83e724ba07841078cca86b31d043a3872b0e5a368435e835903bd0fe61a894d904d22dba1fbc0f120250f4e2cd85a10b1a443a1d5c5c32cd90ea622d85130ce64e3405543938aa64a2a1afc7111fca521a190c5a513d10b6e01096aa813302648c7422d804e037210ad173094a3d0c3358ef882a716f49a1402787260f746e882db2db6054c38786370d861cd438783dd06e60f4c644947f08020d7c75483a90e16111c10189372a363dac95684eb004d054e1c983dd2db65c6c3928699050a09340a98c710e9a44aa0a9d47f07265c6c142824d0d8a1c94b6d8699045a1f2c1ee912b0a1a374416d837307a610041de8421070e3aa41d58445088e0c847848ef31d4a47cc40d88190eee1e040568d97223633bc67e81531d2a08540e68e1e86430e1c1fb8f331d620acc1908933203a36bc3b9911b1a3a054c74a8215039a38ca1fbc9e5070e0cb41fc83f703d63aac15987f71d6d0fe614283871036206482c878126ca0c84677826f1d56446c6d180eb0bb202aa116c3dd1ba20b6c1b996db07a60b64644971b28fe10041c38729190e31d44af832d07f2206c82c9365064208b451f8c7887f3100464383bd08420e1c1fc4393adb65c6c39283930e1e1a641428c710b2b2574539439387ba374416d83732db60f4ca3f840107520e4ca1f86e50d8a1abc38585951aa62212372c3dd20610e4e1ee8dd105b60dccb6d83d307263aa4b8d8725186e546c31b86af0d320a1439a87cb088e04ccb7c8e091bea0854372495d92ba2d6ca628ad492bf42d4a13495d958a2d6c591495987ca238638788e0926f1c3c95544eb891a13aca8e46b187ae0f543588ce2896b0dac1498c7d29b10c5e20383dd126e1b2c3a092ed12a612d419f8451062e075c7c84953926e4872347c68f24ad2506130824c926f00a41a1493186a20a4cb7894d8925b0d3c487491d91224282174ca3105d254ba43ac351121d1bee13895170fe2200c43a94e50df64f92487c2692bb24424ad148ffa9b6105490748f3adae17aa370c6e1151a0d4457748e99932327c1598c9a91c70a0413f8036917f1b5c04048b5a276056a1bac06125aa51ec13f8374810f03c404348ad80d6026c2a1904286430c84159936491531c2c32993da8a6f1cac29b45718ae235dc59c826915dd08564f8821513c9220658694a1169921ee4008b3c901f027405185328ff730a45c582931579179e02c805d003e4ab42f390452cb640d23fcc6c928350b96172905e8fef265c2d48aaa8fdb164c7db47e78f2254949d6430f80b24b3cb62830f0c2d1f868f894ce8fab17644fd47c58baa) (q (ReplayFast.packedGroup 6 0x12941d68ada805f059c13f821300f6032461b828d2216416c9f1825b0e02085c05b86cd07ca0d7422191cd2bc6068401784f518790a36064807b04260b5413f4167842609fc064807b051a059c16ac6cd073e442c73a82290dfe1cdc250428d80f6084c13f84a504ae54340688ada82cf084c13f86cd00f60324885874d1cea1c0438182d50bfa0e548b0816684ff03241098257162601ec52b8acb2dba2564586425b87ca416c6f486de84af095c109807b0ea21c3406483e5222a2c346578ae321b22c44565836d0b964c6a12bc0c90cce084e03d887108962dc406483e504261d444aa8d6f0b9e1d941c68a6c842754641098253114a3fcc12b828325e225048354257910a032461b821381a22dc46b780c10253098446d92f080f7032403d8885025249cc03d828304fe01ec094825304262292129c8852a321c6c38f871117f6089e2b49425233107860f082c128b9084e7f9951925e241ac13080c1051904a603d88850b6a22f413f9519042603240da801b16e21a8c389871b114a228c409880902520a0c1f68a651eca0f0c1c587b52e0904a60d3873880f709fc10980c907ce094c094950d179a01ec5c18b5304ae2ebc1e581a7248a0f1c611407b84fe04a41098bcd04a62d4c1c78baf06da2f34a86825301922acc1388355263601ec6114129825209fc10982530746032405b822704b609844009499088e0f2419344478e3e3dd422a425b84a6096c59a96dd150d096e0649015068e109a113c0c90812549c4008227084d04a613f821304a604a41d180c9179a2e0c12d8b83179a543412980c907ce0f2c0d3924516a630b41e3d1cd0236245c1078feb04c23fcc80a882528a904a613f821304a604a41e38c2d2a1a03249398baf16a60db4561931a878f0e0ca86412984fe084c1e3812917890f1e12980c924e60eb6a9396dd2a1d04a613f821304a604a459796dd150104a613f821304a6032405b83e70252549c4008261078d04a613f82130192094c2c48129075a0984a4c8b57218221ec2b48326875b0b542fe90b3219e4052094c447100209848599015075a0ccc094840d20cd1156327860310f50f262c481510aed094e0648029178e307412983c908ca2ecc22a8b5488cb0324014927315b51156064802915b6111c2b489de888f0db438f88cf2876111c45743c984a603240148c1d178e2b6c00d8b7d07962ecc12b8b5484a703240148c1d178e2b6c129801b16fa0f2c5d482571699094e0648029183a2f1c56d80b70d9a094c8599015068e0ccc1e4871f272622bc1f5882b204a46c45d4811b119e2d321e4c965183a2b6c06489df138a184430792970b1239e4b648af3224644fc2688eb484a703240148bc70d9a0f9c5a682530791109e1e884018c26183c84243d1a54e184486d43c9955a0a241aa92ad08aa083c2b290da84a709840648029183a2b6c129824f155a03341aa8c1b203230649398ba906da50eca1289c4878f42cc1d682c1023646c40f0945f10490eb67e587ff209e0db41f390b3202a0b041a383c5285a064c10791cc871f5464a8680c907ce069c9229025239a046c1f5820f084e20947f9838504e22aca12dcbaf16a6095e1f68400842721c413f8aeb0de62c343648b1315960324a5983a115c6084c243893d161e1c4438d88a51fe641ac1308256842709fca59887101920e845898aeb0de62c345658ae306da313ca1d82610426095e52b8b0f162621c4521835520322c42109c70f218218d400d8c6f0426095c246864104b62a4a13fc38f15d609fc5658a57075a09842e58b0d10e21b24b3e83af870639e42fd862a875b0d54064887107422b8c83588051fe61dac412874920de0faca6b8740834b06942c8923c87430f2c06e438f8192199c1c7407b816e103427e8d6504c201ec23985f8871f03241f3870d14da1d2482689550eca35bc31688bd06aa55649f292f0871b552c97842d38c76579c34a8b5885070e345d342818b82077a13fc0c9110a199ca59422784c2468210bd01518ae334a064ce651516085c968947d295a0dac0648c2f2642552c97c90c129a9032610b92d1151652b4a3e870f0d92032439a822718660f8c1ee85f7145624c443a92f929aa1b7432a42278e1e52b4a3e86c901921cd42108226848320441e484850cda0fa2064ca8b042e4b44a3e94ad0e9a1d2461980c906aa1c4c00d86631881089e39684990bf60f1a10bc2810192085ca3e82271cca2a2cb6e88e1185d089e6198241071e0a0406494ad28fa2a2c1698c2f0e1e31bc1d083ad044e0a04732947d18de1b2438780c9042e52b4408866529aa09fc2fb82e910ea1b44515837329ba4bfca25427f8e1e09fca0a82830f910eb6064947d295a4be434f9019090e2044a6a438f98660a0406494ad28fa0e3c617870f18de4aec12083a10cbe123489d43a18c6e18d4a6a901925f10e3e54582d385020324b6e8e648503085ca3e870d05a630bc54582810e4e30cc1aa87490e6a1b342e5836f850a0d9c76c428185a630bc545870d042e51f41408721075a44ac7328c3329aa3fd4796428185021c9454585f706a20b4c617826d06ce0a1476642818e1a085ca3e86cd05010b4e386821728fa1b24140c7490e6909f6364870d26d218d4113c6412a35085e7328217044d09061aa8a8a843753941c2836f04f9085e10b92f90436) (ReplayFast.packedGroup 6 0x1794a78937d084a0bdc1608227184501e601781a5034e01e4a868c1d02ca09dc8cd40798e1a03240418749195e084c5d480b3005e01ec5e38353019241ac03c88051fe6306c3f9876b104a3d8c17b94f126fa10941608227814a1b4410783eb06b1084e38680c901061d24657807b005e09dc92c8879100e41acb738b92834f2d4c0d28b4d020600bc0598a6b042649620d2c1a5169e2d4c5a68083005e0b9c064870d0e920d5ca9381030b962cbc860943916a10696041802f0192069413b81a713aa3084386874904360db48358815100a11cc3f982272a22307a113d12b1aca02940e889d705e9086e0648083005e0b9c4ea83a11755069e017808305ce03240d3821b01ba0e8420a86dd27ea543210dc08300f600bc5c98baf265a430453e81672dc6084e1a79558834f00bc13b906b100a1fcc1b69511102a2244041807b034e430422684092a1e0b04aa941a791261f6403d802f05ce308c0d383510dea0afc1b784c90d2623ca0d3c893104a01ec0178a8729822b020d2c08300f600bc17380c9178e2b6c60c83a121822ea460d892d1559036606c81a50e361c7c388950f0e2e15a411389ee834b00bc06c81a700f60b9c06482130d460374a8785b5034a2e4c161821a834b032401782e70d46037404181a5058629f2109c8af105622ac3b588a50fde00bc0d396df010601ec17380c90426102456d94d30e1e31bc325893b29e23d9c9be8637084a1cb43688565041e0fac94189f30e8e5044160811f225a488438580a50501084e01780d9034e020c17380c90b6a0e8410981a5043722ac3b588a510263fcc03d80c9036a2e4c7e5921122be07c4080819b0f6e1f441fe833106461bc2109c07b150e0b04041802f06a6109c49d89091829069e0419527034e0e0c5a841a78e2e0324041802f05ce549c1d08b2f02060b0c1a99019169e0694113871e834b0d4c45288ab115e24ec3f7876b10561cac396922129e23d9c9be8425014a1b442b2820f07d6077c430874681b31c5c041850d005e0b9c06481b501b2549c1d08b2f02060d3c0d288a5115622bc3f7876b1056109484483f1034e0fbc130826b0166084c5a882c305e6025407580ab0efe53c4a6086d512462112109d0c11485069e45287ef02060324041802f05ce549c1d08b2f05e257641608b51121224ea0d2c7172a4e521c38f8227169d040e03d8b3481b3020c286807b005e0b9c06481b504d2036420483a1172641ac40388af0e3e15a408140d984d20d3c066871b290e1be4a7288050fba1fccad382bf05e20bdc744803b0e3903361a78269114a22bc3f78ff304360bda041c02f14da0364a8c92f104d203340418b7081b300bc53680d904d24bc206cd2f1005e01ec45e8a6d110a03240668b7101b20a0cad7906b07d620149fa876b02531b44a9740d987c20dcc0d3902507b20fac1608760819b00bc03d88bd14da0d3c44280c929b24fcc8ab880505060fac3f983e1034e55741eb408380f622f4442802f05ce032438b96df04a635bc45288af01b23fcc4158261070a41ac08d9219050501ee041807b005e0b9c06680d116e235bc09480d8819b020c22540b3805e0b9c2e58880810702cc0648083005e0b9c1d0807b12b21d340d28a5f09ca033446c80d117522df460d8713058624143a684e514be204c44186a90c020a72066c3e50912416c6f4829c81670324041802f05ce0e840598959034a162403d8083005e03340688ba916fa2e3c60d83710e360b0c452881311060f140c985cd09d21aac3198c18819b01ec9f18a7d155e1b4406641a58e9a1b1427e82e51fbe3dfc35c86bf2b063d3a066c02f0e221c6c452888325d200bc60d949b16a102ce05980c9010600bc17383a100f6020c0d290e116fa23c44528ff3019a2d320d2c02f2dba09b4a4c8b4e819b00bcb6e95a3175102ce4ac80c880f702cc5a980b325e203241f281390d92436406680b3005e2d445a6807b14d503360598083019200bc17392f107422cba059c08301920f9401782e701661c3c06681650ea204e488a86c301ba0a0a0b2c02f05ce0324a8c83a1175d033606480b30e1e0f9401789590e9a1cd4361876510ea29b2059c0b3183a03246b790d91836020c01782e707422ea443a8aac816703241f28083042604e401782e72a320e845d780b323f2308a059c0c9010600bc17383e5042604e4a8c83a109fa02cc14580c907ca00bc13b80cd18e240c2059c0b308b90336064808307ca04e4a8c81a5019a028411884a102ca02cc84340cd834a033443687050e0e1bfc0b2809f0166422a118c0c90106028419f88fc842f576446987f0842700bc13b808305ce0324109951907421b145d78e571845084e04180c907ca084c10b81a7080e1ac210bc0c921b200bc13b828306da224440a931d14da1f644498bfb06a254bc31e86f5057e0aec36884c9051e507416b4213819200bc17380dd04ee1c941098d7d10f2201c10b948314ed085e01782772a960d44aa28b5c84272e040b3802f04ee03240da8c15156253641a883f9100a205443b87dd0ed6193415f86f50c5e15bc1554167819200bc17380dd1759020e0b380832a1d0686118809082cf03241f28167027254320b3c88501920eb44ac8ada8107221401780c90d8a1b2404194d315b64cb403dc35104da5512017c257005e543403d821304fe))) (q (ReplayFast.packedGroup 6 0x391c1e08efd2752289a0b3c00d1dfe020c75181730c323c0c2bd8607008a3b9c0958cf312d23c040b78e0f201a041c0fe80251b2a03a4032815d1dee2494a83958b0646059a0b9c15d01063a8c0068eff004a36540958cf312d207f4780816f1c1e01147738107047608fc0da81c708423a2c0b98ef703323b941548f0725223af467381ba82e7020c751812b19e63c040b78e0f02ba25a40fe823f08164032022c0831d4604ac679896903fa003477f80450af615e48679191001a3bfc0418ea30c323c0c303812b19e625a4780816f1c1e403408381fd004a3654074806502ba3bdc49295072b1639240b3c21b0b923e5474583c11df901160418ea3025633cc4b48f0102de383c806810703fa00946ca80e9001a3bfc0ae823b239e06d40e38ef72a0e3a2c8a690cf1dca01149488ebc8257003477f8a4f01af138478240ada1aa3a8a03bc33f1dc900960418ea320520092015d1eb09f21d9a006c00d02ba446c00680831d46009606b8e0f00ae074c7d4802a801b0094006802b92d233ca012c0771df20574117400d81063a8c0fe80771df20574006815b2266007c70780251e0205bc67984d3012100966ca80831d4607f40ae800d2266383c02195cb1d1606f4056815b0056057c00f80ef0aca3bec03580251dfa47f425c8091098500960418ea303fa05748998e0f0086572c74581bd02b603f4019801f006204ac77b81f1202e3b94199802502e6349c11c412b83fa056c015833721ce473c3a581dc801b3c1403b8ef9001a383c0ae939b01af08c4679400d86ee020c75180ad00ee3be46ca815d00be3c149cd812b01ae027c05080a31d163b9477e914319e600ec0778565252a00343c18f072082051c77d84c32c8504ae679803b00be159423184611dfa3bec26181951f51035e02f9191025502b603b8ef902ba08bc6798f0102de383c9d48f0501063a8c056815d00ee3be41178cf31e0205bc7078969201a075402f8107099a06d46ca803b01ae134477d91fd1dfa028c896841301463bec02f8c730b36208c84581670a1a59da06bc8c91dce365432e86591d7a339c18d8a52815b01dc77c815d045e33cc780896902de383c08396b880ef057403b84b90992024c67940779b2a1464239856501063a8c12980ad00ee035c8c8824f06c901de0418ea302be33cc032851901de02540ae8c7323223bdc12d82e723a61e243c088551166181c3aa8449088201dc11d81e504ba1e3203bc35d01063a8c220844905ce474c3bf8ef702be31cc114916100ee097672482fd0e6901de77b80ef012a020c751815d108a01dc0fa81f11e0639447458559021e572c69e892506e6579212dc15d01063a8c8c88ef702be33cc03280ef012a096c0da915d0efe20b41b090b5063a0ccc19c884500ee3b9478381f503e23c0c6ac8e511d163bf408785bf2b95096e0ae80831d46464477b815f19e6019428c80ef012a096c428884f108e0d8418e83330672211403b8ee51e0e07d40f88f031ab23944745963d1df9096e45986070ebd093e77b809f0142028c6268e8b1dca14c41df893e815b094c6798ee71b2a096c28c87831092221c05686ed05ce0bac75e8f071dca093c35b833f05be3bf4351974e84b733cc0ae87771a9a339c1188e0f00ba04d4707810712d1094e6ca82531e0906960d2882e84a7057404984d91e024c4c77d415f8a8214fc783914b1e05020e0ae808319e6094c728815f2196383a12bc519113d094e1298e0f02da3c02129c083046f022c6794025812a0b7401282e71e0e02a419887a0846305bc7804227820a3942064c1bf0191086e780896902ba05bcae58e0f06e64752109c61502e2432485b41b98a763bf2064c0c91c1d06a62cc8e5082cf3b9c75e8167212202b20d3ce8b2d3a3bf20d2c83910c9059e6798ce707223af20b2c6ed1dcd040e26584c51df23c140a38efa81b31cf477b40c9836a06e47458109272102ce4a680ad05ce0bac75e86b71dc9020e0b88f0080f70f3c7724079846a02dc11b8429050d00be03c802f00f60324173808301ba02cc1c3801b175e4cb43a481a8816701ec0418103016603640b28a8682070364017808300f20d4c1f687712b5e0b0c55840d9820601e4041802f06a648a43b8408381060e0c03c807b005e10240b3932d07da0364a93416780f20e1c04180c902ce54341d18adb034e0694b1941a780f600bc17380c900f2020c0b3950d0c961c4c3688c40834b18dc40583e10d8a27cc35c84f7034a447c874811e834b13ac2f3941082cf1c343a48cae81b356bca87407980f22c9c03c80c9010600bc17394b507422d741b6816714ee24b413494e51702201427e87f32182545c06c82c1138e459c5be416780f201ec5b140d980f22dfa059c07b179501e604180d900f202cc5a981a52a4d02ce03c870f0106143403d802f019202cc3a48caf034e2e4c9968a7d04ba31bc13e952f04361b44369865502cd069e38780c901061d2465786c9005e0b9c0d382130b56543a109c083005e568c402876b042604a432a421380f600bc20495af2a6a54ba0d3c07b005e069c20494d3125a543a0d3c083034b31bc13e83ae82cb21d401740b3810601ec0178bcd2a1a05940598c212182308c4968ab2816700bc0598269156502cea86816500f62f3401780c920d620147f987f310fe1dac41283531ec6) (q (ReplayFast.packedGroup 6 0x8bc3dd934f069a08c20dccf01098214f401d8463025e3bf40af8853037233cc6b9818109023a8c900823f22e906e6017860701ea05dc11f857282bf3c042608c76811b023401d8ec88167003478084cd1a9e1df442a87790f821dd43c080e9007600bc30385730a7e150429d8f031e0e3bf49fe80a301663a2c7738c5902be3a8a046c00d01fa041c0848e511d1607bc0468d95026a41543d5885502ee069e6b98cf282ef00ecb898eff0a123c04017860701ea1334067413589a23c12046c1071ca204247458461001a023425c84d3200a33ca046c1071ca2042474581ef021a042c07e8f01005e181c0068c7320aa40cc7df87bf0ef23164751808d19e6353c26680ad9dfe3c142a88fbc810f00ec0178607001a0774b8590af116500ee043803b1b2a074c9c4802e810f021c77c803b1b2a074c75181cd1d16079c01781b50c0e00340568cf3008203c411087bf0eee0204082c4cb1e0102b601d8d95039a3a2c0ec8057036a00bc056855109ae02440bb8e510afe04143038c730a4214ac77e86171e0616f42a29342815b00ec6ca81d900ae00bc6398efb015a15ec29580910c2e05dc2d040ad810e3be422c8f0100d600ec6ca81d31d46073474581e7012e076402b81b5005e31cc05e80ad226e0c1495e86171d7a3b94781804d048e592441d87590116089a056c607001a3b9c07b82210f7e4104b248f030aa6035c2bf4087807636540e98ea3039a3a2c0f381b5005e021c2948193015a04c67c68cf2815b3bec303800d01e208843df87c10eee02b475e934b01b7131478040ada24e14a463991ff05fe0c3c7738ee50dc63642043c03b1b2a074c75181cd1d16079c04b81b5005e181c0068eff01f208843df87c30eee21540568efb00d614f480980db19e6130c043934b019e0d2c75e8a791dcd036e77f80ad1df614f401d8d9503a63a8c0178607001a06d407c8f01098208da056c0ad2a7a33ca056c03b1b2a074c75181cd1d16079c0178607001a06d477f80f904421f0c42a87bf0eee076403a80ad010e4d2c75e912128ae033c53c959509a246ba067c50d0a4606e42b940ad81b63bfa01dc02f036a181c0678ef9015a33cc0988ea300763bfc06d80e9001a353c0d387791e061f047f7403b826a3a2c0e781311d4602b467980cf1df200bc780809f01d206d4303800d0076064c77d84c51a9e1dd43bc87810f820884b1f81eb1e063bdc2a984391eda071e7728d211dcd064e26792b2807700ec0748c730a1a149c05586170f0a3c0c3e0963e826b04c475180ad19e600ec07480a5005e06d4303800d032631640ef87bf0f7a1cb43bb87811a9e02ac25c850d134e189a098c0ad019e3be402f81b5005e08cc0e38e8b02623944083813482cf3bfc06d8cf2826300340f781310c323c0c18a87a30f625a9c2da85bd1f0e3bf2098c10503de00348728eff19e600343b98d4f01b7133478040ad815a059c77f802f019e3be406d8f01014a06d4303800d041e1884313872d03be04c477d84c10a7a08de111808b1ca1088e0f4884b045e1eea098c4d30b3204c20b3c02f019e3be406d81b50c0e003426e8167011a3944751884b0f7e40cc098812a81b703bc0758eff1d4608cc7c440cf819e03a407580ad19e5033e78081b501b639440678237042b3a2c023802f0c0e0034265826b2352469c6a7850d1dfe3bf43bc854f0f82316475186191a1e391c0cacf950b35033e06d8e5108e606d40178607001a31cc0e381cf1d46065477d84bd0446143428c85131dfe3bf40458cf30d0a353c78187730ef2185c2e188390f8254ac11086ad019e0852111c047001a09ac11b4195838e3a8c06d8e51008e06d40178607001a065428680ab0f0a1f0411081ed04b506560e38ea3013e011c0da802f0c0e00340ca80ab0efe1e1441687c10442033c0f681eb1e063bdc2ae8e8f0872429477e89432d61065628c85131dfe065477e40db805e088c02381b5001a09fc41f878504fa45740558efb1dfe14342898efd1f2a16d40ca8e8b03de036a0cac551036a3a3c0e38f031d461a140ca857e84ff06d40178607001a3efc3e0831510963a2c0e38ea284fb116425e80470c0e0034b2396490946127cb218eff1e0619a4067854b1dfa18647838ea322da0b9c8cb8ee705d64f0c772426b9a9e03a48d2425d8a964bd212dc5991e05094e0838f80849f0c7414e423f8a223652118c3651dcd08be41c8273093e005c82a41a781f2003401d8d4f0eea1de43c087c101564a5462c850d034d086e750886483bb143428c85091b29075652d8cf28377250c4e9413180be04240989293026904c602f81311ae6063a0ccd70b0a1e116c98c419589ae33ca0b9cc3b0b5d059e0bb8f8882570c54745408399e60116262802588be150c9948d4e801b05740418ea3025633cc780896902de07f4707900d008a003411f8725233100360418ea3001a3bfc0958cf312d23c040b78e0f201a05740fe81070266075463981b502ce391c30c8f030c3a3a2c0128d95007603a49d495851df20ea477e95750db5059e16281c71d5206aa022c0831d4604ac67989691e0205bc707900d020e07f40068eff02e615e40b38045013e071c20881aa808b011477380831d4604ac679896903fa003477f81730af2059c87d8ee5063e186478186071e0205bc70780251b2a03a4032815d1d16) (ReplayFast.packedGroup 6 0x5dc67991fd2a7a3bea0bbc4cd04d5005e77f8ef9002e131c78040179dfe3be4006803b1c1e45743c1879b01de4a2400b825682af16640c54073814600ec7078043001a353c135850d1f2a0eac2da815f1d1501c66798ebd001a3b9c6738a1c801f492c02d852308c6125c63980731dfe3c04051920125aa055c78186090a7e05dc0388f951cc218dc1ed8a83001d05de78186cb0076383c0068c730b6a162494b95790b922c944719179039239440cf81911169055e291815680e7492c291805b08c6153c7c3942309b6125c9e68581061e0dd2009d24b1b2a03bc0bb84631df614f401d8e0f00aa0244248850d1e02004c0bd8ea326e641fc8ba40139df6028c01d800d1ca2168499f818b0ab20a4418e80132c2a07d47458ef70b8633746b38073253d05de77d817589823c020b3c4b908c605d40b38d1f1dfd059e2b284b92e7a059a0bac4b90a3a35cc0b34095812a00ec707800d01fe07dc8079383063a1e8c6b0878126e63a8a0afc03b1c1e06f408087730eea1ebc3c0819b0076383c0de81f303e23c0c77b85591ace439c0e3414da53a06ca0a0ce51026f00ec70793850f461e0428a937282574e1472841098076383c0db8101001a3c04084928919e6042c77c40f7a06e153c01d8e0f0f66443407b8ee7219e0cdc45b40f78076383c08081e70f66066c2da9037021a3c1c00680f704423c047c38ef90076383c080800d01924a2430587971e0620e42cc825d1df504360068339068a3b9c0568ef68217118c02a84dd26fd042601d8e0f03ce210477f80c901e258fc33b8f031df216647c38efb0b6a131440e40c983ce00ec70781011ca2032467980f11a8219dc3d98ef90336034e2da8f868193083c01d818b1ca2383c080800d1f123be494480b3a2b21e5a056c0f721c502362a4854f0c0e028c01d8e0f001a0294021808d1d4607ec6b08f01063a02b406181f903ee3bdc728833d00e6439c0878ee51dce0bac05980a9036a06ac1de8411220a33cc26288bf0ee6417441c9169211902ce7728f010f061dfc820905d2c923be423194230a3a1a8cb1992691fd23af2056cf01012a153c05180ad01d203b46798ee720ca433c9a08ef908c6508c28e96331d8902b62a4806b2086034c82085b52c923e1c77c408d812a1524035803b1c1e00340f680eb037e404c110831d0f7e40dc819820327063942045c03b1c1e181c0de8f01010f00ec70781010a9200349a185b51f0e3be403bd6492a524a22037c50d0a22124402d8d9480bf00ec707800d041608041038e511d463a2c0db884a80a35c2c8578790807700ec02f8ef900a23944083806f1dfe07749d88cf3016601da037c06f1df61544043808b1e0a017c77c8f0100760144728802f00de3bec9d88cf30996166425b81070cea361c09981750c462a8c2f5408b80763dc2043c06f1df6017626a8f0480a30144017805d02123a2c7808607001a0e7418a405d821a042c019806f1df6017c77c8f0118e612e426380ac80a3017c77c8f0100a212e426581d480a304ec01d805d1d16021c0458cf300a204da045cea300be3be4780803b005e181c00680750106063c3bc87c118b244046ca408780ba3a2c00683151f7e1de404390d519e5021e01d800d1a9e01de7c08d9480bb019c02f8ef90076022c78181f7011a04cc0c08cf300ba3bfc29f808680bb00ec8ea85630266060467983bd0b6a01bc77d85511ac204dc18e802f0c0e003402b805d1b2a3af404a8d4f01d21dcc069905d0a9a49bc03b8f06811b022c09d806f1df600ec0178621011a063c099408d80a259e2045c09f0276019c0378efb00be3be401d855d040e4ff42ba829d1dfa16d418e809b0266022c751818f03d201447cf84d71dfe14ec07c954e8117017c77c802f0c0e18640c08eff0fce33ca041c041216d01be01d808b1b2a01bc1298e5080df04ec041803b01163654a6486cd0936017c77c802f001a31cc2d085e90be6050c03786171d16086c77f408b893600ec0178607001a022c77f808d1ca216842f485f30c3215d4751812b1d150236041802f01163bfc2bd805f014a3c0477c84bd019214d436485ea81073c0401d800d0a1236540468efd028239449d880828283023477e8543007614246ca805f1df2144c02384591e0212f40178607001a45cc0128e8d107620fc67985b510623efc42b90cb08f20c542d88e8b01ce04242ba814d0361023601d85091b2a022c77f849b005e181c00680c91ca2023437186191d4604acb748e8a82573b0c62c40c981163bfc780805f1df212f401d802f001a4ec46798d4f0ee620e4b248f030c32082cb1e8ea301920852046c03b1e02017c77c84bd005e181c0069173107e3efc42b83150b623a2c15381091b0d022e780805f1df212f401d802f0c0e14f40ee80ef271615ca02fc08b1dfe023477d8f011f1a33cc262808b1dfe3e34679803b2e26365402f800d1a9e1dcc1398137020e04240958e508117023477d8f010076003429e84c10282214c427877702be3bf40bb8d951a9e33cc04590cb0302394475181e9045d05de29185088283023477d81b91e02130429e856500be00ec0178607001a050467980f502ee15cc6ca850d1a9e582c24b877909ce215c32e82a70b6105060468efb1e02130429e8565005e181c006808b2196060472888fb1d4605040f480f9063a))))) (q (q (q (ReplayFast.packedGroup 6 0x23410580c881cf1a8c1f381b51d1600ec6398307209a0a441678ee5230a1cec77b40b380e6003c6ca40a3834a58da03fc0731b2a028c03f8f030ab2170c103829d016606d49fe81af0062007c0198115017602e466e92130a4a0b341ef90a5066e355c7ac40b381663bfc78080731b2a01fc78185590b86441c77c84c70076383c025820701460a7400680e71ca203fc94487970f3e417441c88372c8e3bec7ca94090a1a11dc00c81091bba0724751861514350426351831d077a0b641658ee481cf01fc78185c30ab201cc6ca80a3007658f408781b30392039c8eb83730749039e0398d9500fe3c0cb1e81c91d4607442e181b3021e15648838ef9040e028c14e80b31dfe3c0402780e70a1a14940848cdd05b2047c852891e8213131c01d8e0f0096115c23484771df603de419885322e9039e0398d951e0202cc77f807f1e0658f40e48ea30c2a170c2ac91071df2131c006966d1d1e115c3d38efa80ff02cc77f80731b2a3c04006860901ce03dc0e48ea303da03e411087bf10be042477c816700fd042607c8609001a07b411087bf10be131c03f40f781ce01cc6ca84e901663bfc069804f1e0218242ee803b1c1e47ac2918ef9147a18840d88e51038e3c144478efa81cf01cc6ca84e901663bfc069804f1e02182429f80a30076383c00681b523d614342918ef90096131c07b857310a64104819883310be59246a5847708fe16cc77d8e5108ae039c2ab91e1225a0e9207bc0b31dfe3c040da84e901a600ec70786090a7e003407c8ea3036239442ea8b2481a733cc07a802c816701cc6ca84e918e6153c29080b31e06034c0da91eb017602fc679802d004603cc07885051dce3a8c36391bd06123e4c63040d381a617140398d9501663c0c2908f0101ee38c40fd91eb2e263a8c67986851df103de0398d950a42153c81b80f7017602fca3d801f00460a9c0d58505148a0f7c36394570b0103de06980731b2a02cc78185210a9e3c0405184e9039255e475181ed01ee14140848cf301e200b2084c6a3063a013cb63803705ce0b3c12183db1dca0b1cabb810c81ef182c006845708c611a477c8efb097a1e9a069c0731b2a02cc78185210a9e3c040069635220e3e5428181c91df23bec22b8ea3097a1e4a059c5210146170c10383ab052a00cc01186431ff602f439b921680e700ec707800d014a01cc75181bf032e004c781854f01663a2c2e180d31ca203fc9b5850d1e7d034e2e1814d2c7902ce0398ea3032e3c0c01d8e0f037e004c780810103ce0324105808d0f3620f40848ef90f7a3e1c3d8901e811b1efc07b40739e02028c01d8e0f001a023467980e900e63bec2628d4f01663a2c0de867702be004c0698ef881670234679800d1e0201cc77d84c51a9e1de442b877510621dcc41c84e9031e3c0c01d8e0f0b8606e47c38ef908b24bd49e285af08f6152c1af407389d202340c78f0304020a442ac8cf31e02028c01d846900e63a2c2e194090166004c0da8f6b035a06bcb1e801f022a0b640c68403023102cea0482010146166439b818d26463572039c46901d200ec70781bd0cee01cc0b38ef8811b00ec707800d18e6042c23481cd09ae3e2c0468181033e394408b8e8b01664dc208bcfcd0c7a028c0fd9035022e156c16c95e4839b042ca9e8ef90aae029401d8e0f1dfe004c28c81b5037a3a2c0d88d611ca207347818e8f2812170c29b907b1bb90736077853f0129045e92780a30062007c08b81150b3a2654a04410b839a3be408581b8839b3bec78081cd039e394401d8e0f038e06e40e9cfa31e05073e780800d02f6024402a8d811df1073606b81b8838f352c7e09648837300ec70781c5002506c6b1e8fb324863eb20cfc17b0125065e274818f0076383c0218f01001a03ac0f681bf0c1645bc00982210a1a042c3df8ef92082592477d84d70119060601d8e0f18e6023428f850d0aae13a400681811e0639dc91285830c0e063c0cb8c5f1d45065e08782031f2618740bd8d37032e3a620c7ccf301d200b20c0c5b50076383c00685990b86394474581ef1a4502362ab857e81170174b90402d9e023bf401d8e0f19e600f4006802d1dfe1334040877910ae01fe304800d0b5900b67808cf30a9e00b42c0854f0076383c01e800d18e61434290851d0a3e365477c84cb010209ac3b981b5037e06f440b82731d463a2c6a58d6118c2394418e84212c76478477b83bd03f20fea016c5651e0200ec7078cf3007a0034016850d0af6148428e8d951df2132c135894d139e06fc93694f7176900b63038f010076383c679803d001a022c03f877910ae00b493f8ef8805b00b4782408b99e606040168d1f2b2a345c2678a791df63654046808b1d1506063038f010076383c01e800d1df2132c61a41778076383c01e800d0a9e154477e92a51df501c686f8080802f0b9c75e82ef1dce02940c04013802e00ec7078043001a05dc2318167002633cc135889d0a1a0b9c0c7807100c243cc248865d09cd063e01d8e0f0086003400b817702ce004c679889d05ce09ac286947300e201848798657031e3b9c17590991dc9063e36195fa80e30b9c052807103034ad41764013802e54f477f801702ee004c26f8f0482ef3c0400b8eff0076383c021800d1dfa14440bb8cf3030212e46b94181802e003401d8e0f00863bfc7808efd0a22) (ReplayFast.packedGroup 6 0x34821878d108a20cc3c087bb002e365404e804f011606d40db80bb1d161434103829d06723b9c21182250c0e18547cf8eff1f0a137477d96371df1022e0f5800f1dfa026c3c68781108a1eec00b8d95001a45540458efe802f07ac01d8e0f001a06fc8fa80ad043e0b9c7738421232d002e0088ef703d63c040078efd013600ec707833100163be40548d95008603ac03980170262015603280b4802f00ec70780a91b2a03ac0088ef7066207ac7808f03001e3bf404d801719e6019426290431df635040d44017897202a46ca80730076383c075800b1df2004477b833103d63c0c107800f1dfa026c02a80910316166477d806b0f1a3c143c09039002e47d2054c00b1df23c04781820f18e602a425c80cf19e6021c77f8553224e5c4c29480b2819f13342628eff1df614a40c940a980223bdc19881eb1e02003c77e809b0076383c0548cf300ca00f407880b5912e42da054c00b1df2004477b83311e023c0c107803b18e6005477d806b01523bfc2a991272e2614a426e80b387ce053c30b857c815307ac0078efd0136003407c86152d6a404c42a80a3836a033c900401589a616644c4400b80223bdc19881eb1e02003c77e809b0076383c006808319e60054033800b00d6394477d80991b2a025c051850f1dfe135c4a740a3801e3bf422d803b1c1e012c0068477105e20d4416879d09da04942da81b5036e50fc74540998a264daa00ac00f1dfa026c78080111dee07ac198808319e600ec7078015012e3654075851319161e3204bc4b927ed00560078efd01363c040088ef703d60cc40418cf3002a023607c80eb1dfe3654045d3b51e0900560078efd013607ac198808319e6116c01d8e0f00960034821878d24121e6c41990490f7611dc28685131b2a013c8f596c7036a0b9c05692891dce005495e8e711dc9020e03284cb01e2225c04140119e023c0c107800f1dfa00ec707820d0116154c87d8ee5011a3be4025845b002233cc0c88065099603c404187730eea1ddc416883108ee144c6ca809d214a3c1c04c88b103ce07a42da8e8b1ca206cc08784112345004601d8e0f011a3be4781800f1dfa00340088f071f6242946ca809f0a264dac0808e8a802300ec707808d1df2012c781820d0116154c87d8ee5041e003c77e832b00223db404f809d1d16076c46a8d951172144c3e64011801e3bf477286a51df23b9c78284e120723af493487eb109a435c008408d811604c4781820d0116154c87d8ee51e02003c77e809b0076383c00680f1011a13140818efb1e0e166419595891ca10236078803b1c1e00f4781820d0116154c87d8ee51e0242dc3ba8781011a36540df80a91a420b9c8ed8ee6811b1dd4801877320ba1ddc078803b1c1e00f4032820d0aa643ec77283eb001e3bf4006809d224e5c4c85283931eda0b9c0da8f0712860c747738e7101320b24934801503ce451a045cf011e06003c77e803b1c1e003477f807301f218546ca809d214a3c1c0458cf3007a014426690b71df21dcc3be86ed00b6417442a8ee7019e02f495e8a7905ce3b9475e82471ce1022e0398d951e023bfc781800f1dfa00ec707808b1df6023477c850f01ee025a046cf0509be023204bc50f2c6d0236039807e811702748528f07041a157414e833702c9021e780803b0972130497281571df501fe9fb8d9480e700ec70781bf002500b69c087ab108645ca007c0731b2a00b4027800f00fe3be429184d3249101fe04381b5001e11a42ab802d00fe3a2c0468f0303e600ec707810100e63654780800d25121e5c13987af1a96066c72885b50a06148477f86810169021e0398d95005a013c0468f0300fe3a2c780800d017614842918eff1df2131c30485ad0076383c080800d10ba216c80182732512352c0db80e6801f01cc6ca802d009e3c0401d8e0f1df6003c05d850d0a42148c77f80a31df1003e0468f031e023bec01d8e0f00fe3a2c08080731b2a00340da8077001e3be2016c08d1e0601fc74580731b2a3c042748cf3005a034c0798eff1dce153c290808b14f23bec2628097036a5c5c0434097801a5c4c1538ef902e65922046c03b1c1e01fc745810100e63654780800d18e6025c28685210a46149477f8ef9011a02dc0598cf32e1603d43ba8799106206dcb1b8ea31df608046c98599031902ce04b80731b2a148c77c85211dfe1434780803b1c1e02cc0518efa81cf394405ad1131d4502ce04b80731b2a023405a80b28193136478240b3911e3c12046c03b00e6365404b85231df2383c03f8e8b020214342908eff016602e40da808d1d46149463981d70c3600ba059c03b1c1e3c0402584c7001a013c02c8cf31d7a5c2c3ba8831200611fca4b9406812f156401d8e0f00fe3a2c08080731b2a3c0400680b31df2025c05f80bd2d8e06d40118cf3251219dc2818797018616d48b140978076383c0598ef90096156403f8e8b0202025c0398d951e02003417380c90046013c02c85032a2633cc75e85b50d460194265881d1d460a4418e82cf1dca091c16387e50eee1d6cb8584591dfe022c77d40c981663be415185590076383c03f8e8b020201cc6ca8f01001a31cc05d81b525121e5c3d7808d1d46039c2838d3908e216d40cd80c303de07c43cc8e511dee33cc1cd9104811b00ec7078f0100fe3a2c080800d25121e6c0f386811dfe)) (q (ReplayFast.packedGroup 6 0x3a8c0088d95002e33cc26e85a10c32567200bc00f1dfa00340228f00802339440008eff001e3bf477d854300163a8c01d8e0f001a31ccb8981c91d1607bc0088ee71f1a33cc01e80f31e0200562628081045e1dca008d71300b644dc8dd40018a1a00ec70780ff001e3bf477d845f00d6002c751809b001a14442878d951df2016c90092d5273206d474581ef002203ec77382fb060a3c047728ebd0002091c8a9401183de00ec70780ff1df6002c751800f1dfa00443d190330f6222b40cd831d0b7a3c0c10090d10ac23c1c192832b1dce0bec772401183de00ec707800d2705002e00880731b2a005400580651231002e00580111dfe183407c800f1dfa15140f6809b0076383c006802d20861e348099049036a06dc74580830022005c77c8eff01f2003c77e800b0a8a07b404d803b1c1e0034230805f261e394202fc01100e6365400b8ef900b602e4173809d021e50fc8f08037157e0ef41e78243211a3b92016c01100e6365400b8ef900b6005404e800b0bba31cc18e802d1ca201dc041807b1e0e0c9402f8ee68107004477f8efb02ea003c77e845f208200448118efe80f7118489e81470abe19fc14e85970e16161c0aa8bd9223e09441be4077802201cc6ca80171df2016c04e800b1dfe183407c81ed0bba003c01d8e0f001a1efc1108225036a06dc1a680b91d163b9c17d8305021e50fc05892fb0b8d00b618e801100163bfc30680f903da00340168ee700ee40cc3df972280ef00ec9c28e0e80bf0c7400880731b2a005c77c805b18e60cc41958ef71dca4af417d852d085e0d8a016c03b1c1e03fc00580111dfe183407c81ed001a0d3411287bf20664e0200bc015002201cc6ca800b1dfe18340078efd001a014448c40158016004477f860d01f2003c77e85450076383c25c80151df2012c22d850f0ae6214c4198476802b005409a8efa802b12e400880731b2a002c77f860d01f207b40078efd001a117c00a8ef91e02408c41f90410f82214c0519154802b003c77e845f0016004477f860d01f21514287857310a6410481140119e02004477c800f1dfa00ec707800b005a3a2c03b809b0a8a07b400a808319e6005c02f85b5287e06cc78283e1041e4ed40f14077801e3bf404d80111df2002c2a281ed002a020c679845b001a12e426b87931df5017e0058f010c16003402f885b00ee12e42d640779e02017c42d800f1dfa002c0088ef90a8a182c22d800d0d1616b443484bd108e3bec276855121ad017e0078efd0016219c345402d820206dc2de883d26de352200ac0c500220054679802d19e63be4107803b001a3c040c880558996273a016c03b1c1e004477c804b0016003425c80810ef2215c780860b0b5900560078efd00223be422d800b001a005425c84d71df61e4c7804015802a394400585dd001e00ec707802d02023a2c101807b23c606ca016c0151ca2023c75e80cb018a004477c800b03da003c77e803b1c1e00340168ee51c920cac1238ef71e0e4cdc88b89350f82027c04e86071ac60882016c0151ca200b4773831d00223be4005803b1c1e003405080551e0e0cc477b8209111a3bec02f80771e01017e01d8e0f036a06fc11e8d9480ab003c77e800b0a8a00ec7079065126a080c3038e8b036e054a016c323063e0c9477b8ee51e0e028488b4015801e3bf40088ef90076383c0059385002a33cc09b8d9527ee00ec70780ff001e3bf42a2800d0972135c0168efa802b3efc3bc90330f7e031418e803b1c1e004477c804b001607b4006807501023a5462184b90aa2160c303805f0449004600581ed0076383c0068011010e39449c290331f7e1efc3bc8015063a031410f84211f1a33cc02a8e94802b002c0438e510076383c07f80150972003c77e854503da026c006900f01e2069a043c0111f1a33cc0438e8b013e080c0458f0080f7027c18e829d0aaa3c1c198832b00f63bda045c0f100ca003c77e800b0a8a07b404d800d0c1605dc12783f6810f33cc078803b1c1e0194008800f1dfa002c2a281ed013600342de86451a9240843d790f10f760c7410f805f884201561a48230802b3c04008800b03da00ec707860b026200f485b90572221004601d8e0f036a06fcb898d948017083c0078efd0076383c7818f010016150c2a38efb1e0e00540088cf3007a42dc3b982730b3204aa008c20f1e06003c77e800b0a863bec29d8eff0076135c0088ef90b32005e01d8e0f041e003c77e800d1ca2062c07f92e50132365200acf01007612e40818cf31e0a4eac2cc802303160242008c1571f11002e7808f03041e002c7838011020633cc00a8eff00e6021c6ca401580163c1c7808011020633cc00a8f8d1df100560058f071e0200440818cf31e06003c77e84bd1df6025c6ca8599028100460058f0700223bdc0f58f011e06003c77e809b0076383c00a8cf3007a03c485b80550eea1de41918e490f021f047738f4f002e017c1038d950c2a3a2c17d8eff036e19dc8938ef8802b002c78380111dee3c0c639808d0152022c1918e491dce3d3c00a902f1e09005601d8e0f1e06002c78380111dee0234054808b1c923d3c1038e8b036e04041058e5103d63c04107800d1dfe01cc30a86811b2a088c77c80151df502a6781806b1df6019c0d4408b9e06002c783856100223bdc0f58f01001e3bf404d803b1c1e) (q (ReplayFast.packedGroup 6 0x15041988025248e005c03489272b4e23e200bc0f9002d009607c89111226005e00b879480271b8414283671dad00461b3828514721654314863f005e004451c83671d9a0eec1da8013122a49ea009ca3906ce3b341da83bb0026240493d4017a02621542ed857280273b5c303838702ba12e433485b310c640045a988910df61f6474482ba802328e4142859506ce3b341dd802f076a18fc4b9927a801f2b245258355084d00366678e83056e3a1a005c14312b50016310802e80030014000800b026a3be2005c005097200ec707801319e600f4000800f1dfa00340cc805d1dfd00160098cf3000a3be408280051df200040058ea3001e3bf400689cf002214342898d95002e143c8a88efe802f14349fc8233005a2faa008c00d007600147078ef9139e004c0c6814b21f2003c77e80111e06151422d8cf3007a002c7518477105e20dc416877d09da19cc6a785b51d164e5c6ca4011800a3be40098cf3000200ec0068599031a01547804005800a005c0088eff001e3bf40008461002633cc78084cd004a3c0c304806f17b500960088eff002633cc78084cd000a0004230800f1dfa00ec0068599031a01bc4e64005802633cc0088eff01ea003c77e80011e0a051c783854708c200ec707803d00163a8c006850d1e021334040877d10aa1bb42b98ee70c123c0c10085990aba56cc0c690cf000a06ea00bc0011e0a051c8754011800215442bf8c730002005c6ca8551001e3bf478281471e0e151c0058ea30076383c2868527002239442cc85971e06171c2c186071f26009474581cb287d009608081bd02a5004600080171b2a15440078efd1e0a051c7838547004a00447814025802633cc074803b1c1e00f400681f7012a4e0c74587a3037a5c4200bc5292565004e000953d0002032477c800f1dfa004c77f850f1e02131c3438bd680273e3400084d700163a8c007803b1c1e003400980171ca205ec7d692e523b236544c1943f037a3a2a00bcf011df2000426b808f1d7a01fc01d8e0f01fe019c0078efd08b6012c0058ea3013600943ac87a3002d00960078efd08b6144c01d8e0f009600ac23e80ff00163a8c0068267024e00943cb402b8076383c0058ea3105e009613980179a96074a009c00100163a8c00982331f09004e00084d7012500060058ea31df60004009801701ae073a00bcefb19e6036c01d8e0f007a004c00b81b5001e3bf477d845f00d6002c751809b001a31cc01296430eba3654421900303921df474580852b520404079875902463b9c13191bb1d7a016489b40138026002c75180011df612e40e784c28027005c0058ea3036a004c6ca8eff0002010c07a802a8087003c77e8efb2c86210c3be801700163a8c0da80131b2a000401d8e0f001a56a4015d11319e5005e0008efb00163a8c0078efd0076383c00680431dfe005c7d68cf3098600f407a8070802f010c77f800b1d4600040fe8efb001e3bf46398607002e05ec0158d9501de14447cc84b9039d005e0218eff001e3bf477d854319e6130c00b404380023bec0058ea3001e3bf400680430c0e18647808f03008a013c0bd8cf3098a1e2cb21404f801e3bf401d8e0f2b96476474585bd052d01160058ea30086186400081fd008a360c11c404582a20002021c00b1d4600040078efd1df6117c01d8e0f001a3eb4679803d1e0201142628d952c861d74b89883f10623be442b96370a1a16bc016d47b054d005e0078efd0076383c006803d01ea01440408ef90efa21542b9850d0a2248046ca4001802e394477d80011e0600ec7078f01038e3be47ce8f0480033bec0078efd1ca20004027802d0f46211c6ad85b50f521f443c087b12c86002c751820100be3d3c772804300e61cf477b80771d1606b46ee801f00660f748b24077865210840f79192808706d402180771d15010e0da800b1d4600ec707809f0392452c6ca8ee7008603b4055407780163a8c1008f4f1dca00ec70780ff2306036202fcefb001e3bf422f85431ca2000402784a7005a1e8c42384ef1ab61ea43e896430972005c78389430db2023c75e805f0b763a2a039c00b00f63a8a02fc06b001e3bf404d803b1c1e03fc22f80490eb2090c0058ea30402150c42384ef0d46356c2da84b900be3bdc0fa807300ee01ee8c681751dfd01de01d8e0f0092400c3c0800b1d4600340da81c90246365413280ae80e710841fd83bd2bca06bc00f81a080bf0f3cae2402d801e3bf477d8e510002013cb2184b908be150c00b803b1c1e03fc035800b1d46026c0068c7327060f349c083152e1e07941c38f031d163bdc0478ebd009200b427788490eb6090c1238ee508da49946b3833d079e498c21b8431087617fc0d789b50602075a016c09f214a002c751800f18e61a8c016404f8076383c07f800f1dfa117c2a1800b1d460034639883b107e211c7df84ef079a4e0418a970f0d460e1c7818e8b1dee027c852802d928611b493283cf087629ba00bce511df6003c77e803b1c1e0034679803d005a005cb21402d99e6036c77d401180163e8c75140018076383c728800f1dfa3bec2a1800d0a1a000477c85131b2a00446798c43009645cc00bc83f10863efc3be90092705004601d8e0f01fe003c77e854300163a8c006804f23d64e640da8e8b1e0207bc25e9289045e1e5a000ce5100023bfc2868efb0016) (ReplayFast.packedGroup 6 0x44a2063c725018b500c01740c38e4a1cba05ecdff1c0e131c70240b5897e258426584c51e1502ce398873307ce4aa400040b181624c5468640b19b7e0582054c0af0f0e02a40b18cbe815f397c4c682b9056e37da056cdcb19460adc6e740ab801a33541598cd081531e1c98a40a386721d4a04fc06f06a254ca04ed661006d026e74f8cd902de377a04cc2b319d1025e79a8fec812b00bc4658b98811f200c4538d6b06fd02363029466811704a49fa4089a10600ba043c63709062642026c04d27f102169e9831081074e6c578407fa302377203dc58b135d01be03d802e809b495c8d590eb26025584026405d80ba2a542e985d71532420c54d405d805e01bc2f5895900ba1f144fd406f80de2a6c03dc8ef173101be303807b153e2a142f5802900de109a03dc7d5153501de38d88a511561fbc3b580739ec6037ca78402b8dba588c015407180e209dc1a982f700e607141c240739fe620940e1937c80e309dc3f887f3100620a44c2838480df4204542406b86a209a473d94e480cf09c41aa82bf12c61f62032c47504e24d5c0e0405f97be2e5c57a8875167d017662a805d153a414202ec5ed1b065af43a580e501c60174312841f0e89017607185ed2d7a08d4507911c80af309c1388abc804f009c1dd848a80ab25e44bd898a80a317c4a66404d881e43f438685f1235601340279061022600cc9d5859a809f1684b35867927a101363a78fa524a23cea025d5cf0cc101264ec8a3307722a9496b40459ffa42649e74043880a4c22020cb2b14c6293413b8a7a8033127400c403f8d86366201dc121164d00ae3a6870f0dba297c0159070805b32ec060402b8d862b9c8518b88804b0f9c05b81e12165005e6878194802728cc7238a8a80231b4c1aa8820801f132c2668ed11f1e3b52000c367050a0044000800f002e5b7c0128ecd07760d9c142800f002e004400096df004a18a431f801300564eea009d6df004a004c318864d10e6224c378802b8da243ac017401382ba3b341da83871db2319c01686f70c9a21e443987df11261bc437a86d10026339415f84d9011205fc473802a805b057476683b5070e3b646338f771882493431686d100262d444378ce509b202240bf802ba12e3aca012c35306a2299a00bc00f000200441428367002e00ac0128ed91dae5b7415e8ace80570044000800f002e0a141b3802b07761dbc766402b802200040078801050a0044000800f002e52641b38ac915a6240c1aa8ecd24f60ed2012c35510022b2200bc8011495003e2b8800f06a60d5400b89e506ce0a144728b98802f181c017400f800200441b3802d002e09b4481800f0049005e00880010ae20d9c0168a4b002e239c0154017802e0f444f2402d8ae20a14b6f827111ca109c012402b880200965cc89e4802f251ca1040138cd2150407a8ebf2e163b4c3b9867d203a0cbc75d400180220a141b386e10026005c34c86a10cd20004015815d004a0ed41c388811d3a42540be81871bf6393467280ff007a12e41e68fbf0ef2020406180c725863ee426a8ed2804b1b841b38285004900ae14283bb1d9a15c400c842b0b52209441389e51fe6229c38d86f90056340c0b78381125500ae25c84df2dfe136401640018dc20a141b38001077600964408ecc8033268c4d882691335000600b86a109721a6433480130dc200441428367005600ec00083b5007e339402090b70ee61dd441c901d10620094726839902f20e5c75d8dfb1d9e0cb414f801908f63b4426d84d11daa222c76940258972009485b4041808200f47688dfb09b613440bc8ed51da62164726403f8ae200fc1378a5d04ea29c201fc4b90002083c334803f03120e641cb804301e242dc14d87750ef2383477488310f8207ac0228eef09b613547758fa11dd901160ae820f0c2a45544f281b725ce49ea021c20f195a33c46828245065a0a7c3e788310086342c30a938913c9010e25c84db09aa341c7d08d08807f00fc07c80eb01e208746858c9f13ca015c2bd80bc807f12e400081790cd200fc021804519863444684867b1b6e33c43d487ab048a400442193cb053d011633490b705361dcc13980450cf636dc73140459b6e393a021c6690cf219f4688829b1de900fe25c800102f20574334803f198607a40a284b11a1100fe0bc815d097219a485b829b0ee609cc01f8045008619f46d88e4e808b152c6db8ebf1cb5010e85b877304e6010a01fc273097205e4268803f008736c472e403f907219a4ae340018cd20a147668d03007e03c485b829b0ee6000441c867b0cfa3cc4ae38f268077083c14283870e260ed438d8ecd0322340c45588af0ae2046c032803f01e242dc3b5882b1bb61ddc2128a7115a224a40f58a3124ee3d9a015c0170d4212e434c86690dc20a141b384df09c2136401683b5070e00aa016cecd1e4a3ca4793804d0976095422c8d9f10764514b63402b8dc20a141b3817f00562204726402b86ce005c35084d90dc2061427084df0d3219a40098285005622643d58843005a3b4476a82551da500b644c87a3200603fc0ae8049272900ae7128e271c523eac12a40258ee609cc6d8401786ce1b8414288811db1004e370836700260eec79540138dc20044009857106ce005c3508f40802f12e40ae871f115e20ac215939303d622ac3b587dd114a1fbc95386f10c26)))) (q (q (ReplayFast.packedGroup 6 0x4c0490d840f12a1001606392e107621d44392870d0e460014061800b08d6003c3e981a3001a0a4c43580b50aa246e44758ffd062e09e2007c65d0d3500364dd803b1445002e3a887230016050c074400ba5c20ec4005911b0186046c392800f119a1f4c876800d015200d2006c02309261f4c00690ec804702e400f910e801b572c09d816d135a09a400681b712fa1c5425a400fa5c20ec488d80a50e4a0d1c22180bf01724e8400f87d3001e42d40ad400f823643b42f087e10032119c6e6400b82364b841d887250016110c049800f004617843e990ed006b26b449889ba8047003c970800b086610f41d887252b96008c95a83d680474b8400583b10e4a003c3a8872300861a6c97083b10ea21c8c392870d216a056c2c680f70e15003e970800b086610f43a8872307621c9434d86cb251e003c0118037006a007c2b64037a5c21d441d88725006215b201ad2e10ea21c8c34d86cb0e4a10cc21e80cb0e1a34ec34b863713a2561c54180368047572c16883d50e121c1c0889571027a02c4982400fa5c21d44391869b06ba10cc4a992e10ea21c8c34d835d0e4a10cc21e80cb001e008c85e82d280474b843a887230d3647c409e86cb0e4a10cc21e80cb0e1a34ec4e895870139003e3a887230d361b2c3928021003e34ec1be80870c0a1682005c7510e46003c005869a801f030c08d92e107621c9400782c1004600d404980a8806b43b44d6826921862014a6c89ba8047003c061875125c20ec4392870d004600d48879061261100d638687250ea24b841d887230186003c01183dd2b960284018801f006604445e791770c6e1a6a011c0430ada00c400f80330b1a0b74171809121da068c07288cd096e1c2c0ac8637098a12f46e693d90fd1003e061811b25c20ec4392800f2b96008c03a807b221e01a44d689cf012600d402a407b803e024446690ed0346312401a816f135901d6ae5811b012a01a400f8091119a05bc0558c49141223a2034d10f0126039c24940438e12044462280692ae1008e1ee83d921560f5a007d2e1076243b46c787e30346058c4d6803504d2025402187092cd6167cad98023012231241a8800e80874b843a8870d07ba3a6c02183d900f63c6438585891ed500d61348d8f06da0d440358d8b00ea003c7634005818e4b841d88725000a0ac415693d3055e4f740108031006a0b6c07080e502b612dc2cf8589008e0214064c32113b1011e05c80bb028637ba002c7510e46031c0648047000a034c079805902720f8c05c40d3800a1c9497083b10266024c057844301a655c42c480ef0bc21d5c2ea80ea81df02bc970843d0ea21c8c1d8872502b6038481d869a81a71d44386801f017602e436691c8800b1d44391869b0e4a4b841d881330126034c0778433088610f438680f90d960d7418c80fb2ae203d42c480e304f600144bd943f133d00163ab85e10416001207dc0312cc2044454195cb0c6e1ee207cc72525c20ec4099809301a603bc22187510e461c3485a80f5150603de328844481eb55c40ad85891ed617844bd875681df1c94970843d0866032c22183b102664b643a887230e1a1a6c32e8653150655c44718589216a056c7b580ee81a74b841d8813301261d4439180af01e603b407a85a10b361c2406940f5a5c21d443918725076204cc07a865d01ee4814ab891a323ba03ba07bc7510e46194c97083b10e4a4b643868143125e2a0c47140f58ea23632076d2e107621c9438680ed07a503ce32d869a81df17844e780f50ead03b621f8f9081a71c343a887230e4a4b841d880d30b1a15b2069c8a92ae1011e06392e1076204cc04992e10e4a011c06981430e4a4b843a8872301a61d44074c9550d35034e1d887510e1a03a40ad910f01c612dc06988ea81d300cc90284b7218e02ba058c01f004601a6acb815a808f031c07480c900d21d4497087250e1a03bc2f0843508861a0c05780b106460adc65c8ca1071207d40238059229e02e2023d24f196a32cc00180ed008e144c0798ffd237214c465b84c716d103ce173902719ae14e413d8cb681df031c074924f01924b841d887250e1a03bc22180af01ee03cc8dc855104f63ff207bc059017242f4a3d40efa5c20ec406380c9249e03bc019858b0b3a03dc2e693bc81ef081c0d68d79005d03d64fc8999192d03be386872525c20ec4074875701de0f744e791b9096e56cc4df80e30b3a39dc7b583d907aa10cc05788c521360adc64a40f3931e14c44ab40ef91d612dc2ef802e81d7279c14989bc81d31d446e340c9818e4b841d8870d01d203bc7c7846101d60324b5c40eba5c20ec4aff87510e461c946548e1b1c32133407540efa5c20ec4aff87510e461c940998ca91c36385426280eb939e05c40b48de11b7a110c88780af0cba4f62074c0c725c20ec439280e9012602d44e781330ea21c8c97083b10e4a1c346548e1b02e205a46f08dbd088610fc1e9910f015e3e4432d93da81d3024c92780e9139e03ac8dc95b30266384c6548e1b1c32385c70e81690c1236f43f395cb0b7a372a075c033025e32a470d817102d237848878dbc81d321ac8dc812f1c2632a42658e1a81cf23340b680ae81bf05a40b78dba81b7443c06cc111286102a605488cc81af1d447fb804d809a00ba069d0b50085033e70c80031c2a350c70940cba9f210b2064c1071e32) (q (ReplayFast.packedGroup 6 0x51046158c03121e029c5d88a471142037493c83b68083010458e8abd184e0d4437d82c111221f64ad3828f00862e2c3fd954b18561b742558fd480871bec1608dd117620db443a932118565b6c6104041808217bc4004041956e2c5c13482e911b61b449f18b868077248401ccb99005d007e00f8be0806f25b45cc4035aa62548c5764033857641ac125832d07fe114c14f403197162af44988b1c80471fe4060401f96922aa4a9f801e80432aa400fcc09003e2e941b68271102a41ac017931b100a201c7f98c0d10ee22bc412864d0dee1c6c607870d0e9e008c5f0847517ea44ac010807d13b64944b0d8bc30eda2de2010c06b00ce2c241f18bc2803f302400f96dd181d007e6048271003e00845bc836b005e008ea80931d1815008613887251786019c01795012c36302c4ed9259118605ac2278878803f30245f0801f16f21c945e1806700fa4c9c4ed401f805e2f843868c090e9e0dac138931b00ca30345fa86c506ae28ec6cc8c17178601c458440198da2401c0174015990600ba009c74f0c45003e38b8000801b1924000400ba13e0c6a004c6bb17da1afa003c06100a6138a002c22900d9000e00287510e46003c06380030d2a0132001d2e107620cd4392818300062abc53b8aad1fd6201443b90bd13ee295a001d2e10ea23fdc037800307620cd439287230266060c38690bd14ee0dac5568997050a295ca888277156202f431e96ff0011000e00192e107621d443918725000e134434d40078046004a001d2e107621d44391939b132e1c9409981830e1a3fdc25993d9294a002cab887050012000c00385e080071c9497083b10ea21c8c0998ff727b2002cab887050046060c259849500b6000c037939b0e1a036c4fe8c63192e13146eb400b8e4a4b841d887510e4604cc7fb84b3092a0084a5293d9132e060c9cd870d0cea002400385e10b2e056c83080e1001a0d84005802e800f52942398443087e001c0208feb100a21dc556932f14ad003e0028a6a801b4c2447a400b8ea21c8c34992e107621c9438680db01b2056c8d180e304f61882004cca71c0e05c406f80db0135001606b8004800f123c24a805b2021001600580050ea2495439180c725c20ec439281330076001cae5800922364e6c27084d9001a00143a887230012136427092e107624e6c88d8725000e572c01d80c70266002c92a8034801b00340014009a5c20ec439280072b9600ec00480c70266002c002875124aa1c34b288019050a02bc21990b51652056c018801f006603f42c681112ba21c2c0078647002a1a8c1248037103e02e44bd403799460ad46e44019800e002c063803b00120064002400f9b96382c00783bf0129006639292e1085a1d441d892550266050c00c843306ba0232007c00f19510066228803720c1003e70d81711bc1001e01d872525c2002406383b10266002c3a880050e46495425c87170842003c2f089ad012a3f2c4028877000e0b9c00c8003010a00e426884d5008627b44e082931952384c3bd8e18808709c492c89e08073000c2f080230b3e162401c8ca9192a1d5a01ccf531139006697083b102661d44386914f02861c94023830b28d1005665582b51bf1001e2f084b9050a00646538e071bbe36ec07881e90086001c70286150b625c6434e400789aa02e40038e010072380c2a180148087377c0f480f11c0e12e436b96270426234470284d50045003e01d92e1018e0ec4099800b0ea2001439192550e4a446c9cd84e109b2000c0118035001b0a14006800e806b000c1738085019e00d45208293142622ec514403ba5c2031c1d880050ea21c8c392803b09b20f4c10085f1047500ee063800500161c94970875124aa0ec409984430e1a00ec14280af05620ab47fc80210b12015201dc0c700121c9497080050ea2495400583b10266110c01b9659008600ec21f84b9008e4f4c0568059000642f40318e1b1b7a32a40b4900480c70a4c96640598e4a4b843a883b10266110c21f80470e1a453a023c0af05620ab40428def004202ea021d10f216200da01dd2e1087e1d4492a87230e4a1c3401d83d30b3e16240218047225635a2023d2e1050a10fc22183b102661c94adb8047010602bc15882ad0042015605c80c8808f1b3c09c40438076167c2c4872525c20f4c1d881330ea21c8c2e795b70086446c9cd84e1010629044c785d51801010e39292e108860ec409980430e5e02ba021c72525c20f4c1d892d90ea2495402186cd01d9010e7f484e30aa618642c0403b8e1a1c9497083b10ea21c8c92a8133088610fc21a84d909a21354254803700760a14021828906fa01640238a910e16449435a918a808f4b8421a859328cd010e38687ed28cd00ee25684a90e1a02bcb3982b1055a0abc7fc9053004209643e38589008e351c94f8fcd010a263c1908b06806f00c49ed82ad015d002697080c7076204cc0058009000900d662e89f91a861aca007c9f10069003662e8c9713f24c4c35940098e4a4b8400783dd0ea2495439183b10e1a101c976800d189a418c9fa828500fe0f5c0048fd28047572c01140359c0e38146ff93131c01008e15285a080131c24383837b06f255c426c84d1095202bc8bb800900c5003e15893d706823c72005c005018e002a006c1430ea2101c1a190631a8a4872005d2e10762379401785f12356) (ReplayFast.packedGroup 6 0x447258b51165a0f847898a1704821754005400f800e0e1415d82bf02d60a3cabf89ce801300bc004891b173100260048029001e005400387330bd61b2439589550d86002438b8f130036420c01385d316d2559c00f401b97e603745ce887500dd00562f586c90e661cac4aa8af52592175c8418afa801f17ac3648f130e66001c2f586c90e56255436180090e2e01bc04f801b1262005400790830d1e009c2e98bdc803701bc39980070bd61b2439589550d862bd457f801115fa1a3c8d6401598fe2fcc8418bee801f03745ce40098006001e5f58001805e000400383e7173220346f44007a3560fac00480070626001401494452d4a41da004d5670046420c002801b001224345cc4009800a008c0078009002a006c1b688ab0ed600044858b11005642a4587402b8046229444186fd0b6e355200dc74b127600a200ac74b15c624ec5c940098012202c20d400f80461d2c002871900510026002800e800300140048717118e0054ab383e9258e000200ac00711ae231a004d0831272050c36692c7173214042bd880e800f006c002c00511ba00540448005000e25640244007800e00542b5802e800f1d3400280c12ac200c406e907b005618dc3618717080e00b497688a10e1e011c0448ffd05420edc0228009088629e485a916b025a012c0ed869f1eb6164c0034031800a1d34203874125da1c3c1ee808900fe00fc69a402d8e8615843a04005805e00b4102802d027e001401890ea800b1d3420790b5000900c63a6823507ca00c447b91391fcd00b600a802c806715542bf403186720522016c08901a20b82014c211005d009600683b2804700bc0118025028617c43a5802928a648c42588f7311bd00a63a585f1083a00940a1801507e63a62012c02f004a242c5cc4025a3560fac00a8b99270e31444a44023805e1c6c388896717310086017896b1731007e02f806e8033162c254859a801b1c349fc91ab0be243ac92b8397009e336a005c00d00160064017803b0e96007c5f092bf00420c3413082990e3622947f9906b145a176c5d140218e961c3c016802301821c1c31c852f286e3ed200fc74b0d961c3c9114019801a002c00c803b0bd600bc01b802109e20f7c14c85d1003e0fca010c299006e1c6c45288131fe620041308271004200a47e5811b004a28ca014c80104e229fa010c299006e13fc1fa801f87ce1c6c455876b0e962034ab692790aca493437783470da2281400d82cf2269006601d88dd0041002e006800b003e2fc40178bff00f2270a005c01f17e2003401380290d8e25c400c93db04f200bc4e18bff0166145c05b8289210e002c27983648053270c2068bfe804f007c006803b18560064613802717a62af41aa93b92a963cb4369887910561f7c403932520de07ac0194027803e00ec02b80198d961c3c4e183e7223200a4602400d8076007c0208019001a25c45f88bd3006a010c013803d006251048038419082e254411584ae806330ac58e8c210da6014c1608054804f0134348963318424b6c018802706e610547eb404d8c6e38b45ff4043963a2f4c1a986d1008601348508ff30fde529ca41838505ee2e2c0e2825f148d01566108c2b007a18cc02a88830d4e13a429784af04be00c202ad0a11639014ea7e88890fea5382026c6d1163a0d4c02683eb20e61092026c02f27861c3c297804d0d8612bc1f09118809b1d2c19f86eb0e8a17d430f404392e2510436e86e70dd200f48d5874b08321cf44a88de3095d00f661280dd298500d600f8000801b0104006803b0032007c01a803d00ba09a4174808f11b61b443f88b6d05e20b0447f403d800200d401e80c11ffa010c14c833b084e2f02021c0c104c21c6c62088a50da21fbc17882c1256e23fc00d403da88200f41308269005a016a01ed4410a1a236c02c871b188200f445286d115122d943f788ff058252c201ec0770e36033402d400d808200641de803b15f22bb40068b17006a2964021944116321c44a4390190ed2229445588af16363fcc3ee882b005a4c9413081eb11b60d6c1c282bf065a05ac01e80f107fe40f404040439606175c19d8b150ed216e4620400d8082007c0064019803e00ec00c8001009a014c060802d006a510402d80431636406458c404384d2010c02a405b9576406455c4053809a2c745d88bd306a6529c10b8c2b0c6e1fe45ff404d84c2013458e8bb117a641ac1a98805042e1fcc3b5807318550136130805315ca41ac40388af15da00d4026871a80a7014c02a4059853200ba02acb9506a6109c19d802f15ee1c6a029c2612a62010e83588050ed61fcc10b82f7014a1bd42b2851b00862f445df86c32455010e8358ff3104a201c457937d0c26010a00ccaf9176e00645cd404d884e0cea00cc03b003e2fc41b6805d1a5a0ba41f58018808300ec00f804117c1010e19d871a80830104021804d00a6015402c89591612016c1348ab50bb227fa02dc8db04310166126826111b6035202ac2990e36012445289591fe60934130906b11b62d7a029c043080e2aa4584867105d10136387804727c61b44021804d14fe0ba4572404da50e00bc14c871b114a3fcc8358261018200b4011944d0a5d010e3878b1d157a010c9f186d1008e2ec4ad188050ed654ba023d567045a0e9a021cabd163a0d444b88b8b00620fe4610802b14be))) (q (ReplayFast.packedGroup 4 0x340e085d316090036568866f15a5001e2f88013238e001cb0d800b002a4c3487e8003001e07fc95c86191d0253348db86d10ffa45f40198097001a57e436486e111ca239c48e88ec803743f40018024801743f400d818700162e6200dd30d27123e9c00e8b98802b003c9778b98801f43ac2f88013270e1554007874f03fe186490d91b725be4fac08e4011833a138c003400f801e028c0018364801f0c0c5cc400d816a23340ac873f0ace12f404c400b803a3f3a002c00f000a0314017800b09720034007c00112e200e2002c02f000a46ac87583eb0da20be41aa8aa8800b00144a58038801309c44b14005800600144e1400780122f9c47980068013001c00180090112001c3a485eb257e494a004c00700220024044800d236900265a080110bd6001c3a4806f0e1a002439a800f002a2e44a3a83e1145e17642ea8bb917c1005600488752b462eec40286370fe61daca588f1b2a5d003e03780150036224c0078ff306d2539200dc269000e1d242f5952f20561b443a083eb2b5e1d843eb8b9e802b001c0378373082a022c007c269069e224c44a889b1fe61f6c415937d2a160fac007401196d601bc00480070e1a17ac3a48735013e0054498890715d200447258aff15c23c4c1208a0a802b001c38680090e921cd42f5891b1662) (q (ReplayFast.packedGroup 3 0xba000c0010041000e002800321fa17c41e993fe8007000c986814700a10016001930d21fa17c48d590eb072e051c2d04003a1fa4c340018005076617c48d590eb00360e5c00c85a11db64e1a002c007000a4c3426a874f1fee43f484185f1271246ac6e08a211bd6005c9f8817d1ace278a002d61b0e9e001c7fb800f261a1a540059083002215ecab28003000a0024009800d14d1004e2e98a54801b003448e8a7523da2a3a006c5d3154d00260088565001255044498ff3001a09a444894830ba62dda006d541112621cc00685d31689003613692590ba62d1a004c6ef112622547f9887d001a2b1c0048ade801b) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37694 : (runProg 6 (evenMask 217) (s37694,get4 s37694 0) p37694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h56 h64 h72 h84 h90 h106 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z740 71),(R Z4914 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,Z5727,Z1580,Z1580⟩,⟨(R u127 Z2443 127),Z7088,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z163,Z3801,Z163,Z163⟩,⟨Z909,(R Z5108 u84 84),Z909,Z909⟩,⟨Z1739,(R Z6550 u28 28),Z1739,Z1739⟩,⟨Z2655,(R Z7303 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u1 Z392 1),(R Z4184 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1112,(R (R Z5258 u42 42) u106 106),Z1112,Z1112⟩,⟨Z1914,(R Z6827 u52 52),Z1914,Z1914⟩,⟨(R u121 Z2952 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z583,Z4740,Z583,Z583⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5469 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6939,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z780,Z4953,Z780,Z780⟩,⟨Z1606,(R (R Z5781 u42 42) u106 106),Z1606,Z1606⟩,⟨(R (R Z2502 u108 108) u110 110),Z7107,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z954,(R (R (R Z5138 u42 42) u84 84) u106 106),Z954,Z954⟩,⟨Z1788,Z6731,Z1788,Z1788⟩,⟨(R (R Z2718 u84 84) u120 120),Z7412,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z452,(R Z4284 u90 90),Z452,Z452⟩,⟨(R u7 Z1135 7),Z5293,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,Z6858,Z1954,Z1954⟩,⟨Z3115,(R (R Z7650 u28 28) u52 52),Z3115,Z3115⟩⟩,⟨⟨Z629,(R (R Z4774 u42 42) u106 106),Z629,Z629⟩,⟨(R Z1389 u123 123),(R (R Z5532 u42 42) u106 106),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6988 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z810 u72 72),(R (R Z5016 u42 42) u106 106),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨Z1646,Z6030,Z1646,Z1646⟩,⟨(R u121 Z2548 121),Z7174,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z298,(R Z3977 u84 84),Z298,Z298⟩,⟨Z1023,(R Z5174 u84 84),Z1023,Z1023⟩,⟨Z1823,Z6751,Z1823,Z1823⟩,⟨(R Z2771 u125 125),(R Z7497 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4384 u42 42) u106 106),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u71 Z1172 71),(R (R (R Z5353 u42 42) u90 90) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),(R Z6891 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7728 u52 52) u108 108),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u46 Z665 46),Z4807,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5601,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2334,(R Z7043 u28 28),Z2334,Z2334⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,(R Z5071 u84 84),Z864,Z864⟩,⟨(R u65 Z1689 65),Z6338,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,(R Z7246 u52 52),Z2608,Z2608⟩⟩,⟨⟨(R u71 Z330 71),Z4108,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1073,Z5223,Z1073,Z1073⟩,⟨Z1863,(R Z6789 u108 108),Z1863,Z1863⟩,⟨Z2864,Z7539,Z2864,Z2864⟩⟩,⟨⟨Z548,(R (R Z4563 u42 42) u106 106),Z548,Z548⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),Z5424,(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z6918,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3325,(R (R Z7844 u52 52) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4863 u42 42) u106 106),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1536 126),(R (R Z5664 u42 42) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2423 u43 43),Z7069,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3572,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z748 71),Z4923,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,(R (R Z5762 u42 42) u106 106),Z1585,Z1585⟩,⟨Z2459,(R Z7093 u52 52),Z2459,Z2459⟩⟩,⟨⟨Z182,Z3809,Z182,Z182⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5119 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1751,(R Z6646 u52 52),Z1751,Z1751⟩,⟨(R Z2663 u123 123),Z7320,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4215 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1116,(R (R Z5269 u42 42) u106 106),Z1116,Z1116⟩,⟨Z1922,Z6832,Z1922,Z1922⟩,⟨(R u121 Z2963 121),(R Z7603 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4749,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1358,Z5484,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6947,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z787,Z4960,Z787,Z787⟩,⟨(R (R Z1631 u28 28) u64 64),Z5830,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2507,Z7123,Z2507,Z2507⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨(R Z964 u84 84),(R (R (R Z5149 u42 42) u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1793 107),Z6735,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7434 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4291 u90 90),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u7 Z1143 7),(R Z5320 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,(R Z6865 u108 108),Z1963,Z1963⟩,⟨(R u126 Z3200 126),(R Z7692 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z644,(R Z4787 u90 90),Z644,Z644⟩,⟨(R Z1393 u123 123),(R (R Z5545 u42 42) u106 106),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2261,(R Z6994 u28 28),Z2261,Z2261⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z5036,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,(R Z6094 u52 52),Z1652,Z1652⟩,⟨Z2560,(R Z7198 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z309 7),Z3991,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1047,(R Z5195 u90 90),Z1047,Z1047⟩,⟨Z1831,(R Z6760 u108 108),Z1831,Z1831⟩,⟨(R u126 Z2815 126),(R Z7508 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z522,(R (R Z4432 u42 42) u106 106),Z522,Z522⟩,⟨Z1187,(R (R (R Z5374 u42 42) u90 90) u106 106),Z1187,Z1187⟩,⟨(R u7 Z1995 7),Z6895,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R (R Z7764 u28 28) u52 52) u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z680,(R (R Z4828 u42 42) u106 106),Z680,Z680⟩,⟨Z1478,(R (R Z5612 u42 42) u106 106),Z1478,Z1478⟩,⟨(R (R Z2344 u110 110) u125 125),Z7054,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3493⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3752,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,(R (R Z5077 u84 84) u90 90),Z875,Z875⟩,⟨(R u65 Z1698 65),(R Z6362 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R Z7261 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z335 7),(R Z4132 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,Z5235,Z1077,Z1077⟩,⟨Z1871,Z6798,Z1871,Z1871⟩,⟨(R u127 Z2869 127),Z7579,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z555,(R (R Z4576 u42 42) u106 106),Z555,Z555⟩,⟨Z1235,Z5443,Z1235,Z1235⟩,⟨(R u56 Z2038 56),(R Z6922 u28 28),(R u56 Z2038 56),(R u56 Z2038 56)⟩,Z3333⟩,⟨⟨(R u7 Z710 7),Z4883,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1547 u90 90),(R (R Z5668 u42 42) u106 106),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u107 Z2428 107),Z7073,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z764,Z4932,Z764,Z764⟩,⟨Z1590,(R (R Z5768 u42 42) u106 106),Z1590,Z1590⟩,⟨(R u46 Z2467 46),Z7098,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R Z191 u84 84),Z3826,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z924,(R Z5123 u84 84),Z924,Z924⟩,⟨(R Z1760 u106 106),(R Z6702 u52 52),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2695,Z7334,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z427 65),Z4229,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1123,(R (R Z5273 u42 42) u106 106),Z1123,Z1123⟩,⟨Z1928,Z6838,Z1928,Z1928⟩,⟨(R u57 Z3020 57),(R Z7614 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4754 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1369,Z5509,Z1369,Z1369⟩,⟨(R u121 Z2128 121),(R Z6957 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z796,(R (R Z4981 u42 42) u106 106),Z796,Z796⟩,⟨Z1635,Z5966,Z1635,Z1635⟩,⟨(R u57 Z2516 57),(R Z7141 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z290,Z3866,Z290,Z290⟩,⟨Z969,(R (R (R Z5153 u42 42) u84 84) u106 106),Z969,Z969⟩,⟨(R u107 Z1799 107),Z6739,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2755,(R Z7459 u52 52),Z2755,Z2755⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4332 u42 42) u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u7 Z1149 7),(R Z5340 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1972 u110 110),(R (R Z6879 u52 52) u108 108),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3206 126),(R Z7696 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z650,(R Z4793 u90 90),Z650,Z650⟩,⟨Z1439,Z5564,Z1439,Z1439⟩,⟨(R Z2267 u43 43),Z7017,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z5060 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1656,(R Z6194 u28 28),Z1656,Z1656⟩,⟨Z2587,(R Z7217 u28 28),Z2587,Z2587⟩⟩,⟨⟨(R u7 Z316 7),(R Z4060 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1054,(R Z5202 u90 90),Z1054,Z1054⟩,⟨Z1847,Z6766,Z1847,Z1847⟩,⟨Z2825,Z7514,Z2825,Z2825⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z4476 u42 42) u106 106),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u56 Z1195 56),(R (R (R Z5378 u42 42) u90 90) u106 106),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u71 Z2010 71),(R Z6899 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3303 126),(R Z7801 u52 52),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z686,Z4842,Z686,Z686⟩,⟨Z1490,Z5628,Z1490,Z1490⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7058 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z879,(R (R Z5082 u84 84) u90 90),Z879,Z879⟩,⟨(R u65 Z1704 65),(R Z6394 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2638 u52 52),Z7293,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4148 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5243,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1895,Z6807,Z1895,Z1895⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7584 u108 108),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z564,Z4644,Z564,Z564⟩,⟨(R u57 Z1248 57),(R (R Z5454 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2049 56),Z6927,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3341⟩,⟨⟨(R u7 Z719 7),(R Z4904 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,Z5685,Z1556,Z1556⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7077,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3608,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z775,(R (R (R Z4942 u42 42) u90 90) u106 106),Z775,Z775⟩,⟨(R u127 Z1595 127),(R (R Z5774 u42 42) u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2489,Z7102,Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z940,(R Z5130 u84 84),Z940,Z940⟩,⟨(R Z1764 u106 106),Z6717,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7398,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z436,(R Z4264 u90 90),Z436,Z436⟩,⟨Z1127,Z5287,Z1127,Z1127⟩,⟨Z1937,(R Z6847 u28 28),Z1937,Z1937⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7630 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z620,(R Z4761 u84 84),Z620,Z620⟩,⟨Z1375,(R (R Z5522 u42 42) u106 106),Z1375,Z1375⟩,⟨(R u107 Z2233 107),Z6973,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R Z805 u72 72),Z5010,(R Z805 u72 72),(R Z805 u72 72)⟩,⟨Z1641,(R Z5990 u28 28),Z1641,Z1641⟩,⟨(R u121 Z2541 121),Z7158,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z294 u72 72),Z3898,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z982,(R Z5167 u84 84),Z982,Z982⟩,⟨Z1818,(R Z6744 u108 108),Z1818,Z1818⟩,⟨(R Z2766 u125 125),Z7489,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4343,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u71 Z1165 71),(R Z5346 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z6887,Z1977,Z1977⟩,⟨(R u127 Z3246 127),(R Z7708 u108 108),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z654,Z4802,Z654,Z654⟩,⟨(R Z1445 u84 84),Z5591,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u46 Z2302 46),Z7038,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3706,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z5065 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z6294,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2598,(R Z7236 u52 52),Z2598,Z2598⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4084 u42 42) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1064,(R (R Z5212 u42 42) u106 106),Z1064,Z1064⟩,⟨Z1854,Z6779,Z1854,Z1854⟩,⟨Z2838,(R Z7520 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4558 u42 42) u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u56 Z1202 56),(R Z5401 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2018 71),Z6903,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7823 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z695,Z4854,Z695,Z695⟩,⟨(R Z1498 u125 125),Z5655,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z7063,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3509⟩⟩,⟨⟨⟨Z158,Z3783,Z158,Z158⟩,⟨Z884,(R Z5095 u84 84),Z884,Z884⟩,⟨Z1735,(R Z6526 u52 52),Z1735,Z1735⟩,⟨Z2645,Z7298,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z343 7),(R Z4165 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,Z5250,Z1103,Z1103⟩,⟨Z1902,Z6813,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z7589 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z575,Z4734,Z575,Z575⟩,⟨(R u121 Z1279 121),(R (R Z5465 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z6934,Z2061,Z2061⟩,Z3355⟩,⟨⟨(R u7 Z725 7),(R Z4908 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1575 u63 63),(R (R Z5711 u42 42) u106 106),(R Z1575 u63 63),(R Z1575 u63 63)⟩,⟨(R u107 Z2438 107),Z7083,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z742 71),(R Z4915 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,Z5730,Z1581,Z1581⟩,⟨(R u127 (R u107 Z2444 107) 127),Z7089,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨Z164,Z3803,Z164,Z164⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5111 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1741,(R Z6558 u28 28),Z1741,Z1741⟩,⟨Z2658,Z7307,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z396 1),(R Z4192 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1113,Z5260,Z1113,Z1113⟩,⟨Z1919,(R Z6829 u28 28),Z1919,Z1919⟩,⟨(R u121 Z2953 121),(R Z7594 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z584,(R (R Z4741 u42 42) u106 106),Z584,Z584⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5471 u42 42) u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2081 u72 72) u120 120),Z6940,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,(R (R Z4956 u42 42) u106 106),Z782,Z782⟩,⟨Z1614,(R (R Z5784 u42 42) u106 106),Z1614,Z1614⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7114 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z956,(R Z5140 u84 84),Z956,Z956⟩,⟨(R Z1789 u43 43),Z6732,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2719,(R Z7413 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z461,(R Z4285 u90 90),Z461,Z461⟩,⟨(R u7 Z1137 7),Z5301,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,(R Z6859 u108 108),Z1957,Z1957⟩,⟨(R (R Z3118 u108 108) u123 123),(R (R Z7683 u52 52) u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z631,Z4778,Z631,Z631⟩,⟨(R Z1390 u123 123),Z5534,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),(R Z6990 u52 52),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z811,(R (R Z5017 u42 42) u106 106),Z811,Z811⟩,⟨Z1649,Z6038,Z1649,Z1649⟩,⟨(R u121 Z2550 121),Z7176,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z3978 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1032,(R Z5176 u84 84),Z1032,Z1032⟩,⟨Z1825,Z6753,Z1825,Z1825⟩,⟨(R u126 Z2803 126),(R Z7499 u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4400,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u71 Z1174 71),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z6892,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7747 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u46 Z667 46),Z4808,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5609 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2336,Z7044,Z2336,Z2336⟩,Z3475⟩⟩,⟨⟨⟨Z87,Z3730,Z87,Z87⟩,⟨Z866,(R (R Z5073 u84 84) u90 90),Z866,Z866⟩,⟨(R u65 Z1692 65),(R Z6342 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z7247,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z331 71),Z4116,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1074,(R (R Z5225 u42 42) u106 106),Z1074,Z1074⟩,⟨(R Z1866 u108 108),Z6794,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2865 127),(R (R Z7562 u52 52) u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z550,(R (R Z4564 u42 42) u106 106),Z550,Z550⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R Z5433 u42 42) u106 106),(R (R Z1232 u72 72) u120 120),(R (R Z1232 u72 72) u120 120)⟩,⟨Z2024,Z6919,Z2024,Z2024⟩,Z3326⟩,⟨⟨(R Z704 u110 110),(R (R Z4864 u42 42) u106 106),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1541 126),(R (R Z5665 u42 42) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u63 63),Z7070,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z749 71),Z4925,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1586 127),(R (R Z5763 u42 42) u106 106),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2461,Z7095,Z2461,Z2461⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3823,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z915 u90 90),(R Z5120 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1754,Z6678,Z1754,Z1754⟩,⟨(R Z2664 u123 123),(R Z7322 u28 28),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4216 u42 42) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1118,(R (R Z5270 u42 42) u106 106),Z1118,Z1118⟩,⟨Z1923,Z6834,Z1923,Z1923⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7605,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4751 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1363 u28 28),Z5486,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6948,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z788,(R (R Z4969 u42 42) u106 106),Z788,Z788⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5833,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7124 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z269,Z3862,Z269,Z269⟩,⟨(R Z966 u84 84),(R (R (R Z5150 u42 42) u84 84) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1794,Z6736,Z1794,Z1794⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7442 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z467,(R Z4292 u90 90),Z467,Z467⟩,⟨(R u7 Z1145 7),(R Z5321 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1966,(R Z6867 u52 52),Z1966,Z1966⟩,⟨(R u126 Z3201 126),(R (R Z7693 u28 28) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z646,(R Z4788 u90 90),Z646,Z646⟩,⟨Z1426,(R (R Z5546 u42 42) u106 106),Z1426,Z1426⟩,⟨Z2262,(R (R Z6997 u28 28) u108 108),Z2262,Z2262⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3668,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z825 1),(R (R Z5057 u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1653,Z6106,Z1653,Z1653⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7203,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),Z3996,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1049,(R (R (R Z5198 u42 42) u90 90) u106 106),Z1049,Z1049⟩,⟨Z1833,(R Z6762 u52 52),Z1833,Z1833⟩,⟨(R u126 Z2816 126),(R Z7510 u52 52),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4440,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u56 Z1189 56),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u7 Z1996 7),Z6896,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7766 u28 28) u52 52),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z681,Z4832,Z681,Z681⟩,⟨Z1484,(R (R Z5613 u42 42) u106 106),Z1484,Z1484⟩,⟨(R (R Z2345 u110 110) u125 125),Z7055,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3754,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),Z876,Z876⟩,⟨(R u65 Z1700 65),Z6370,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z7283 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z336 7),(R Z4136 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,(R (R Z5237 u42 42) u106 106),Z1079,Z1079⟩,⟨Z1879,Z6799,Z1879,Z1879⟩,⟨(R Z2874 u120 120),Z7580,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z557,(R (R Z4584 u42 42) u106 106),Z557,Z557⟩,⟨(R u57 Z1239 57),(R (R Z5444 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2042 56),Z6923,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3335⟩,⟨⟨(R u7 Z713 7),Z4884,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R (R Z5670 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2429,Z7074,Z2429,Z2429⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z770,(R Z4937 u90 90),Z770,Z770⟩,⟨Z1591,(R (R Z5769 u42 42) u106 106),Z1591,Z1591⟩,⟨(R u46 Z2469 46),Z7099,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3827,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z926,(R Z5125 u84 84),Z926,Z926⟩,⟨Z1761,Z6713,Z1761,Z1761⟩,⟨Z2700,(R Z7341 u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z428 65),Z4231,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1124,(R (R Z5275 u42 42) u106 106),Z1124,Z1124⟩,⟨Z1931,(R Z6841 u28 28),Z1931,Z1931⟩,⟨(R u57 Z3022 57),(R Z7621 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4755 u84 84),Z599,Z599⟩,⟨Z1370,(R (R Z5511 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u107 Z2226 107),Z6959,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,Z4985,Z797,Z797⟩,⟨Z1637,Z5970,Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z7143 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z3868,Z291,Z291⟩,⟨Z971,(R (R (R Z5155 u42 42) u84 84) u106 106),Z971,Z971⟩,⟨(R u107 Z1805 107),Z6740,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2757,(R Z7479 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4338,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u71 Z1158 71),(R Z5341 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u110 110),Z6884,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z3208 126),(R Z7703 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z651,(R Z4797 u90 90),Z651,Z651⟩,⟨(R (R Z1441 u84 84) u90 90),Z5566,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2268 u42 42),(R Z7027 u108 108),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R Z5061 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1657,(R Z6226 u52 52),Z1657,Z1657⟩,⟨Z2590,(R Z7223 u108 108),Z2590,Z2590⟩⟩,⟨⟨(R u7 Z317 7),Z4064,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1056,(R Z5203 u90 90),Z1056,Z1056⟩,⟨Z1848,Z6767,Z1848,Z1848⟩,⟨(R u56 Z2826 56),Z7515,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z531,(R (R Z4516 u42 42) u106 106),Z531,Z531⟩,⟨(R u56 Z1197 56),(R (R (R Z5380 u42 42) u90 90) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2012 71),Z6900,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3306 126),(R Z7808 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z689,Z4845,Z689,Z689⟩,⟨(R Z1495 u125 125),Z5630,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z7059,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z880,(R (R Z5086 u84 84) u90 90),Z880,Z880⟩,⟨Z1712,(R Z6410 u28 28),Z1712,Z1712⟩,⟨Z2640,Z7294,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4151 u42 42) u84 84) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5245,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1897,(R Z6808 u28 28),Z1897,Z1897⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7586 u52 52),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z572 u28 28),Z4688,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 Z1274 121),Z5456,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,(R Z6928 u108 108),Z2052,Z2052⟩,Z3351⟩,⟨⟨(R u7 Z720 7),(R (R Z4905 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1558,Z5689,Z1558,Z1558⟩,⟨(R u107 Z2434 107),(R Z7078 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z777,(R Z4945 u90 90),Z777,Z777⟩,⟨(R u127 Z1597 127),(R (R Z5775 u42 42) u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2490,(R Z7103 u108 108),Z2490,Z2490⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3832,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z941,(R Z5131 u84 84),Z941,Z941⟩,⟨Z1765,Z6718,Z1765,Z1765⟩,⟨(R (R Z2715 u84 84) u120 120),Z7399,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z440,(R Z4268 u90 90),Z440,Z440⟩,⟨Z1128,Z5288,Z1128,Z1128⟩,⟨(R u46 Z1939 46),(R Z6852 u108 108),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7639 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R Z4762 u84 84),Z621,Z621⟩,⟨Z1379,Z5524,Z1379,Z1379⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6978 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z806 u72 72),(R (R Z5013 u42 42) u106 106),(R Z806 u72 72),(R Z806 u72 72)⟩,⟨Z1642,Z5994,Z1642,Z1642⟩,⟨(R u121 Z2542 121),(R Z7163 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z295 u72 72),(R Z3903 u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5168 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1819,(R Z6746 u52 52),Z1819,Z1819⟩,⟨(R Z2767 u125 125),Z7490,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z493,Z4344,Z493,Z493⟩,⟨(R u71 Z1167 71),(R Z5347 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),Z6888,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z3247 127),(R Z7714 u108 108),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u46 Z656 46),(R (R Z4803 u42 42) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5594,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u46 Z2304 46),Z7039,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),(R Z5066 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),(R Z6310 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2599,Z7240,Z2599,Z2599⟩⟩,⟨⟨(R u71 Z327 71),Z4092,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1067,Z5214,Z1067,Z1067⟩,⟨Z1856,Z6780,Z1856,Z1856⟩,⟨(R Z2851 u63 63),(R Z7522 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z540,(R (R Z4560 u42 42) u106 106),Z540,Z540⟩,⟨Z1203,(R Z5406 u90 90),Z1203,Z1203⟩,⟨(R u71 Z2019 71),Z6905,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R Z7825 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4860 u42 42) u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1499 u125 125),Z5656,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7064 u108 108),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3510⟩⟩,⟨⟨⟨Z160,Z3784,Z160,Z160⟩,⟨Z885,(R Z5096 u84 84),Z885,Z885⟩,⟨(R Z1736 u42 42),(R Z6534 u28 28),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2646,Z7299,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z344 7),(R Z4168 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,Z5251,Z1105,Z1105⟩,⟨Z1903,(R Z6814 u108 108),Z1903,Z1903⟩,⟨(R u57 Z2946 57),(R Z7590 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z577,(R Z4735 u90 90),Z577,Z577⟩,⟨(R u121 Z1280 121),(R (R Z5466 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,(R Z6936 u28 28),Z2067,Z2067⟩,Z3357⟩,⟨⟨(R u71 Z733 71),(R Z4909 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u63 63),(R (R Z5712 u42 42) u106 106),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7084,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z745 71),(R Z4921 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,Z5736,Z1582,Z1582⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7090,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨Z165,Z3805,Z165,Z165⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5115 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1744,(R (R Z6562 u28 28) u52 52),Z1744,Z1744⟩,⟨(R Z2660 u123 123),Z7308,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u1 Z398 1),Z4200,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1114,Z5262,Z1114,Z1114⟩,⟨Z1920,Z6830,Z1920,Z1920⟩,⟨(R u121 Z2961 121),(R (R Z7595 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z586,Z4745,Z586,Z586⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5481,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2082 u72 72) u120 120),Z6941,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z783,Z4958,Z783,Z783⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5821,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),Z7120,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨Z958,(R Z5141 u84 84),Z958,Z958⟩,⟨(R Z1790 u43 43),Z6733,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2735,(R Z7421 u52 52),Z2735,Z2735⟩⟩,⟨⟨(R Z462 u42 42),(R Z4288 u90 90),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1139 7),(R Z5314 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1960,(R Z6861 u52 52),Z1960,Z1960⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7689 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z632,Z4782,Z632,Z632⟩,⟨(R Z1391 u123 123),(R (R Z5543 u42 42) u106 106),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2259,(R Z6992 u28 28),Z2259,Z2259⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),(R (R Z5019 u42 42) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1650,Z6046,Z1650,Z1650⟩,⟨(R u121 Z2551 121),(R Z7178 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3979 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1044,(R Z5181 u84 84),Z1044,Z1044⟩,⟨Z1827,(R Z6754 u28 28),Z1827,Z1827⟩,⟨(R u126 Z2806 126),Z7503,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R Z518 u43 43),Z4408,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u71 Z1175 71),(R Z5367 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z6893,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7759 u28 28) u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4816 u42 42) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5610 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2339,(R Z7049 u108 108),Z2339,Z2339⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3732,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z869,(R (R Z5074 u84 84) u90 90),Z869,Z869⟩,⟨(R u65 Z1694 65),Z6354,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R (R Z7253 u28 28) u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z332 71),(R Z4124 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1075,Z5227,Z1075,Z1075⟩,⟨(R Z1868 u108 108),Z6795,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u127 Z2866 127),(R Z7568 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z551,(R (R Z4568 u42 42) u106 106),Z551,Z551⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),Z5435,(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z2030,Z6920,Z2030,Z2030⟩,Z3327⟩,⟨⟨Z705,(R (R Z4866 u42 42) u106 106),Z705,Z705⟩,⟨(R u126 Z1542 126),(R (R Z5666 u42 42) u106 106),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2426 u43 43) u63 63),Z7071,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z751 71),(R (R Z4927 u42 42) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1588 127),(R (R Z5764 u42 42) u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2463,Z7096,Z2463,Z2463⟩⟩,⟨⟨(R Z189 u72 72),Z3824,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5121 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1757,(R Z6682 u52 52),Z1757,Z1757⟩,⟨(R Z2665 u123 123),(R Z7330 u52 52),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z422 65),Z4224,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1119,(R (R Z5271 u42 42) u106 106),Z1119,Z1119⟩,⟨Z1924,(R Z6835 u108 108),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7607,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4752 u84 84) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1364 u28 28),Z5489,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6950,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z790,Z4971,Z790,Z790⟩,⟨Z1633,Z5848,Z1633,Z1633⟩,⟨(R u57 Z2512 57),(R Z7126 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z270,Z3863,Z270,Z270⟩,⟨(R Z967 u84 84),(R (R (R Z5151 u42 42) u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u107 Z1796 107),Z6737,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2748,(R (R Z7449 u28 28) u108 108),Z2748,Z2748⟩⟩,⟨⟨Z477,(R Z4308 u90 90),Z477,Z477⟩,⟨(R u7 Z1146 7),(R Z5328 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1969,(R Z6874 u108 108),Z1969,Z1969⟩,⟨(R u126 Z3203 126),(R Z7694 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z647,(R (R (R Z4789 u42 42) u90 90) u106 106),Z647,Z647⟩,⟨Z1427,(R (R Z5547 u42 42) u106 106),Z1427,Z1427⟩,⟨(R (R Z2264 u42 42) u43 43),(R Z7000 u28 28),(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z5058 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1654,Z6174,Z1654,Z1654⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7204,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4012 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1051,(R Z5200 u90 90),Z1051,Z1051⟩,⟨Z1836,Z6764,Z1836,Z1836⟩,⟨(R u126 Z2818 126),(R Z7512 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z525,Z4464,Z525,Z525⟩,⟨(R u56 Z1191 56),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1997 7),(R Z6897 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7798,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z683,Z4838,Z683,Z683⟩,⟨Z1485,(R (R Z5615 u42 42) u106 106),Z1485,Z1485⟩,⟨(R (R Z2346 u110 110) u125 125),Z7056,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3756,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z877,(R (R Z5080 u84 84) u90 90),Z877,Z877⟩,⟨(R u65 Z1701 65),Z6374,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2634 u52 52),(R (R Z7288 u52 52) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4140 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z5239,Z1082,Z1082⟩,⟨Z1893,(R Z6802 u108 108),Z1893,Z1893⟩,⟨(R u56 Z2888 56),Z7581,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z559,Z4628,Z559,Z559⟩,⟨(R u57 Z1242 57),Z5446,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2044 56),Z6924,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3337⟩,⟨⟨(R u7 Z714 7),Z4889,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1554,Z5682,Z1554,Z1554⟩,⟨(R u127 Z2430 127),Z7075,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,(R Z4939 u90 90),Z771,Z771⟩,⟨(R u127 Z1592 127),(R (R Z5770 u42 42) u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2472,Z7100,Z2472,Z2472⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3828,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z935,(R Z5127 u84 84),Z935,Z935⟩,⟨(R Z1762 u106 106),Z6715,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2706,(R Z7351 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z430 65),Z4248,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1125,Z5285,Z1125,Z1125⟩,⟨(R u46 Z1933 46),(R (R Z6844 u28 28) u108 108),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3033 57),(R Z7623 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,(R Z4757 u84 84),Z609,Z609⟩,⟨Z1372,Z5513,Z1372,Z1372⟩,⟨(R u107 Z2228 107),(R Z6961 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z800,(R (R Z4992 u42 42) u106 106),Z800,Z800⟩,⟨Z1638,Z5974,Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z7146,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z973,(R Z5165 u84 84),Z973,Z973⟩,⟨(R u107 Z1808 107),Z6742,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2758,(R Z7481 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4340,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u71 Z1161 71),(R (R (R Z5342 u42 42) u90 90) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1975 u110 110),Z6885,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z7705,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨Z652,Z4800,Z652,Z652⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5588 u42 42) u106 106),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2295,(R (R Z7032 u52 52) u108 108),Z2295,Z2295⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R Z5062 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1658,Z6234,Z1658,Z1658⟩,⟨Z2592,(R Z7225 u52 52),Z2592,Z2592⟩⟩,⟨⟨(R u71 Z324 71),Z4068,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1058,(R Z5206 u90 90),Z1058,Z1058⟩,⟨Z1850,Z6768,Z1850,Z1850⟩,⟨(R u56 Z2828 56),Z7517,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u107 Z532 107),Z4524,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u56 Z1200 56),(R Z5397 u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2013 71),Z6901,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,(R Z7810 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z690,(R (R Z4849 u42 42) u106 106),Z690,Z690⟩,⟨(R Z1496 u125 125),Z5632,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z7060,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3505⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨Z881,(R Z5089 u84 84),Z881,Z881⟩,⟨Z1724,(R Z6442 u52 52),Z1724,Z1724⟩,⟨Z2642,Z7295,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4152 u42 42) u84 84) u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5247,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1899,Z6810,Z1899,Z1899⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7587,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z573,Z4716,Z573,Z573⟩,⟨(R u121 Z1276 121),Z5457,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2057,Z6932,Z2057,Z2057⟩,Z3352⟩,⟨⟨(R u7 Z722 7),(R Z4906 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1559,(R (R Z5709 u42 42) u106 106),Z1559,Z1559⟩,⟨(R u127 Z2435 127),(R Z7080 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z778,(R Z4946 u90 90),Z778,Z778⟩,⟨(R u127 Z1598 127),(R (R Z5777 u42 42) u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2500,Z7104,Z2500,Z2500⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3833,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z942,(R Z5134 u84 84),Z942,Z942⟩,⟨Z1771,Z6719,Z1771,Z1771⟩,⟨(R Z2716 u84 84),Z7400,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z443,(R Z4272 u90 90),Z443,Z443⟩,⟨Z1129,Z5290,Z1129,Z1129⟩,⟨Z1951,(R Z6854 u52 52),Z1951,Z1951⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7641 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z625,(R Z4768 u90 90),Z625,Z625⟩,⟨Z1381,Z5525,Z1381,Z1381⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6980 u52 52),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z808 u72 72),(R (R Z5014 u42 42) u106 106),(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1643,Z5998,Z1643,Z1643⟩,⟨(R u121 Z2544 121),(R (R Z7168 u52 52) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z296 u72 72),Z3973,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5170 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1820,Z6749,Z1820,Z1820⟩,⟨(R Z2769 u125 125),(R Z7491 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z499,Z4364,Z499,Z499⟩,⟨(R u71 Z1169 71),(R Z5350 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),Z6889,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z3257 127),(R Z7723 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z657,Z4805,Z657,Z657⟩,⟨Z1447,(R (R Z5598 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2310,Z7040,Z2310,Z2310⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3726,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),(R Z5067 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1668 1),Z6330,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2602,Z7241,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z328 71),Z4096,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1070,Z5215,Z1070,Z1070⟩,⟨Z1857,Z6782,Z1857,Z1857⟩,⟨(R u127 Z2862 127),(R (R Z7527 u28 28) u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z546,(R (R Z4561 u42 42) u106 106),Z546,Z546⟩,⟨Z1210,(R (R Z5421 u42 42) u106 106),Z1210,Z1210⟩,⟨(R u71 Z2021 71),Z6906,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3322,(R (R Z7828 u52 52) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4861 u42 42) u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1530 126),Z5658,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,(R Z7066 u52 52),Z2401,Z2401⟩,Z3512⟩⟩,⟨⟨⟨Z161,Z3787,Z161,Z161⟩,⟨Z887,(R (R (R Z5105 u42 42) u84 84) u106 106),Z887,Z887⟩,⟨(R Z1737 u42 42),(R Z6538 u28 28),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2649,Z7300,Z2649,Z2649⟩⟩,⟨⟨Z387,(R Z4172 u84 84),Z387,Z387⟩,⟨Z1106,Z5253,Z1106,Z1106⟩,⟨Z1905,(R Z6816 u52 52),Z1905,Z1905⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7591 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z578,Z4736,Z578,Z578⟩,⟨(R Z1282 u90 90),(R (R Z5467 u42 42) u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2078 u72 72),Z6937,(R Z2078 u72 72),(R Z2078 u72 72)⟩,Z3359⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4911 u42 42) u84 84) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u63 63),(R (R Z5713 u42 42) u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u107 Z2440 107),Z7086,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z746 71),Z4922,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1583 127),(R (R Z5761 u42 42) u106 106),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2454,(R Z7091 u108 108),Z2454,Z2454⟩⟩,⟨⟨Z166,Z3806,Z166,Z166⟩,⟨(R Z913 u84 84),(R (R (R Z5117 u42 42) u84 84) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1750,(R Z6594 u52 52),Z1750,Z1750⟩,⟨(R Z2661 u123 123),Z7309,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z415 65),Z4208,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1115,Z5263,Z1115,Z1115⟩,⟨Z1921,Z6831,Z1921,Z1921⟩,⟨(R u121 Z2962 121),(R Z7596 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z589,Z4746,Z589,Z589⟩,⟨Z1341,Z5482,Z1341,Z1341⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z6942 u108 108),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z785,Z4959,Z785,Z785⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5826,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7121,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨Z267,Z3860,Z267,Z267⟩,⟨Z961,(R Z5142 u84 84),Z961,Z961⟩,⟨(R Z1791 u43 43),Z6734,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7423,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4289 u90 90),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u7 Z1141 7),(R (R (R Z5317 u42 42) u90 90) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1962,Z6864,Z1962,Z1962⟩,⟨(R Z3123 u108 108),(R Z7690 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z635,(R Z4784 u90 90),Z635,Z635⟩,⟨(R Z1392 u123 123),(R (R Z5544 u42 42) u106 106),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2260,(R Z6993 u28 28),Z2260,Z2260⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z5034,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1651,(R Z6062 u28 28),Z1651,Z1651⟩,⟨Z2556,(R Z7192 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z306 7),Z3989,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1046,(R Z5193 u90 90),Z1046,Z1046⟩,⟨Z1829,Z6755,Z1829,Z1829⟩,⟨(R u126 Z2807 126),Z7505,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4416,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1182,(R Z5368 u90 90),Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z6894,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7761 u28 28) u52 52),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z679,Z4821,Z679,Z679⟩,⟨Z1476,(R (R Z5611 u42 42) u106 106),Z1476,Z1476⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7051 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,(R (R Z5075 u84 84) u90 90),Z873,Z873⟩,⟨(R u65 Z1695 65),Z6358,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2612,(R Z7254 u28 28),Z2612,Z2612⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4128 u84 84) u90 90),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1076,Z5231,Z1076,Z1076⟩,⟨(R Z1869 u108 108),(R Z6796 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u127 Z2868 127),(R Z7578 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z553,(R (R Z4572 u42 42) u106 106),Z553,Z553⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z5436,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u56 Z2036 56),Z6921,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3328⟩,⟨⟨(R u7 Z707 7),Z4878,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),(R (R Z5667 u42 42) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7072 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,Z4931,Z758,Z758⟩,⟨(R u127 Z1589 127),(R (R Z5766 u42 42) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u46 Z2465 46),(R Z7097 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3825,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z917,(R Z5122 u84 84),Z917,Z917⟩,⟨(R Z1759 u106 106),(R Z6690 u108 108),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2694,Z7332,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),Z4228,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1121,(R (R Z5272 u42 42) u106 106),Z1121,Z1121⟩,⟨Z1925,(R Z6837 u52 52),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7608 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4753 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1365 u28 28),Z5494,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2126 121),(R Z6955 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z791,Z4979,Z791,Z791⟩,⟨Z1634,Z5962,Z1634,Z1634⟩,⟨(R u57 Z2515 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z272,Z3864,Z272,Z272⟩,⟨(R Z968 u84 84),(R (R (R Z5152 u42 42) u84 84) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1797,(R Z6738 u28 28),Z1797,Z1797⟩,⟨Z2752,(R (R Z7451 u28 28) u52 52),Z2752,Z2752⟩⟩,⟨⟨(R Z487 u90 90),Z4316,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u7 Z1148 7),(R (R (R Z5330 u42 42) u90 90) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1971 u110 110),(R Z6876 u52 52),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3204 126),(R (R Z7695 u28 28) u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z649,(R Z4792 u90 90),Z649,Z649⟩,⟨Z1430,(R (R Z5549 u42 42) u106 106),Z1430,Z1430⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z7007 u52 52),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R Z5059 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1655,Z6178,Z1655,Z1655⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7216,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4052 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1053,(R Z5201 u90 90),Z1053,Z1053⟩,⟨Z1845,Z6765,Z1845,Z1845⟩,⟨(R Z2821 u120 120),Z7513,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z4473 u42 42) u106 106),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1193,(R (R (R Z5377 u42 42) u90 90) u106 106),Z1193,Z1193⟩,⟨(R u71 Z2007 71),Z6898,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3302 126),(R Z7799 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z684,(R (R Z4839 u42 42) u106 106),Z684,Z684⟩,⟨Z1487,Z5625,Z1487,Z1487⟩,⟨(R Z2347 u125 125),Z7057,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3757,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z878,(R (R Z5081 u84 84) u90 90),Z878,Z878⟩,⟨(R u65 Z1703 65),Z6382,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2635 u52 52),(R Z7290 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4144 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,Z5241,Z1088,Z1088⟩,⟨Z1894,(R Z6804 u52 52),Z1894,Z1894⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7583,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z561,Z4636,Z561,Z561⟩,⟨(R u57 Z1245 57),Z5447,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u56 Z2047 56),Z6925,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3339⟩,⟨⟨(R u7 Z716 7),Z4892,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1555,Z5683,Z1555,Z1555⟩,⟨(R u107 Z2432 107),Z7076,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3606,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z774,(R Z4940 u90 90),Z774,Z774⟩,⟨(R u127 Z1594 127),(R (R Z5772 u42 42) u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2488,Z7101,Z2488,Z2488⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3829,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z938,(R (R (R Z5128 u42 42) u84 84) u106 106),Z938,Z938⟩,⟨(R Z1763 u106 106),Z6716,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2713 u120 120),(R Z7359 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4260 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1126,Z5286,Z1126,Z1126⟩,⟨(R u46 Z1935 46),(R (R Z6846 u28 28) u52 52),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3071,(R (R Z7628 u52 52) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z615,(R (R (R Z4758 u42 42) u84 84) u106 106),Z615,Z615⟩,⟨Z1373,Z5521,Z1373,Z1373⟩,⟨(R u107 Z2230 107),(R Z6969 u52 52),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z803,(R (R Z5002 u42 42) u106 106),Z803,Z803⟩,⟨Z1640,Z5982,Z1640,Z1640⟩,⟨(R u121 Z2538 121),Z7147,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨Z976,(R Z5166 u84 84),Z976,Z976⟩,⟨Z1814,Z6743,Z1814,Z1814⟩,⟨Z2761,(R (R Z7484 u52 52) u108 108),Z2761,Z2761⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4341,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u71 Z1163 71),(R Z5345 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1976 u110 110),Z6886,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u127 Z3245 127),Z7707,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z653,Z4801,Z653,Z653⟩,⟨(R (R Z1444 u84 84) u90 90),Z5590,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u46 Z2300 46),Z7037,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5063 u42 42) u84 84) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z6254 u28 28),Z1659,Z1659⟩,⟨Z2596,Z7227,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z325 71),Z4080,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1060,Z5209,Z1060,Z1060⟩,⟨Z1851,(R Z6777 u52 52),Z1851,Z1851⟩,⟨(R u56 Z2829 56),(R Z7518 u108 108),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u107 Z535 107),Z4540,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u56 Z1201 56),(R Z5398 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u71 Z2016 71),Z6902,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R (R Z7813 u52 52) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z692,Z4852,Z692,Z692⟩,⟨(R Z1497 u125 125),(R (R Z5653 u42 42) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z7061,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3506⟩⟩,⟨⟨⟨Z153,Z3780,Z153,Z153⟩,⟨Z882,(R (R (R Z5092 u42 42) u84 84) u106 106),Z882,Z882⟩,⟨(R Z1734 u42 42),(R Z6494 u28 28),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2643,(R Z7297 u28 28),Z2643,Z2643⟩⟩,⟨⟨(R u7 Z342 7),(R Z4160 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5248 u42 42) u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1900,Z6811,Z1900,Z1900⟩,⟨(R u57 Z2939 57),(R Z7588 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z574,(R Z4733 u84 84),Z574,Z574⟩,⟨(R u121 Z1277 121),Z5458,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2058,Z6933,Z2058,Z2058⟩,Z3353⟩,⟨⟨(R u7 Z723 7),(R Z4907 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,(R (R Z5710 u42 42) u106 106),Z1574,Z1574⟩,⟨(R u127 Z2437 127),Z7082,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z779,Z4952,Z779,Z779⟩,⟨Z1600,(R (R Z5779 u42 42) u106 106),Z1600,Z1600⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7105 u52 52),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3835,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z943,(R Z5136 u84 84),Z943,Z943⟩,⟨(R Z1787 u43 43),Z6720,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7407 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z446,(R (R (R Z4276 u42 42) u90 90) u106 106),Z446,Z446⟩,⟨(R u7 Z1132 7),Z5292,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1953,Z6856,Z1953,Z1953⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7643 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z628,Z4769,Z628,Z628⟩,⟨Z1384,Z5528,Z1384,Z1384⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6982 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z809 u72 72),(R (R Z5015 u42 42) u106 106),(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1644,(R Z6022 u52 52),Z1644,Z1644⟩,⟨(R u121 Z2547 121),Z7173,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z297 u72 72),Z3975,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5172 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1822,Z6750,Z1822,Z1822⟩,⟨(R Z2770 u125 125),Z7494,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z514,Z4380,Z514,Z514⟩,⟨(R u71 Z1171 71),(R Z5352 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),Z6890,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7726,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z663,Z4806,Z663,Z663⟩,⟨Z1461,Z5600,Z1461,Z1461⟩,⟨Z2332,Z7042,Z2332,Z2332⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3727,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,(R Z5069 u84 84),Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z6334 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2607,(R Z7244 u108 108),Z2607,Z2607⟩⟩,⟨⟨(R u71 Z329 71),Z4100,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,Z5216,Z1072,Z1072⟩,⟨Z1860,(R Z6783 u28 28),Z1860,Z1860⟩,⟨Z2863,(R (R Z7529 u28 28) u52 52),Z2863,Z2863⟩⟩,⟨⟨Z547,(R (R Z4562 u42 42) u106 106),Z547,Z547⟩,⟨(R (R Z1229 u72 72) u84 84),Z5423,(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u71 Z2022 71),(R Z6915 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3323,(R (R Z7838 u52 52) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4862 u42 42) u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1535 126),Z5659,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2422 u43 43) u63 63),Z7068,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3515⟩⟩,⟨⟨⟨Z162,Z3789,Z162,Z162⟩,⟨Z897,(R Z5107 u84 84),Z897,Z897⟩,⟨(R Z1738 u42 42),(R Z6542 u28 28),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2651,Z7302,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z389 1),(R Z4176 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,Z5254,Z1108,Z1108⟩,⟨Z1911,Z6818,Z1911,Z1911⟩,⟨(R u121 Z2951 121),(R Z7592 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z580,Z4739,Z580,Z580⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5468 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2079 u72 72) u120 120),Z6938,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,Z3372⟩,⟨⟨(R u71 Z739 71),(R Z4913 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),(R (R Z5715 u42 42) u106 106),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2441 127),Z7087,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37694 ok37694)
