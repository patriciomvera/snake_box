import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s35360 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 8191210140627843104918) (lf 900803493189976088) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926090784102505085681668) (lf 1035930175722225722) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8634112179769926238370) (lf 7453151213295266594824) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288670247) (lf 100059182432296) (lf 3288670247) (lf 3288670247)) (node (lf 129206375243971) (lf 8265060189303468556360) (lf 129206375243971) (lf 129206375243971)) (node (lf 7315497005) (lf 693631314334793740) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715081) (lf 116557292929076) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1117019159478976552) (lf 7449468967) (lf 7449468967)) (node (lf 12470404363979179180050) (lf 8634103170363527299168) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2007253) (lf 7305631313796454940698) (lf 2007253) (lf 2007253))) (node (node (lf 18143619751945) (lf 1026930672914726923) (lf 18143619751945) (lf 18143619751945)) (node (lf 16644513944) (lf 1026930672914726964) (lf 16644513944) (lf 16644513944)) (node (lf 999920078253867162) (lf 1103472079396962336) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244315) (lf 891817185730150462) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 1116976278525083672) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182341) (lf 8265096210403906191418) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155211) (lf 954846693215076376) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 1035927976698888232) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124504285601103884) (lf 8412724213885960978504) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13503516619794991923246) (lf 855785093665898508) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 954863185621057590) (lf 10403111059) (lf 10403111059)) (node (lf 11215841098488869093392) (lf 8265042159511796252716) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632900) (lf 1103475376321282056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007277) (lf 828752502127362080) (lf 2007277) (lf 2007277))) (node (node (lf 6789122479188201341064) (lf 981901276328181844) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855787295844221082) (lf 1117015860944044084) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853205) (lf 1103492970386636836) (lf 14832853205) (lf 14832853205)) (lf 3260711))) (node (node (node (lf 1409392645) (lf 3490145) (lf 1409392645) (lf 1409392645)) (node (lf 29139809902627) (lf 7822320290746845429784) (lf 29139809902627) (lf 29139809902627)) (node (lf 127007486189767) (lf 918844280247222336) (lf 127007486189767) (lf 127007486189767)) (node (lf 6912811049) (lf 7305703361494888349704) (lf 6912811049) (lf 6912811049))) (node (node (lf 385041) (lf 109960223064104) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 136347495432232) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989319) (lf 8634058123372137234508) (lf 6375989319) (lf 6375989319)) (node (lf 16040943823) (lf 6051252713483388846100) (lf 16040943823) (lf 16040943823))) (node (node (lf 117108257235091) (lf 1026922978950807610) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 9150620983040286703660) (lf 12550824083) (lf 12550824083)) (node (lf 14899888278) (lf 1103475376589717516) (lf 14899888278) (lf 14899888278)) (node (lf 3260675) (lf 828753601907441700) (lf 3260675) (lf 3260675))) (node (node (lf 981886983751221386) (lf 1035947767908483083) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819325111) (lf 1008906378532094006) (lf 12819325111) (lf 12819325111)) (node (lf 15101321375) (lf 134701583630378) (lf 15101321375) (lf 15101321375)) (lf 3375413))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 8486511163792654336024) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286921) (lf 1035944469373550656) (lf 5973286921) (lf 5973286921)) (node (lf 109412288176132714901618730) (lf 6493920523659648335884) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695879) (lf 136348502523944) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 1008922871206674472) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101190345) (lf 9150593983432754987092) (lf 15101190345) (lf 15101190345)) (node (lf 679987) (lf 999880487445659668) (lf 679987) (lf 679987))) (node (node (lf 100615582834835) (lf 123151745286151) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957911) (lf 1026922976333217844) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987383320) (lf 1103486372243030036) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211535) (lf 891803991590617126) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 1053967666459263076) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 8265123229802647207990) (lf 13356277955) (lf 13356277955)) (node (lf 15101321377) (lf 1103512764146368586) (lf 15101321377) (lf 15101321377)) (lf 3277119)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 6509830175) (lf 1035911484024356888) (lf 6509830175) (lf 6509830175)) (node (lf 125907571876035) (lf 7822320309438543102010) (lf 125907571876035) (lf 125907571876035)) (node (lf 6778560549) (lf 7010438362724686807048) (lf 6778560549) (lf 6778560549))) (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751766537) (lf 112155286732840) (lf 2751766537) (lf 2751766537)) (node (lf 8634004080183119200394) (lf 9150503904843137646664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726093) (lf 7010483400919983849484) (lf 15906726093) (lf 15906726093))) (node (node (lf 1319057) (lf 123154631229492) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 1008900880973856812) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 9150621013826612281444) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 828753601236353050) (lf 2039929) (lf 2039929))) (node (node (lf 10330573015638421454868) (lf 1117002667811340360) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11585104751532957909034) (lf 1008918473160097844) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 101165808181280) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 909835982286176326) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3391835) (lf 1204363) (lf 1204363)) (node (lf 2885984291) (lf 837753097870065688) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 9150539925943575281722) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 6494001586253917896712) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 1026904287253135384) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 954865381221548072) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980237) (lf 8486529204579442917448) (lf 13758980237) (lf 13758980237)) (node (lf 16040943847) (lf 7305793435686459179020) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161240211) (lf 1026920779927552054) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 9150485875051465343020) (lf 11879686289) (lf 11879686289)) (node (lf 117112149942421) (lf 891787500862357512) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941693) (lf 7305676353091263610912) (lf 1941693) (lf 1941693))) (node (node (lf 828750302635278472) (lf 1026937272333533268) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107373) (lf 1053968763756265524) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 1103475378334548006) (lf 14832804045) (lf 14832804045)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3424613) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 8633977029991542095896) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503843527) (lf 1026930672914726976) (lf 15503843527) (lf 15503843527)) (node (lf 8120770601) (lf 7305766411889671651336) (lf 8120770601) (lf 8120770601))) (node (node (lf 647215) (lf 116557292929064) (lf 647215) (lf 647215)) (node (lf 11068532859376786292772) (lf 1008916274136809512) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695943) (lf 8486529206778466173004) (lf 1695943) (lf 1695943)) (node (lf 1941681) (lf 7010483405318030360596) (lf 1941681) (lf 1941681))) (node (node (lf 116558434312338) (lf 1053944576446644282) (lf 116558434312338) (lf 116558434312338)) (node (lf 11363716796102272647188) (lf 900819985864507444) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332287332425) (lf 1103492968776024076) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 7453277329477995986980) (lf 3514795) (lf 3514795))) (node (node (lf 6241394715) (lf 1117012563684425818) (lf 6241394715) (lf 6241394715)) (node (lf 12819292319) (lf 8043681236124437119030) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 134703329247300) (lf 14967070879) (lf 14967070879)) (lf 3506485))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 9150620972045170425880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490495625) (lf 1026940568519524416) (lf 13490495625) (lf 13490495625)) (node (lf 129207851638955) (lf 7305577262904345001996) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7600842271574581133446) (lf 954857688331354156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8707709976289488486540) (lf 1117009263874179112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758963857) (lf 8634112170965712289876) (lf 13758963857) (lf 13758963857)) (node (lf 2007219) (lf 7305631311597431685142) (lf 2007219) (lf 2007219))) (node (node (lf 12282175639) (lf 126450682822667) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841239) (lf 109955995140148) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 1103503964429336596) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 882798991359115306) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 1053968763756265483) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 8486511180285328752694) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 5903588682303826657288) (lf 6913040483) (lf 6913040483)) (lf 3408193)))) (node (node (node (node (lf 548883) (lf 3490125) (lf 548883) (lf 548883)) (node (lf 6510092321) (lf 8264916047727113371672) (lf 6510092321) (lf 6510092321)) (node (lf 117111747322053) (lf 8486403096093294919738) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099008066820260036) (lf 828747002958528520) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 900799099506311300) (lf 102263909990407) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831894059) (lf 125351036878888) (lf 58827831894059) (lf 58827831894059)) (node (lf 1679437) (lf 8486457146985404858440) (lf 1679437) (lf 1679437)) (node (lf 1941677) (lf 828752500785184780) (lf 1941677) (lf 1941677))) (node (node (lf 1812111379) (lf 126450682724363) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 9150404810258172526636) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 16712106168) (lf 7305676349792728727578) (lf 16712106168) (lf 16712106168))) (node (node (lf 101715094462613) (lf 1008918476045942860) (lf 101715094462613) (lf 101715094462613)) (node (lf 105016045559979) (lf 1035944469373550644) (lf 105016045559979) (lf 105016045559979)) (node (lf 761947) (lf 1103512761327796256) (lf 761947) (lf 761947)) (lf 3522845))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 8486340027006813945880) (lf 12013838499) (lf 12013838499)) (node (lf 12027628456416746422278) (lf 8412724206189379584058) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 130857387704486) (lf 7453232278088559411208) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 95117487743109) (lf 1116976279800709144) (lf 95117487743109) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 1035930175722176552) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14832738445) (lf 9150620998433449492552) (lf 14832738445) (lf 14832738445)) (node (lf 1958119) (lf 5903651739295679725588) (lf 1958119) (lf 1958119))) (node (node (lf 5704425491) (lf 102263641604154) (lf 5704425491) (lf 5704425491)) (node (lf 3959857203) (lf 9150503889449974857772) (lf 3959857203) (lf 3959857203)) (node (lf 1098995421161226388) (lf 1103512759717183496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1949918) (lf 891813892027105312) (lf 1949918) (lf 1949918))) (node (node (lf 6107389979) (lf 1035944469373550603) (lf 6107389979) (lf 6107389979)) (node (lf 35738356244527) (lf 7379535399074901999670) (lf 35738356244527) (lf 35738356244527)) (node (lf 1576312652513886238) (lf 1103489671985922086) (lf 1576312652513886238) (lf 1576312652513886238)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3359083) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565667) (lf 8043735262827291246616) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528773) (lf 981896874993221696) (lf 4899528773) (lf 4899528773)) (node (lf 59930565173323) (lf 882780299661443080) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1302673) (lf 123154631229480) (lf 1302673) (lf 1302673)) (node (lf 103915728511147) (lf 1117002666804314152) (lf 103915728511147) (lf 103915728511147)) (node (lf 14966972619) (lf 9150639015030982262860) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 8191075026037589147668) (lf 1007735) (lf 1007735))) (node (node (lf 1237015) (lf 109960223064128) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 1035927976698888244) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972287513) (lf 1103464382010146836) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260681) (lf 828759099599880230) (lf 3260681) (lf 3260681))) (node (node (lf 1279072873855795212) (lf 1035951066443415563) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 175926223028256) (lf 9150485880549023481910) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826975) (lf 134702925807678) (lf 1826975) (lf 1826975)) (lf 3424567))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 837764092583575592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 1117015860944044096) (lf 58829979623499) (lf 58829979623499)) (node (lf 1062978719843958954) (lf 8781316788803793485836) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3288473613) (lf 1116987274916986924) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 1117012562409111592) (lf 3288719403) (lf 3288719403)) (node (lf 1843401) (lf 8486511200076538052698) (lf 1843401) (lf 1843401)) (node (lf 134155586912434) (lf 101165136805910) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 6715326495144419672198) (lf 136348770959424) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855785096552530070) (lf 123151745286196) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 104576584825608357357895706) (lf 1103475377260806166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227927) (lf 909831590682116158) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 1117019160754192486) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 9150611981338590085174) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 630578720528236552) (lf 15772459235) (lf 15772459235)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 1138821) (lf 1138821)) (node (lf 88521290481808) (lf 900803493190074392) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907571875973) (lf 8265060181606887161914) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820014244) (lf 828750301493461000) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 106507) (lf 83572212269080) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 837769590141796392) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928551661581) (lf 8412697192288196706376) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 7305658327697637818380) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 136348502523956) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1116987273641459756) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 1103469878763061256) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007725) (lf 101165405241370) (lf 1007725) (lf 1007725))) (node (node (lf 88520954912905) (lf 1035940073810214988) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276699) (lf 1035947767908483124) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 101166076616740) (lf 6241820749) (lf 6241820749)) (lf 3227941))) (node (node (node (lf 872488965) (lf 3277151) (lf 872488965) (lf 872488965)) (node (lf 15235080355) (lf 954846689523925016) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 8486529196882861523002) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6913040457) (lf 7010528434717234380808) (lf 6913040457) (lf 6913040457))) (node (node (lf 7527046280383705464964) (lf 102263641554984) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 116553870213160) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8412670172889455689804) (lf 1695823) (lf 1695823)) (node (lf 1958063) (lf 7010456383720266088468) (lf 1958063) (lf 1958063))) (node (node (lf 3556941829) (lf 954865384644313146) (lf 3556941829) (lf 3556941829)) (node (lf 12550856883) (lf 8412724198492798189612) (lf 12550856883) (lf 12550856883)) (node (lf 14967005335) (lf 1103464381473275916) (lf 14967005335) (lf 14967005335)) (node (lf 3187075) (lf 7305766425083811184672) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 1117009265149542484) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893667069982) (lf 9150422830154240180278) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321435) (lf 1103512761730449446) (lf 15101321435) (lf 15101321435)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 8634031073187070640152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4899528713) (lf 1117004865827602496) (lf 4899528713) (lf 4899528713)) (node (lf 109412288176133265261609034) (lf 5903624713299868942348) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1433739) (lf 126450682626059) (lf 1433739) (lf 1433739)) (node (lf 103915728511141) (lf 1035940071326973992) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 9150566961834990714964) (lf 16040845519) (lf 16040845519)) (node (lf 1007699) (lf 909828289731313684) (lf 1007699) (lf 1007699))) (node (node (lf 10256632912558071889926) (lf 116557292929088) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437512784544503578662) (lf 918836583665713204) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 1103473178103300116) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195149) (lf 909828290939273254) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 1117015862219309152) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 8265096208204882935862) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517664) (lf 134703462678598) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3506491))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 40133852209157) (lf 40133852209157)) (node (lf 26940786663461) (lf 1026915279751708712) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385855918090) (lf 1117019159478976576) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315742797) (lf 828747003226963980) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731940489) (lf 102263909990452) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1035953265466703912) (lf 3154468903) (lf 3154468903)) (node (lf 1008919579920498832) (lf 8634112174264247173210) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 958549) (lf 6125039693076896153626) (lf 958549) (lf 958549))) (node (node (lf 48929945346069) (lf 954873081494143048) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416630936) (lf 918844280247222324) (lf 12416630936) (lf 12416630936)) (node (lf 122610245066955) (lf 1103472078994309146) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408153) (lf 108863999901766) (lf 3408153) (lf 3408153))) (node (node (lf 14966579355) (lf 83566373699608) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 918836583665762362) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 6493920521460625080328) (lf 15504007363) (lf 15504007363)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 1318945) (lf 954846689523728408) (lf 1318945) (lf 1318945)) (node (lf 97926681079912863791333380) (lf 1053944574500143162) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 666607517547266056) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 2751782921) (lf 102258474123304) (lf 2751782921) (lf 2751782921)) (node (lf 129207314784459) (lf 8412634141893413404744) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429720636300764741676) (lf 6125039685380314759180) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11879456905) (lf 116557561364532) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 1117021358502264872) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 9150612004428334268512) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 7453205266386399789082) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233365) (lf 1026930675532202056) (lf 48930482233365) (lf 48930482233365)) (node (lf 1531963) (lf 1035937872303685684) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 1103473178908606496) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3277083) (lf 891820484265033796) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 123156108083344) (lf 7822239225953552613400) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412670172896167502018) (lf 8412670162993851039802) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 6493992579054663139336) (lf 6912794663) (lf 6912794663))) (node (node (lf 1269899) (lf 981868290979348504) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 1116992771199516712) (lf 129204227498147) (lf 129204227498147)) (node (lf 13758980293) (lf 8486511190180933402696) (lf 13758980293) (lf 13758980293)) (node (lf 1648378493627121710) (lf 891813890684928012) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 12013723795) (lf 954863185889493046) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 8412616112101741101100) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974726248130400632852) (lf 1103478674856214536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007261) (lf 7305649331493499338784) (lf 2007261) (lf 2007261))) (node (node (lf 720660063086346376) (lf 1008922873824018516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855787295844155546) (lf 1035953265466703924) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853197) (lf 134701180977188) (lf 14832853197) (lf 14832853197)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 8265042148516679974936) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503794375) (lf 954873077803057216) (lf 15503794375) (lf 15503794375)) (node (lf 8121000009) (lf 101164197281800) (lf 8121000009) (lf 8121000009))) (node (node (lf 647185) (lf 109960491499560) (lf 647185) (lf 647185)) (node (lf 59926672416805) (lf 918844280247222312) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731143) (lf 9150566957436944203852) (lf 7449731143) (lf 7449731143)) (node (lf 16040911023) (lf 6125039689778361270292) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108257235077) (lf 1035930177937129530) (lf 117108257235077) (lf 117108257235077)) (node (lf 837769598262853778) (lf 9150638997438796218412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14094483606) (lf 134702523580428) (lf 14094483606) (lf 14094483606)) (node (lf 3318163) (lf 828755800930730020) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539877081226) (lf 1035947770391609434) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 1026920777310011446) (lf 12819325103) (lf 12819325103)) (node (lf 15101321423) (lf 134702523875376) (lf 15101321423) (lf 15101321423)) (lf 3391797))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 9150593950447406153752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 1053958868151468096) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962059) (lf 828743704692031500) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433759) (lf 136348770959400) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 1026937269984591912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695945) (lf 8486529211176512684116) (lf 1695945) (lf 1695945)) (node (lf 111830139851395718072385586) (lf 7305604289999667413014) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893331) (lf 123154631229504) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091751) (lf 1035930175722176564) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1103489670777962516) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 7453277332776530870314) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 1117018060974129252) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8486484158687564480566) (lf 13624713411) (lf 13624713411)) (node (lf 15101304993) (lf 134706147213400) (lf 15101304993) (lf 15101304993)) (lf 3309887)))) (node (node (node (node (lf 286731) (lf 3293515) (lf 286731) (lf 286731)) (node (lf 4362346521) (lf 1116976278524985368) (lf 4362346521) (lf 4362346521)) (node (lf 117111747289283) (lf 8043681238323460374586) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930162274341) (lf 7305586267904576503816) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 110511187435657) (lf 3506557) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670217) (lf 116553870114856) (lf 3288670217) (lf 3288670217)) (node (lf 8634058124478226456714) (lf 8043735289215570313288) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906726061) (lf 7305631306099873546252) (lf 15906726061) (lf 15906726061))) (node (node (lf 1450129) (lf 125353386082356) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 1026915279751774252) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 9150639028225121796196) (lf 1794259) (lf 1794259)) (node (lf 8121147481) (lf 7305658335394219212826) (lf 8121147481) (lf 8121147481))) (node (node (lf 10330573015638421438472) (lf 1117002668079775816) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11585104751532957909018) (lf 1117004865827602484) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321755) (lf 1103489671583268896) (lf 6510321755) (lf 6510321755)) (node (lf 3440925) (lf 999907975236354118) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3440987) (lf 1335435) (lf 1335435)) (node (lf 2886000675) (lf 7379535382582227583000) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 8265123232001670463546) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 828753600028393480) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5167489029) (lf 1035911486507892760) (lf 5167489029) (lf 5167489029)) (node (lf 6862972516324592599178) (lf 981886979388424232) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 112713566560397) (lf 8634103157169387765832) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958123) (lf 891789697939456012) (lf 1958123) (lf 1958123))) (node (node (lf 7748434236364146507923) (lf 1035927979182309430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 8412634126500250615852) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330671253) (lf 1103490769484300296) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 7305703374689027883040) (lf 1810621) (lf 1810621))) (node (node (lf 828750302635262088) (lf 1026937269984591883) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12685099180) (lf 1117019159478976564) (lf 12685099180) (lf 12685099180)) (node (lf 1008927827197329612) (lf 101166210785318) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3244331))) (node (node (node (lf 4630814725) (lf 3457381) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 9150485864056349065240) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486430125394151096454) (lf 1035937872303685696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1621351947657871400) (lf 7453340364479616499720) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 81605370723245044590002182) (lf 116557561364520) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11068532857727317475340) (lf 1026930672914726952) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1827023) (lf 8634103159368411021388) (lf 1827023) (lf 1827023)) (node (lf 15973843120) (lf 7305631310497920057364) (lf 15973843120) (lf 15973843120))) (node (node (lf 954846693886673028) (lf 1053944576715079738) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1387172460461588500) (lf 981884780365135924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 66526963769429) (lf 134699570364428) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178761) (lf 891802892078989348) (lf 3178761) (lf 3178761))) (node (node (lf 1812111373) (lf 1026943869403299936) (lf 1812111373) (lf 1812111373)) (node (lf 860289795624386718) (lf 8265042165009354391606) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070927) (lf 134703463465030) (lf 14967070927) (lf 14967070927)) (lf 3522869))) (node (node (node (lf 581639) (lf 3391859) (lf 581639) (lf 581639)) (node (lf 127005875298467) (lf 9150638986443679940632) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514207752328) (lf 1117012562409111616) (lf 110514207752328) (lf 110514207752328)) (node (lf 1071986469458690250) (lf 7453151215494289850380) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187857) (lf 1026915282369413164) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 1008926169741606952) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843405) (lf 9150621005030519259220) (lf 1843405) (lf 1843405)) (node (lf 1859795) (lf 828753600967917590) (lf 1859795) (lf 1859795))) (node (node (lf 100615985488019) (lf 126453166161984) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 112155286831156) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 1103512760522489876) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293461) (lf 909828291610361904) (lf 3293461) (lf 3293461))) (node (node (lf 6375858207) (lf 1053968765970890854) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 9150593966940080570422) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 828739306377019400) (lf 7181475939) (lf 7181475939)) (lf 3440961)))) (node (node (node (node (lf 548899) (lf 3342675) (lf 548899) (lf 548899)) (node (lf 53330676293657) (lf 9150359763266782461976) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840344261) (lf 8633977048683239768122) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820260004) (lf 7010456377123196321800) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 900803497552822404) (lf 126452897726475) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 58827831861283) (lf 126450682724392) (lf 58827831861283) (lf 58827831861283)) (node (lf 59928551710789) (lf 8634031099575349706824) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906676941) (lf 7453223273088327909388) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422724115) (lf 126453166161972) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 9150422824656682041388) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1103463281693196296) (lf 14698569875) (lf 14698569875)) (node (lf 1007723) (lf 855785094605422618) (lf 1007723) (lf 1007723))) (node (node (lf 88520954929289) (lf 1026932874555457612) (lf 88520954929289) (lf 88520954929289)) (node (lf 105016045559963) (lf 1117009263874179124) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321749) (lf 1103473179177041956) (lf 6510321749) (lf 6510321749)) (lf 3244321))) (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 9150422813661565763608) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 8486511182484352008250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 127008761233574) (lf 747672310840082440) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 112711552868493) (lf 94567328481320) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 1053944574500093992) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906480269) (lf 9150639012831959007304) (lf 15906480269) (lf 15906480269)) (node (lf 16040911055) (lf 6125012668180596998164) (lf 16040911055) (lf 16040911055))) (node (node (lf 3556974613) (lf 102263910039610) (lf 3556974613) (lf 3556974613)) (node (lf 3557187619) (lf 8265096202707324796972) (lf 3557187619) (lf 3557187619)) (node (lf 9003002017000365523092) (lf 666609718516678668) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1949886) (lf 909828290536620064) (lf 1949886) (lf 1949886))) (node (node (lf 85232590957989897410068490) (lf 1035944471856726100) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 7822257256844736544822) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 1103490771497566246) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3457387) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 8265096191712208519192) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1026932871938015296) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930565173291) (lf 891787498916200456) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1433745) (lf 125353386082344) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 954875276826345512) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 8265123246295321624660) (lf 16040714443) (lf 16040714443)) (node (lf 974931) (lf 738671708655091732) (lf 974931) (lf 974931))) (node (node (lf 30238650343447) (lf 109960491499584) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 1116992771199516724) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1103466581033435156) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293449) (lf 855785095410728998) (lf 3293449) (lf 3293449))) (node (node (lf 1279072873453092876) (lf 1035951068926492768) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1441187619047604256) (lf 8412634131997808754742) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 1103490773510832196) (lf 1843297) (lf 1843297)) (lf 3359035))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 1035927981061849222) (lf 918828887084204072) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 1035953265466703936) (lf 58829979639883) (lf 58829979639883)) (node (lf 1071985919098699946) (lf 7305586270103599759372) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731785) (lf 100064618266676) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 1026943867054456872) (lf 3288719399) (lf 3288719399)) (node (lf 15101141137) (lf 9150593986731289870426) (lf 15101141137) (lf 15101141137)) (node (lf 2007157) (lf 7305766419586253045782) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 918844284475113544) (lf 1253401) (lf 1253401)) (node (lf 828762948696850582) (lf 125351036977204) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 104576584816600607743361050) (lf 134702523662358) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277079) (lf 104465953390654) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 1117021359509012586) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 9150620988537844842550) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 5682263782215928414216) (lf 15369789635) (lf 15369789635)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 1008894837821472912) (lf 981868287690702872) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377247941) (lf 8412634134196832010298) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7231844327605877866504) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 900803497686532120) (lf 221195) (lf 221195)) (node (lf 90068884532267569981440010) (lf 900819985864507432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249124504285601153092) (lf 8486484168583169130568) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 61030076833871) (lf 828755799320117260) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403094675) (lf 136348770959412) (lf 10403094675) (lf 10403094675)) (node (lf 35737416605737) (lf 7527172396562072010796) (lf 35737416605737) (lf 35737416605737)) (node (lf 51133264076821) (lf 1103472077786349576) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007709) (lf 7305793443383040573466) (lf 1007709) (lf 1007709))) (node (node (lf 101715631349909) (lf 1117004866834595916) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911211163) (lf 1117012562409111604) (lf 105015911211163) (lf 105015911211163)) (node (lf 761941) (lf 1103486373316771876) (lf 761941) (lf 761941)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (node (lf 12013887651) (lf 1026904284635594776) (lf 12013887651) (lf 12013887651)) (node (lf 13490512067) (lf 9150611983537613340730) (lf 13490512067) (lf 13490512067)) (node (lf 6913040425) (lf 7305676339897124077576) (lf 6913040425) (lf 6913040425))) (node (node (lf 918828891648401546) (lf 102263909990440) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 24741897609229) (lf 123151745286184) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 9150539935839179931724) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 7305604288900155785236) (lf 16040943847) (lf 16040943847))) (node (node (lf 5704425477) (lf 954865384912748602) (lf 5704425477) (lf 5704425477)) (node (lf 12282388643) (lf 9150593961442522431532) (lf 12282388643) (lf 12282388643)) (node (lf 14161600663) (lf 1103469879031496716) (lf 14161600663) (lf 14161600663)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139))) (node (node (lf 837756402512576650) (lf 1008926172627337306) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11732412989545260630046) (lf 900819985864589366) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 134702523826218) (lf 123710025195727) (lf 123710025195727)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (node (lf 125355399856260) (lf 9150539907251877609496) (lf 125355399856260) (lf 125355399856260)) (node (lf 5973286981) (lf 981901273039798336) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133265261609002) (lf 6051198665889813790732) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1695883) (lf 126453166161960) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 1053954470104891432) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893214409) (lf 8412724220483030745172) (lf 13893214409) (lf 13893214409)) (node (lf 1007667) (lf 101165002588180) (lf 1007667) (lf 1007667))) (node (node (lf 10256632915856673923078) (lf 116553870213131) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512784544503578646) (lf 954865381221548084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 1103475377126588436) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244301) (lf 101166210547750) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 1035953267681312868) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 8412670160794827784246) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457348640) (lf 1103512763877933126) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3522875))) (node (node (node (lf 22541666230281) (lf 3539321) (lf 22541666230281) (lf 22541666230281)) (node (lf 22542605918217) (lf 1035922479140667432) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 1117021358502264896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742765) (lf 7010456379322219577356) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805715085) (lf 9060220980) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 1053967664244621352) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 9150621008329054142554) (lf 1728595) (lf 1728595)) (node (lf 958517) (lf 6272613645666841002010) (lf 958517) (lf 958517))) (node (node (lf 18143619768329) (lf 981894679258415176) (lf 18143619768329) (lf 18143619768329)) (node (lf 16644513974) (lf 954873077803057204) (lf 16644513974) (lf 16644513974)) (node (lf 122610245066907) (lf 134702523695130) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424537) (lf 1071965575314260038) (lf 3424537) (lf 3424537))) (node (node (lf 12819095703) (lf 819738698689347608) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 954865381221597242) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 828743704423596040) (lf 15504007331) (lf 15504007331)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 2214846489) (lf 1008889885857480728) (lf 2214846489) (lf 2214846489)) (node (lf 97926681115941660810297348) (lf 1116994970222854202) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 8191020976244990836744) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869319544422404) (lf 3416479) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 4295393320) (lf 26940786647049) (lf 26940786647049)) (node (lf 129207314768067) (lf 8486421118188385828936) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941739) (lf 6272613637970259607564) (lf 1941739) (lf 1941739))) (node (node (lf 1187977) (lf 119855827861556) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 819749693805723692) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 9150621011627589025888) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 720660608680460314) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 1035937874518523976) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638576050203) (lf 1117002666804314164) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 1103475377931894816) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293467) (lf 909834882774548548) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 8264961083723387158552) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 8486457139288823463994) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 828752500516749320) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 1008889888475185176) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 102258876825640) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832738507) (lf 8634085142770878251080) (lf 14832738507) (lf 14832738507)) (node (lf 1648378493358686254) (lf 101164465717260) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161207443) (lf 981884783653765174) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681310224) (lf 8486403088396713525292) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 102762974726246480931749908) (lf 134702523547656) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007229) (lf 828753601639006240) (lf 2007229) (lf 2007229))) (node (node (lf 828750302635278484) (lf 1008922874092453972) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 846779546229620890) (lf 1053967664244621364) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305045) (lf 1103503965503078436) (lf 15101305045) (lf 15101305045)) (lf 3326247))) (node (node (node (lf 4630618117) (lf 3539297) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 8412616101106624823320) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893165251) (lf 981894675969933376) (lf 13893165251) (lf 13893165251)) (node (lf 8120999977) (lf 1071957875511640072) (lf 8120999977) (lf 8120999977))) (node (node (lf 385055) (lf 112159246352424) (lf 385055) (lf 385055)) (node (lf 59926672416781) (lf 954873077803057192) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 8412724216084984234060) (lf 7449862223) (lf 7449862223)) (node (lf 1958125) (lf 6272613642368306118676) (lf 1958125) (lf 1958125))) (node (node (lf 83572884127876) (lf 1035930175722176523) (lf 83572884127876) (lf 83572884127876)) (node (lf 1387172460461703204) (lf 837769590141796404) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14899789974) (lf 1103489670241091596) (lf 14899789974) (lf 14899789974)) (node (lf 3326211) (lf 7453250307880231714852) (lf 3326211) (lf 3326211))) (node (node (lf 2214813717) (lf 1053962168901124186) (lf 2214813717) (lf 2214813717)) (node (lf 12819325087) (lf 1116992771199598646) (lf 12819325087) (lf 12819325087)) (node (lf 15101321375) (lf 134701986283568) (lf 15101321375) (lf 15101321375)) (lf 3424565))) (node (node (node (lf 73735) (lf 3342703) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 8486529178191163850776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 1117009263874179136) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411962027) (lf 7010429357724455305228) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695903) (lf 819749699509993516) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 1035944469373550632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1843407) (lf 8634103163766457532500) (lf 1843407) (lf 1843407)) (node (lf 2007267) (lf 693636811892932630) (lf 2007267) (lf 2007267))) (node (node (lf 100615985504407) (lf 125353654517824) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091735) (lf 1053944574500094004) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398212635) (lf 1103492969312894996) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 891813892698193962) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 1117018061242564708) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 9150566945342316298294) (lf 14161584323) (lf 14161584323)) (node (lf 123709958095008) (lf 5460866824533992112136) (lf 123709958095008) (lf 123709958095008)) (lf 3350935)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 6509830169) (lf 7379472332187444281368) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 8265042167208377647162) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 5903651732698609958920) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 684626317392527492) (lf 3539325) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 119852807651368) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 8265096218100487585864) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1941733) (lf 7453205258689818394636) (lf 1941733) (lf 1941733))) (node (node (lf 1204243) (lf 125353654517812) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 1116987273641361452) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 9150639029324633423974) (lf 1728707) (lf 1728707)) (node (lf 1693419988264583256) (lf 7453232287984164061210) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88520954929301) (lf 954875280517398604) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104751532957843482) (lf 981901273039798324) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869909) (lf 1103492970118201376) (lf 6241869909) (lf 6241869909)) (lf 3473693))) (node (node (node (lf 1597579) (lf 3473755) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 7822257240352062128152) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 8634058113476532584506) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 7010510420318724866056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5167751181) (lf 1053925885017407512) (lf 5167751181) (lf 5167751181)) (node (lf 8633859947400709554314) (lf 1008908577555300392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906480325) (lf 9150611991234194735176) (lf 15906480325) (lf 15906480325)) (node (lf 16040943823) (lf 5903633724897170210836) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 1053942377691824182) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 8486421102795223040044) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 1103492968507588616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134156258083004) (lf 855785095008075808) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1269787) (lf 1026937272601968724) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1117021358502264884) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 134702523793446) (lf 1826911) (lf 1826911)) (lf 3260715))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 7822338305145354944536) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 1053952271081603136) (lf 1646665) (lf 1646665)) (node (lf 1621361843262521384) (lf 855758701897170952) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 1187979) (lf 119856096297000) (lf 1187979) (lf 1187979)) (node (lf 11068532859376786243596) (lf 1035937872303685672) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1958095) (lf 9150611993433217990732) (lf 1958095) (lf 1958095)) (node (lf 958547) (lf 7453205263087864905748) (lf 958547) (lf 958547))) (node (node (lf 116558232961156) (lf 1116994971229945914) (lf 116558232961156) (lf 116558232961156)) (node (lf 1499191) (lf 1008906378532012084) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1103503963892465676) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 828755801064947750) (lf 3211529) (lf 3211529))) (node (node (lf 2214764557) (lf 1026943869671735392) (lf 2214764557) (lf 2214764557)) (node (lf 35738356162593) (lf 8412616117599299239990) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967070879) (lf 134703731900490) (lf 14967070879) (lf 14967070879)) (lf 3359031))) (node (node (node (lf 1122439) (lf 3424627) (lf 1122439) (lf 1122439)) (node (lf 127005875364007) (lf 94561490010152) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1026943867054456896) (lf 1663051) (lf 1663051)) (node (lf 1071986469458690218) (lf 666609716570521612) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1140957193) (lf 1035922479140667403) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 1026940568519524392) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101173905) (lf 9150639019429028773972) (lf 15101173905) (lf 15101173905)) (node (lf 1859763) (lf 7453232285785140805654) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 128652189450304) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 116553870213172) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357961290) (lf 1103472078725873686) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162391) (lf 891809489148756016) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 1117019160485757030) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 8486529194683838267446) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 7010393326728413020168) (lf 7181492323) (lf 7181492323)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046201075363972919787536) (lf 837753097467363352) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377215173) (lf 9150485882748046737466) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 7305604282303086018568) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 900803498022609030) (lf 136348770959367) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90067113590792198824411146) (lf 128649974415400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 9150539933640156676168) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676909) (lf 738667310608580620) (lf 15906676909) (lf 15906676909))) (node (node (lf 5570207763) (lf 128651921014836) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 900814488306450476) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1103464381204840456) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 891813891624452122) (lf 1007707) (lf 1007707))) (node (node (lf 101715631349911) (lf 1035940073541779532) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916399583387) (lf 1008926169741606964) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321741) (lf 1103475378200330276) (lf 6510321741) (lf 6510321741)) (lf 3277089))) (node (node (node (lf 7158066364012550996100) (lf 3211615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 900803493190172696) (lf 11476983971) (lf 11476983971)) (node (lf 12027736542807803314182) (lf 8634085135074296856634) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130857387475110) (lf 8781397851398063046664) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 774698310208405636) (lf 9060122664) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 1116994970222805032) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 8043735291414593568844) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 6272586620770541846548) (lf 16040911023) (lf 16040911023))) (node (node (lf 5704458261) (lf 900822189384204346) (lf 5704458261) (lf 5704458261)) (node (lf 3557187603) (lf 9150539918246993887276) (lf 3557187603) (lf 3557187603)) (node (lf 1098999269653250196) (lf 1103463281961631756) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1818814) (lf 101165807894560) (lf 1818814) (lf 1818814))) (node (node (lf 120407194820755) (lf 1053958870366240852) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576148527) (lf 8264979114614571089974) (lf 34638576148527) (lf 34638576148527)) (node (lf 1576312652513787934) (lf 1103492970520854566) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522861))) (node (node (node (lf 10000375941) (lf 3506539) (lf 10000375941) (lf 10000375941)) (node (lf 94569074278532) (lf 8412670144302153367576) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286983) (lf 1035940071326974016) (lf 5973286983) (lf 5973286983)) (node (lf 59930564976683) (lf 5534689831825006821388) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1695889) (lf 125353654517800) (lf 1695889) (lf 1695889)) (node (lf 103915460059301) (lf 1008918473160097832) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 8412697198885266473044) (lf 14966972615) (lf 14966972615)) (node (lf 974899) (lf 6494001592850987663380) (lf 974899) (lf 974899))) (node (node (lf 84022336846697872777953286) (lf 112159514787904) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65425170161703) (lf 102258876825652) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 1103469879568367636) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326217) (lf 882806693175001126) (lf 3326217) (lf 3326217))) (node (node (lf 1279072873855746060) (lf 1053965467436007520) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 175926222913568) (lf 9150503894947532996662) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 134703328460868) (lf 53332690018337) (lf 53332690018337)) (lf 3391803))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 1035927981531652230) (lf 954857684640038952) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99739700883462732043010058) (lf 1053967664244621376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 6125012663782550487052) (lf 1941613) (lf 1941613))) (node (node (lf 3288473609) (lf 100064886702132) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 1035951066443415592) (lf 4228259887) (lf 4228259887)) (node (lf 1646737) (lf 8634103167064992415834) (lf 1646737) (lf 1646737)) (node (lf 991349) (lf 7305793441184017317910) (lf 991349) (lf 991349))) (node (node (lf 18143619768341) (lf 954873077803057159) (lf 18143619768341) (lf 18143619768341)) (node (lf 855784546461073558) (lf 126450682822708) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610379350219) (lf 1103489670912180246) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 909834889216999492) (lf 3293463) (lf 3293463))) (node (node (lf 10671579287) (lf 1117021359777448042) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 9150639002936354357302) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 5903624711100845686792) (lf 15369789603) (lf 15369789603)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 123156108132504) (lf 1008889885857579032) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111747289221) (lf 9150503897146556252218) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986864231) (lf 7305631303900850290696) (lf 7986864231) (lf 7986864231))) (node (node (lf 352267) (lf 918817896196046872) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 918834384642424872) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285601153036) (lf 8634058121173113978952) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 61030076833839) (lf 7453250294686092181516) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013707411) (lf 837769595577647158) (lf 12013707411) (lf 12013707411)) (node (lf 35737416572945) (lf 7822320301741961707564) (lf 35737416572945) (lf 35737416572945)) (node (lf 48933972254741) (lf 747672312786239496) (lf 48933972254741) (lf 48933972254741)) (node (lf 893021) (lf 7453376403172240179226) (lf 893021) (lf 893021))) (node (node (lf 101715094446217) (lf 1117004867103031372) (lf 101715094446217) (lf 101715094446217)) (node (lf 102816351084699) (lf 1026943867054456884) (lf 102816351084699) (lf 102816351084699)) (node (lf 761933) (lf 1103489671851704356) (lf 761933) (lf 761933)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 15235113123) (lf 1116976278525181976) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 9150620990736868098106) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121016393) (lf 828759097586614280) (lf 8121016393) (lf 8121016393))) (node (node (lf 918828891447050372) (lf 9060220968) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 59926403964965) (lf 125351036977192) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 8265123241897275113548) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 7453178241490100633620) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5704687637) (lf 981886982677020730) (lf 5704687637) (lf 5704687637)) (node (lf 12282388627) (lf 8634103141776224976940) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 1103472078054785036) (lf 14966907031) (lf 14966907031)) (node (lf 3227907) (lf 891800693055733792) (lf 3227907) (lf 3227907))) (node (node (lf 981871590588432522) (lf 1026940571136852058) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015911309487) (lf 918834384642506806) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101321435) (lf 1103489672254357546) (lf 15101321435) (lf 15101321435)) (lf 3260721))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 1026915284114751620) (lf 9150566928849641881624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1008922871206674496) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261412394) (lf 6124985642184786214924) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1302663) (lf 128651921014824) (lf 1302663) (lf 1302663)) (node (lf 103915728511117) (lf 1117004865827602472) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101190349) (lf 8486511196778003169364) (lf 15101190349) (lf 15101190349)) (node (lf 811091) (lf 891794095985967124) (lf 811091) (lf 811091))) (node (node (lf 10256632915856606773254) (lf 116557561364544) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 981886979388424244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210304249880) (lf 1103478675661520916) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326221) (lf 999900283486847014) (lf 3326221) (lf 3326221))) (node (node (lf 4228128799) (lf 1035953265466703883) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 8634031089679745056822) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401323098144) (lf 134703731114058) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3162431))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 2751782949) (lf 1053936877918584872) (lf 2751782949) (lf 2751782949)) (node (lf 120410416455883) (lf 7822338331533634011208) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 7305604284502109274124) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456909) (lf 9328656436) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 1117018059967332392) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 9150639022727563657306) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 828750302701420570) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233367) (lf 1008916277022687304) (lf 48930482233367) (lf 48930482233367)) (node (lf 136351858475160) (lf 981894675969933364) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245001371) (lf 1103489671180615706) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490073) (lf 7305793463174249873470) (lf 3490073) (lf 3490073))) (node (node (lf 14966579351) (lf 837753097467265048) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 981886979388473402) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 7231790284410349322248) (lf 15772442819) (lf 15772442819)) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 4362346527) (lf 1026904284635398168) (lf 4362346527) (lf 4362346527)) (node (lf 117111478853827) (lf 7527172404258653405242) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315693605) (lf 828744803935240200) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209030) (lf 3441021) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3288670245) (lf 109955995041832) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 8633995070778330677320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906726117) (lf 828750301761896460) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879587985) (lf 119856096297012) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 900814488306352172) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 9150639026026098540640) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 7305649328194964455450) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 1035937874786959432) (lf 48930482233353) (lf 48930482233353)) (node (lf 32439015923739) (lf 981896874993221684) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 134702523744288) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375389) (lf 1071964470836396100) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3359067) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 9150404799263056248856) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 8634031091878768312378) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 6272640657369000624136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1663115) (lf 1008889888743620632) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 900822184887795752) (lf 102816082649251) (lf 102816082649251)) (node (lf 15906480331) (lf 9150593976835685220424) (lf 15906480331) (lf 15906480331)) (node (lf 13503516619794991923246) (lf 7305766414088694906892) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013756563) (lf 1008906381418037302) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 8633977040986658373676) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 1103489669972656136) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941725) (lf 7305658338692754096160) (lf 1941725) (lf 1941725))) (node (node (lf 828746454143238280) (lf 1026937269984591879) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855786745484361882) (lf 1117018059967332404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 1103512761596231716) (lf 15101305037) (lf 15101305037)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3391845) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 8486403077401597247512) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503777987) (lf 1008916274136809536) (lf 15503777987) (lf 15503777987)) (node (lf 6778593321) (lf 7231979435594699227144) (lf 6778593321) (lf 6778593321))) (node (node (lf 647199) (lf 112159514787880) (lf 647199) (lf 647199)) (node (lf 59926403915789) (lf 981894675969933352) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695947) (lf 9150593979034708475980) (lf 1695947) (lf 1695947)) (node (lf 1958065) (lf 828750302298767380) (lf 1958065) (lf 1958065))) (node (node (lf 954846693886673028) (lf 1035930178205564986) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1387172460461703188) (lf 100059853537332) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122059885166742) (lf 1103490769752735756) (lf 122059885166742) (lf 122059885166742)) (node (lf 3449251) (lf 828759099465662500) (lf 3449251) (lf 3449251))) (node (node (lf 2214813709) (lf 1117012563415990362) (lf 2214813709) (lf 2214813709)) (node (lf 12819292335) (lf 7822320307239519846454) (lf 12819292335) (lf 12819292335)) (node (lf 1827035) (lf 134702926594110) (lf 1827035) (lf 1827035)) (lf 3473717))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 88859811120685952419553286) (lf 9150611964845915668504) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512009) (lf 1008926169741606976) (lf 13490512009) (lf 13490512009)) (node (lf 131407411765419) (lf 7231790286609372577804) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695919) (lf 94567328645164) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 1053958868151468072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679561) (lf 9150611997831264501844) (lf 1679561) (lf 1679561)) (node (lf 2007251) (lf 828750302432985110) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 126452897726528) (lf 10671562903) (lf 10671562903)) (node (lf 101717107859607) (lf 1116994970222805044) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909905995) (lf 134700107235348) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 101166478983210) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 1053968765702455398) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 8412724203990356328502) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 5682227753418909384712) (lf 1859683) (lf 1859683)) (lf 3375425)))) (node (node (node (node (lf 286739) (lf 3457357) (lf 286739) (lf 286739)) (node (lf 6509830161) (lf 7822194189957278826520) (lf 6509830161) (lf 6509830161)) (node (lf 125908377182403) (lf 8412616119798322495546) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 6125012661583527231496) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7379382255801213173892) (lf 3383707) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831877675) (lf 123151745187880) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058124478159274122) (lf 8412670170690432434248) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941709) (lf 720652912099065868) (lf 1941709) (lf 1941709))) (node (node (lf 1543675923) (lf 126452897726516) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 8412535047308448284716) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 134700912828448) (lf 1728659) (lf 1728659)) (node (lf 2040052) (lf 828755800259641370) (lf 2040052) (lf 2040052))) (node (node (lf 84122774184073) (lf 981896878281670732) (lf 84122774184073) (lf 84122774184073)) (node (lf 11585104749883086422042) (lf 1008922871206674484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869901) (lf 134700912541728) (lf 6241869901) (lf 6241869901)) (lf 3490077))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 8412553050711841521688) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9150566947541339553850) (lf 1630279) (lf 1630279)) (node (lf 130857387704518) (lf 7305658325498614562824) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 81000834017446539126980612) (lf 1116976279532273688) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913991695816810634) (lf 1026922976333217832) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13758931085) (lf 8634112164368642523208) (lf 13758931085) (lf 13758931085)) (node (lf 16040943791) (lf 828744804740546580) (lf 16040943791) (lf 16040943791))) (node (node (lf 3556941843) (lf 1116992772475125814) (lf 3556941843) (lf 3556941843)) (node (lf 3691421747) (lf 8633995055385167888428) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 134699301928968) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16040845503) (lf 882806692772347936) (lf 16040845503) (lf 16040845503))) (node (node (lf 6107160603) (lf 1035944471588290644) (lf 6107160603) (lf 6107160603)) (node (lf 35738356244535) (lf 837769590544482358) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 101166210834470) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 88255274378863047984037892) (lf 9150503878454858579992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 1117002666804314176) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 7305793433487435923464) (lf 1925227) (lf 1925227))) (node (node (lf 1187975) (lf 123154362794024) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 1053952271081603112) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 9150621000632472748108) (lf 13893198023) (lf 13893198023)) (node (lf 958515) (lf 720657310145576980) (lf 958515) (lf 958515))) (node (node (lf 116558434312324) (lf 1116994971498381370) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638307680295) (lf 1026920777309929524) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 1103512759985618956) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227913) (lf 7453250308979743342630) (lf 3227913) (lf 3227913))) (node (node (lf 1279072873855795220) (lf 1035951068658057312) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 175926223028272) (lf 8486403093894271664182) (lf 175926223028272) (lf 175926223028272)) (node (lf 1827023) (lf 16443179096) (lf 1827023) (lf 1827023)) (lf 3408183))) (node (node (node (lf 1237127) (lf 3539315) (lf 1237127) (lf 1237127)) (node (lf 819750800901554310) (lf 819749693805658152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829040083011) (lf 1035951066443415616) (lf 58829040083011) (lf 58829040083011)) (node (lf 1071986469458493610) (lf 8191020978444014092300) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 2214731789) (lf 1035922481624170540) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 1035947767908483112) (lf 1433647) (lf 1433647)) (node (lf 1679505) (lf 8412724223781565628506) (lf 1679505) (lf 1679505)) (node (lf 1728691) (lf 909828289865531414) (lf 1728691) (lf 1728691))) (node (node (lf 12282224791) (lf 136348502523968) (lf 12282224791) (lf 12282224791)) (node (lf 855785096552530086) (lf 119852807749684) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 104576584825608357357961242) (lf 1103473178237517846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211543) (lf 891817192172601406) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 1117019159478976523) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 8634103147273783115830) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 7305541231908302716936) (lf 15504023779) (lf 15504023779)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 83567179104280) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853765) (lf 7822338323837052616762) (lf 117111478853765) (lf 117111478853765)) (node (lf 9003074083391570215076) (lf 693629115311538184) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1138699) (lf 83571943833624) (lf 1138699) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 136347495333928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710733) (lf 8265123239698251857992) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906480301) (lf 828753600296828940) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812127763) (lf 128652189450292) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 1026915279751872556) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 1103466580228128776) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007675) (lf 909828290133966874) (lf 1007675) (lf 1007675))) (node (node (lf 101715094462601) (lf 1035940071326973963) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911276715) (lf 1026940568519524404) (lf 105015911276715) (lf 105015911276715)) (node (lf 794717) (lf 134702523777060) (lf 794717) (lf 794717)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3244383) (lf 1089541) (lf 1089541)) (node (lf 12013854883) (lf 918817891968090136) (lf 12013854883) (lf 12013854883)) (node (lf 12027736546106405347334) (lf 9150593969139103825978) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8121016421) (lf 828755799051681800) (lf 8121016421) (lf 8121016421))) (node (node (lf 918813498284261508) (lf 9328558120) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 109955995140136) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 8265096220299510841420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958095) (lf 828747003763834900) (lf 1958095) (lf 1958095))) (node (node (lf 46732801155093) (lf 918836587893719098) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959873587) (lf 9150566939844758159404) (lf 3959873587) (lf 3959873587)) (node (lf 14967005383) (lf 666609718919331852) (lf 14967005383) (lf 14967005383)) (node (lf 15973728446) (lf 999900283084193824) (lf 15973728446) (lf 15973728446))) (node (node (lf 120409073901723) (lf 1117009264881107028) (lf 120409073901723) (lf 120409073901723)) (node (lf 96111964126363120197550110) (lf 8412553067204515938358) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1576312102422429726) (lf 134701315194918) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3539307) (lf 11074117765) (lf 11074117765)) (node (lf 125355869642914) (lf 8486457120597125791768) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 1053954470104891456) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 126452897726504) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 1026932871938015272) (lf 103915460059277) (lf 103915460059277)) (node (lf 16040714439) (lf 8486484175180238897236) (lf 16040714439) (lf 16040714439)) (node (lf 1007715) (lf 828753600833699860) (lf 1007715) (lf 1007715))) (node (node (lf 10256524826167014998022) (lf 116553870213127) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 65425170161687) (lf 900822184887795764) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287234073) (lf 1103472078591655956) (lf 53332287234073) (lf 53332287234073)) (node (lf 3178765) (lf 891813892429758502) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 1117015861950873696) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8043735279319965663286) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 1103512763743715396) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3440955))) (node (node (node (lf 22541129293829) (lf 3449251) (lf 22541129293829) (lf 22541129293829)) (node (lf 8486322024707295297670) (lf 1008900880973791272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 1117018059967332416) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 6272586616372495335436) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288604689) (lf 102263641554996) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 1117015860944044072) (lf 7449485359) (lf 7449485359)) (node (lf 1843345) (lf 9150612001129799385178) (lf 1843345) (lf 1843345)) (node (lf 958565) (lf 891795195497594902) (lf 958565) (lf 958565))) (node (node (lf 13745439023113) (lf 954873077803057163) (lf 13745439023113) (lf 13745439023113)) (node (lf 136901614297241) (lf 136347495432244) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350171) (lf 134700241453078) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326231) (lf 909835988728627270) (lf 3326231) (lf 3326231))) (node (node (lf 12819095707) (lf 774702701744554008) (lf 12819095707) (lf 12819095707)) (node (lf 46734412128323) (lf 900822184887844922) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772475619) (lf 6124985639985762959368) (lf 15772475619) (lf 15772475619)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 123156108132496) (lf 1035911484024455192) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840311429) (lf 8043735281518988918842) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449927751) (lf 720650713075810312) (lf 7449927751) (lf 7449927751))) (node (node (lf 614411) (lf 954846692946640920) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 1026920777309929512) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939107644646129676) (lf 9150566955237920948296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1648378493627318318) (lf 7305703363693911605260) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161191059) (lf 100064886784054) (lf 14161191059) (lf 14161191059)) (node (lf 91880723694654925561987088) (lf 8043681230626878980140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51132995510293) (lf 1103473177297993736) (lf 51132995510293) (lf 51132995510293)) (node (lf 1711434936395595868) (lf 891797394520850458) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101715631349897) (lf 981901276059746388) (lf 101715631349897) (lf 101715631349897)) (node (lf 855787295844221098) (lf 1035951066443415604) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101305051) (lf 1103490771363348516) (lf 15101305051) (lf 15101305051)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 7527172385566955733016) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 9150639005135377612858) (lf 13893181639) (lf 13893181639)) (node (lf 8121016361) (lf 7010555456314998652936) (lf 8121016361) (lf 8121016361))) (node (node (lf 253969) (lf 9328656424) (lf 253969) (lf 253969)) (node (lf 59926403964941) (lf 126450682822696) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731147) (lf 8412697194487219961932) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 693635712381304852) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840614172431630340) (lf 1008908580441292858) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824099) (lf 9150611975841031946284) (lf 12550824099) (lf 12550824099)) (node (lf 14899888326) (lf 1103473177566429196) (lf 14899888326) (lf 14899888326)) (node (lf 3252619) (lf 6494001601647080685604) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952621706) (lf 1035947770123173978) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 105015911309471) (lf 954863182198341686) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843423) (lf 1103492970789290026) (lf 1843423) (lf 1843423)) (lf 3309873))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 125355869642884) (lf 8412724187497681911832) (lf 125355869642884) (lf 125355869642884)) (node (lf 4899512329) (lf 1026937269984591936) (lf 4899512329) (lf 4899512329)) (node (lf 109412288167125515646877738) (lf 6272559594774731063308) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433735) (lf 128652189450280) (lf 1433735) (lf 1433735)) (node (lf 130304007577741) (lf 981901273039798312) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695949) (lf 8634085149367948017748) (lf 1695949) (lf 1695949)) (node (lf 811059) (lf 909808494495481876) (lf 811059) (lf 811059))) (node (node (lf 87421443301523) (lf 119856096297024) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 1008908577555300404) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900403601361141784) (lf 134702523645972) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 1035953267949748324) (lf 6375612447) (lf 6375612447)) (node (lf 6644359235) (lf 9150539923744552026166) (lf 6644359235) (lf 6644359235)) (node (lf 15101321437) (lf 1103503968053215306) (lf 15101321437) (lf 15101321437)) (lf 3244351))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 1116987273641295912) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410282221763) (lf 8043699260418551283784) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315693613) (lf 7453178237092054122508) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187981) (lf 112159514787892) (lf 1187981) (lf 1187981)) (node (lf 4228243495) (lf 1053968763756265512) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 8486529217773582450784) (lf 6107586627) (lf 6107586627)) (node (lf 2007269) (lf 7010483408616565243930) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346057) (lf 1026930675263766600) (lf 48929945346057) (lf 48929945346057)) (node (lf 136351858475160) (lf 1008916274136809524) (lf 136351858475160) (lf 136351858475160)) (node (lf 999920078253867210) (lf 134700509888538) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195163) (lf 882809986475393086) (lf 3195163) (lf 3195163))) (node (node (lf 14966841503) (lf 83567179005976) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 1026922976333267002) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 7305577260705321746440) (lf 15772442787) (lf 15772442787)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p35360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x150a3d4c7a9053516ce0298fb28ad701b402880908acb15ac2b28fa6819716cc06590971071438e0f781f30a811d963b280caa107065c84150e180a23f1286fc10b21bb132407450bf82161dc626580e88eaf1d5c057408d831e02323b1c065019601943b188710ee242fc0aa50db8ff61d2a86cc2f92065435e08590d2a1ab1ff4404c87f1011434e052830501d1122e053848aa1a3041c10c475f80ca032c3af887d0e96020c002825ea19f0ca407447ff81961d7c3b1887d10e21d2c3ff8081000e10c2247c0a7091d4336038830701d11e8e1a987a2a19700e405750c9832a08623b3c0cb0ece431e41d88630d491cfe07a84bb0e7d431607a84c10c461cfa3b4c7690195055e032817b02ad430e08c814ca183195c23d50bf869a09ba39fc28b08b20d5e032873e86a30d5c1a88fa6a17b1d7c06550bb870a195c2b48c2c84bf097c132486b910a21ac37150b980ca09ec01e807ea16f1d3c3dd50b582f603cc13f82f30f4542ce032803f08be020281dc3cd06491e8e032906d10761e8c131800f000a40ea836c0650ea61dd483650b180ca05ec0ad47e190c21f82857c2b50655411600a80cb208a1cea3d7c83b0f5d1fde43887f6a15b08bc17448058fca20123abc75701951d863b080caa15742741ea50a9845a4152853c74f0eb5429608b8154852b0e1414a502b80e240aa851c09d0529428618d83d48fab22143ea509f81fa0b6c195503f814203f416d903ea13b21d43f5509b860e09ba84cc71f10e62214441509790c21d92815c307205520a64428828a12b1c141ac8281079d424e83287aa90eb21dc43a50918ece032a40bc885102d423e37d8331068d42361988344a1171334074474381f21d0a844c22d04a9421e03781fb06ca05c2842c2970f53032c82287a88f4f21f43d3508381f20232840c22b0c4a09a283fc8710f3d1d3e438874ea0f701a413f907aa0bf019c0ab47d380ce417a3dcc88f0fa51d663dc8758a0fb1ea43dcc7b906413f660278fd8a0f700ec03f507190fe1d62818d03106413e9e371871f1f4e21a282ec87f0f51416e03490708eaf1d7c43e87568f3703c416083208e87028482d47398f361e8c39c87430e96200c82e50798ec6032a39fc0cb0ebe1d8c39c873f0e961ffc82ed05d010541de43887fea0eb1e8c41d8802a0e71efc190507184560992837c3dd087141b603f800302a941ae3ac87b990fe1ee2834c0a720cf131c0745063a0c6032a830d061019541964388770a0c71dc44388762a0c31d947ea8154a0bf032c3b1873f0ee205723dfc7430f7d41760038432a05b0284816476d90fa1db282dc04d0169410e0339042a0b3019c01e80f302f6415e03f902f819640bc3a55055862601c41b1826e8f0721843c1505388c6109a81bd0370f3541460f08154a09f0c4c1b9504d90fa1e6a825c06d01191dfe43f877e8ff721f43fd504981961d8c39f87ff0861411e065877f208b21fc3b05043822e410606587630e7e1dc40ab503f80ae02d281ec11902e11dce3b988610f4140ee0aa807f20731db481bc87d0e953f360538fcca06b1d0c3d1425f8f46032c3a1876684af095c00e825e837f028c0df41c38146070a819c22b04c5070e09081c2a063032c3db902f90fa1d7a816c055016940ae116826e812701b4049502980e20c4c1168270a04f007c01982549f6f014c7db488191021c7a812c0a30385408e3588732a0431c0420885a90a59402680487d2a03f08dc11c86f0a00b165c802501d82d20dca80dc1b1039d406643987c3910a1f0a80bc319079d402e38f85db2016220a80ac2330069404e10983d0a0230f441ad900f8fce1f3644787cca01b175c40b900b910a20f23e2c21107a11d1e3e283d10e8e1faa804c88f0f81401e1a38fcf8e3e3f3c3e2470d8dea1c32802c20d0bb1400e347872c90db21b437148198f161df643b88188e931d243be5001902a209e44788269fff041c195470f8dfa1c3a7fec7470fa20d6a7fdc56f0dc620ac43b886c9ff33fcc3784ff78f163fd643b87c49fe700bc01886009fe308f418882ac9fdf0c3c1554fed803600c42124feb814a08bc18782ac9fd308bc16a82aa9fcf14f429b812a9fcb01b4081808c9f7f0fa47df4fe3814e133c1f4848e9fc30514017825a9fbf0c843cd887d0f6d3f761d483a48fbb21f43ee4fdb81aa039410d4fd980da04040cc808e9faf20047eac8610ee53f4e06d80e100693f4638f88491f9f21dc4434233846208cc3784fcd89a2123a7e5c4d901d13f2637585409f8f04040f7819304353f16080806d033e0232419c87d10653f0e0c68119028d3016067822381ba087a10ec22301a2087258ccb1907523012388c6fd0e213f06036810301213efe05384cf090d3ef62f1872c9f77177c3964fb1814e0f8c7d84fb9899201cc23183e108953ede036810508d202427dac06d0992119c2254fb380da0414234808e9f63128c26384869f5f1c7c1e78883110a1fa27d6c7050ab21c327d5c58f0e2a11c433c8fa98ada1c7c4138fa7911e22027d2c23505553e8e38a867908e21972423c885108d3e8638f87b310ce22227cfc5a70e593e7638a858f08e215ca7cdc62d1f193e662c5856e89c3138427980e89f2f04a40de4f958dea1c143864f938a0e142401a4f918dea1c3436a83449f1f1c5c19b83af07113e3611a830d04ed) (ReplayFast.packedGroup 6 0x42961a990a50ee6098a8cdd10508494666264844a8967140c29642df85be12ca8cbc70f0701424e849829aa0eb41d414d51958d6e1cc28c9c227217240dc13151918d0a19ba8c7c06f03f603a28c6c3090655462e2df8734a19307bc864518983fa05c28c3c6890ce139fe0e68e7ea30b040c8a1515b8d0a456a8c1c197210e006c82551818be218428bfc1fb061245f61b283caa2f71a148bcc6ab0cdd450e0279142a2ef41940ad5175832e3f92872c06f21c91b26364872ca2e70bf483c517181ce13e28b7c10709f21b247de516d8ac606ca8b5c5e1043d45a60ff83caa2cf16a43965165861207fc85f516383fe3f2a865c229052e432c12751618a0640828afc3d908611ab635680e8a1f307ec03790f8a2bb0d341334fcb862e3f2a8adc5f10ce145663428670a2af0cc41c451558b5214ba8a9c74b0eda44928a8c345229f1f0c3f483cea29b08cc12d514b899213e28a4c0ff096202da889d1130e95451e01984269fbf0bcc3108fdf04c945163d2880508691b8e3ed86e2a28706748255141804a095289fc59d221144f6115904d0f4e098c14d834d222944ee3df8324a2730e1c7d351378466097289ac4d707c2112a899c1e121cd44c640987c0a25f01448255075a0ea1eaa896c173043144ae1e583170e6144a615a80b4896712cc05c5127823205c2892c1e1022e417a891c7ef0e3d448618b82e789ae03a2171c2e70e520b8a88fc4670ad544767ea905ea2371a2439651199fa2183288bd0d90ee6414288ac3830795444e3b68156a22303fc25780b8a21f0f84214510d8d160ba2885c109043541f6178822920fa0a5a884c71f0fde0f42883c5a7043d44161f383e50de1440e03f9101a072414287fc5bf0e6143be03f90e78e961db482f50df8f9a1f02865c7990f55431608090c1833242f6027904aa16b21bc42085d6a1031e847ea815ca0eb41fc86c506f82f6414282cc0ff016940ee832815c9fc341d42194f99822e05723b1c0710ec5223e26286a48eaf02643ab425f80d2097a39fc09f0e7d223617990c48e7301ac39c488b83b641623cfc0690f3d0a5604e829491130bd481d4887813e4302442c4c50b6d220e035908090ff12f4837487d80b63f8243bc1db21dd21c603990de82af076c0ab486d83b642d2434c0992195219e02d825481070194041407f80ca01fa042c065010902060328080810f019404346618e26198232ec7130cb9197e389865e8cb71c4c32d46598e2619622b8c7150ae115b638a856c8c1b1bdc306426380d2098a057c099015d0a5e04e82968367026c0d9443580d610d2219c06b086511de04f8476886301ac218443980d610e221bc06b086d09a6034826884cb01a4132426780d2099a0aec06702b90566033815882b7019c0ad415580ce055223ac09f08e911e604f847886931bec1a443478df60d1a1a5c6fb0695149e37c85268a4b1be429245238df2148a1a2c6fb06890a6e04e829a88f7027c23d43898e2e0e222b9c7150ae515be38a856e90cb1c547cc438f8e2e0e3a1c6c71707190e2e38b838a8a431be42904299813a0a62046c06f0119218e0ca90e690bb21dc43647d190ee1f423bdc8770ef5212643b884890a7221443447b1910a1ec23c4c8850f111cf6438873c8f3321c43cc484390fa42f2403c87d10b91fc643e88068fdf1fc43f747db8fe21f6a3e5c7f10f951ed63f887b48f231fc43c8484190862102417c843105d2076421881c9023210c408478f90861e3a428c86710a5203e433880e9097219c4254813911e204a3f2c88f10a11a0e3f286828a031f94280484f8fca219241dc7e5109d20963f288248ff31f943fc474590761d12430c83b10c5213641d884c9073218441c482390c2208a3cac8610f291cee43f873a8feb21fc3fa479790fe1e5a38fc88d0e3d21be445871e90d3220c38f485b91121c7a42cc8870e3d1b8e43786e2902721a4371468390b61a0a3a2c8590d0514064098500802b1d1400a47418e82005239ec73d00291cee39d8014a1fb0e140f182fb076d436603490d8a0a3045c0339050a1f703e4026904aa13701c484d508d8df642327f8c0a51fe13fbe0528fee9fd302947f44487814e121a05ec0a1017902e605080b88c271bfc3094f9b80e23e6a137c07104dd12260538488891b029c246427780e209da139c07104e509c6038827084eb01c413a42b3814a0aca155c0a505550ab605282ac855f02941574fa5814a3e92158c0a5056114be380852e889701cc225417180de05c2047c06d011d02560368094816f028405b40b5814202d205dc0a10175184637f86108c331bfc30c46158dfe185230bc6ff0c2d14d638085348a631c04298452d8e0214b2299c7010a65024603680909f2f028c7cb41bd814606f20ddc0a30375070605181c09f8301447e04f8d80e23e3287cc317211543de03781ef032a05c281ec1ef00de063481e50f58bfa00d2879c7c70f67219c3d9507b84fe40ea766c0f520f53a3674681c7038a39aa746ce8d03963b32878c2f501ee0f3418f5083809a01bc84150a583c601a41a990a4a06741b43f1c83b0fc51e7e17f81e3070a40cc1dd879f10e21f7a406c7e510193f960288fe4811b013c04650ef821e05d40aa50ed806210aa875c4670a8543a6387837aa1cf01c40f7836702e143960f780e8a12f00cc2154fb38886)) (q (ReplayFast.packedGroup 6 0x72c70682831df14a0e6fa82831d854a0645d80a11bd20a0c7414f379176028479b81c5038e3794824c2831cb93cde45d80a101463cdc0e68e750506379a79bc0a31be60a0c7594f2d9d72073473d4e8f838a071c732493d83963a3a48ec91d0e22253a48ec933123a00a406b817101b20f2c05380a3127a06bc750c50b0b8e161a49ec0d701b20f2c066918b043d06be050928111220ebc0d7893c91233a840e38f2c835f4a040d78891014e028404b83b3231624fc1088e871e66072c2b48ec71e6e063c29e8e191e6a3cc4076855507ba12ec824528181463bf47898211075e462c49f4ea59db63c640e58ea4a4ff0c3411a8270a4fb117c1448609159549ee859903902a949e6183926ea4ef2b8c56983fb158949d637d87c310a60b1c1a552738cf60a3c44087b9071108ee11d823d0de149c604e82f1212149be1168270a4db12fc1ee8625087149ae3128436a4d3122424792678b461972932c09f097a210a931c2ff03d641e2930c17f02b5497e0fb839b03754976083925b83e203a292cc10724af07cc07442ab860a0b3c11782aaa25f0404897524b80de492a92ac5eb0c19494e91e80e901460e92928c37906fd493e8db8430a49b39b40bf8e5486f30de4388524b80e615128e2d1c5086d49262b48474a48f016c0a552458c5a09da921c65708ed4906420886ea47f195c351523d814a0c3c074523b9fc63efc91cc6890cd948de7d88e6aa46b1174919c51d0ab948c609383990b8e4092917c10f022e395a916c7e907a141060339040a4570ae411590a2a453017c01a522784520aec85152258bf21bc2911c4c30c3e10ca3acc759015d483e267920ea0c7076c831815aa44307dc1cd830f0795487e1cd8feea43b164c2eb883d102e114429340b981fa02e290dcff50fd548662d2872ca42f1694296414f823606ea0a4c14f0036052290ac6eb0c2140862829020a4270c447f452118d0a1cb2907c3e9089510b6346872c8847108c00f842ca41b0f8c212520b865e1f2c1a25209903a21ba903c5a10a0a14ba902c5050a65480e20d8532a40305a42a351ff882a47f62818530a3f7216c428865e87cb1bac309861100be0f9421251f98b4a47de281852ea3eb106c30b51ef890646aa8f4c7d71fea423a8f1c16906e147861528fdca3b717c433550cf8b46120c2bf4fa38f1e21ba4f7c3f50a5927a60b4854093bb17d401a49d18efa148a4e0c83d107e205c43a85230da61c324cbc8ed068d25162fa85f3006923b636a870c8d9b14142bf465d8a1616022d3c8ed13d21b344e885a71382167c2de865d0e6123b636689d10b4e270442bc5bd10631aac39845a78d9a27442df85a68cc30c9c86745a790ae20b442886cd13a219842d389970e62027434c86ab1f4627a2330c85710621e4436689d1013602642c881d10406179232ec857105a21444f788310fb6026c04f809d0d321974330867b0cee1b7c47689dd071e1bfc4a291d987521cb242bc09b013e215c27d91d9138216442b951d98a16215a84ec58d23b125a635c80e8912742741e848578d9a27442df87310d6e1ae439a88571126025c27b84eb01d2265c0fb859d0b0225a44e049ef8cea476a4d8c85110b525a636689d110ae026c04f91d90ae215cc4d885ad09f614fc7dc852c90af026c04f85890b3e16944e091d913611b36366871d12d247843c787ed0f0e209c108885712230eb41e8485790ae1b3438e809b013e1cd439985ad0d5615c44f489c10cf247a242bc857128a1b3438e809b013a24444b4833123c20e3c3dc878690af1b3442b89ef13ba1bfc39683a911da19ec4f485f10d5619b41c8873293df1b3442b86770cfe27a447686ab07520a9439686e50cd92366152866c8f1b20bc2b846cd8b2e215c366896923de25143c6872d0de61c0437e89b113de152c8f0878b0f2221d43d9c71f0da21c323c6c099013a478c1d4878d11da24443d982cb048a23628f7d1ef0e2e026c04e891123e7220419887b9071d47c62e38734a3df1bec48851ed854a0e7a366c9690136027c8f0878d0f0e1e44407882723da270438a85730d9a1c7a8f6c09f0132168c24e8996a3d71aac39951e98b46265a8f3c331071d215e33a885723b61a3434287e513ba27a437b87131101479611782ac90af19d404f8099013a16544cb86970d121a4c47689e913ba17ac32f88570f6a0b2c12388d8a133426438651e38b2e478604d809923bf08440e851dd8fae21d4386465d813e027434c86ab0cb9476e04f809d0d1a1a144ee89e90bd6197a32ec65d13d1476627e8572a3af01a44019077206a41e40058264a3ab027c25f8842a3a7006c12a51d18b4616128e7c059016d47361c283baa39704248b551c987ba11648e3c433238b436c041477183e604243b8487f80ce21fc7eb815ca3871bfc12d51c1807e03d4145845f010546fe2fb866aa37b03c424a8045015d46ee24a80450ead46e601f8453086646de86d8080a36b013405b51b3804606f28d8c50b0afd46be0fa8121037515ee2bd8f96a35b079c1a98154a357142c2cf85b90afd46a60d58170a34f046c0f681baa0e741cc3ba507d856e41f2864c107219141d617c822b070a0d4c83a50f58bfe43d28d2c6270de1468e3638730a3431804378519f84f643628cec0e304310fae1f683eb0de11ea604e82fb070a1ea281bd03704c9) (q (ReplayFast.packedGroup 6 0x1a34213532187ba11d2821c1e1208546ce06e91b29c1b21cc3e183449be709248464de99bca071c6f94de79bce37a40e58e0c9bcf07340e28de6a63f1a3c3428488a63b1d1c847531b8b2617628e3c013000a471a98cc68d0c214c5e01f8081262b100c989c7f50e994c463a587fb08614c3e34a872ca61b04dc2935151865e45428dcc3d923714c2e039806f0a854c2689883449c8701cc03785030a85381e721817d1c0d4c1e0ba8e069d5f4c1c0bd81811d5d4c1e76381771dcd42068408268a60b0384067868f09f14c0e06e80cf04414c06039807125ff1ac431a52c18c4637da711c2811c45240648092c09bf337e41418ed4a5fb01c403783c106720dd297dc07d1c314be613f827b1e8d4bde039807125eb17bc31948e58e4a2392979c2f304bd1ce639c8264a02307840f19010a5e30acc15692ef86724bb61d483a0a5d70f642278430a5d3089c973c30104c94b9602680f9011d3f4e7e9844aa5c7135c22552e18bee18ba96fc4ab25bb0f8c24352db8e7a1eac14b52d9a03e09ba405c4770d42218440552d78ad206ca96ac1eb06060eea7ccc1e11f314b4e28683f10de14b4600e8144a59f15f47df52cd85f209a2965c1e702b94b2607c8090a58f108402d8616a52b1bc4269866307e2122281ec5bf21fe462c8fc8e11252a40f41b485030e0214fc29691a51f714b1642d88510cb14b0e428882ca583227c09e8896920304d4099890092174b04469824512154b06125824711693fee2c88715066e06c47fd52bf8d621cc295ec68109354aee28186f09d4b1b4c36a8ea4a57307c491e52138be2456c909866aa56f17bc308520d8c26184402f920c89431a04056885b101e128295ac409083200d2876c01b21d902f602c80bca5671bec78952b19c563d542298f56a55f3d347ac86571ebd4ab62f792ab888618ca954c8591fea0d12953c41508d540de81b8082a54b1c4c494894aa54716b42ed52a18dea15542cb9098a53f1c1c2f68fa6a53b0eb4811529b875a1cca32fc6790cbd4a66015826ea52f49042ec52958a0616fc2a049298d0a24a275bcec71d6e071c7314e858b3e3a12949c3ad23154a3e1a392878f9621ec38652858b3a16444c7527381420064052802b04b60baa8e4c0a1014a0ba417186951d7145e642587c69ffb0cbc1a34767897e1d9a7b9cfc5228622427b3cf6711aa18dc46d4f678c7e19144ef4f139f9e4232762c8730f864232742c0a7014616f42c14891814a224474281c703963b12742c8910142029472f81c51d093bee23886589df3153475ac4fd0a45257e05380a30b42257a450ceb5113204f44504eb5826a04cc481465f8bd60a3c238865e9d4b148c73bc3471ceb1f2c40f495f8a0a1612492c0190056095248ec03900fd239e2d6856e835f239c0d7891d0052035c0b880d907962494388895e92db3a244e4495f81463a244e4892d83623c4a492c1950322257a473c1af123a1c3c473491f8142028c77c8eb3039a39d2473c92f075e25c2472d1c305d5224605080a5014639dc77d81cd1d6906be7b3891d01ae06bc44883ad0b121c9c37a8717019a3a248c58733204624a4492821f1ee61a640d888e5075e25b44b58ea511cd239605280a311ca247c4968211051e3bea7b3c0a1035e1c9c39580a505d222441d68f2d8d8e1cca78bc4bb23913bfe2f786f09d930bac75cc0190056096a752c5ed0cf60a3c4d8c9b10cb53a3e19b87051ff93a2605380a31d4139ee38b88529253029c0529178924f1c5c9394891835e247406c80d70796249c48f85890dea1c5c01480d702e20284051892910a61fa41e8820312be06444488f1292531cac39380a1014a24a447282e905d60c6411f83cf0fd21f0c84688f4924f035c06c83cb123a00a40b880cd014e028449389252356087c4af81911122028c789495f8142028c4af8efe924b3c5c49249278e0a0cdc0a89292835f4a3c0d789271249257e7478ec903963a22492c91d124a1c1419b815101b2035c05083cb12be0ebc79b835b1d1e0e2c3ea87ce924f035c0d791f7123a03641e58e7b2316035c066821f124d39ee7528e7b23164a1273dc151036202840518eb91cf6073479b918b250d3a9601481b11ece43dc7524eff9e5a3bfa493c92703623d9e05080a31ece3afa949c1b11ffb0e2c7fe87d69ecf3c140e68e80835f035c06c83cb035d3c3e0148019029938462df85e4835f4a3c78b81af123a06c4708812d2525384601480d702e2063c81e8191123a05cc7084929814e029433d867f125224b20d7c02901ae05c40c7903d03224a3c48e8173035e06c494a8f671e1e15548c58962a52b035c014891d02e2064481e812d252938460518f671e1e11847085295866e4a3c37a8717035e164480388fca5271bd438b88f50b224a4619890069e2f40f401480d702e2064478b528f814e028c946c50b0b093c5e49281af12bd3c3e05380a1014a028c77e8f171cf23c3c708849701de0afc945c0390102429c4344929a2b624a2944c705066e0d1c86f835a924f248c2a58926a50f25742a58962a50b3dcc2a5895d075e248a7b9c963075e249a7b3c0a501463c647b383851ee53cde3828337075e404248ecf3712394a0e09e88f893a3274442c5281a4121482752c0a101463a9279bc02901ae05c40c88197032a036401580a3117609bc79b92812506) (ReplayFast.packedGroup 6 0x8bc12c4f1b8a0a16020a7c1f9029d3c462c8901a9e171bc48828f078bf600d2780c66724d13bde0fb839b061e45f277ac69106553bce01d80f500fd3ba600f81449dc70a941724ecd865e3e9a754c62525cd1e663ad8799049d3a9e2d485329d3f163427e85209d33089c9434e8b825a47e2740d2410bb938be2be81bc9c3f0e447f442d983b60b626f8c2550c2d37be464813d1169242e0e681c51d01018e031845912161154031490b80da242c1118e1f00c611447288def039a37c216cc0f72081088e06782d9044537fe1ea85dd114b21043f642e183b60b5e087905e81bf07a482f406381be2294485807305ae018c2308f6c80c70b8406f890b114a37fc096844d1d1611840bb80f501ba01cc03880631ec23e241798ecd0e96472c7178f8a9d17009c00b8e7389463ec490384249c9f13e48fc84249c5f07a49324dff80e601bc2308ef69bdf033c00b8d2b895e02da170c8a500e63e0a16cc5e124950b5e17082d705b10b86226807326463e0a16cc073025a113407080cf004e005c1708f8309f245bc21284270bc614bc375861305b237fa170c0dd019e13ac10f42d7889a01cc75d8dee81bf2294485807305ae34ac79580df260601cc17040df80e63a2c076806f1dd201c4793812d264e00ec06f80dd019e008c73e81bb0706393c79c81e705fe1e8c13d8f2306560ad41678e2f1e51393e01180dd03760e0c06f80cf00e6497c79490af1c5f01c40398f2704560be407690a30f561d3c141807e9a57242c039806f05ae3ba408780711e4e04b4452932701ba008c76682f30e961e9c3b691ad1e7234ac7458e7d24be06ec7948383245534ae48588a505ae01cc096932700e23c9c76687530f7e0bcc13f80f5019e005c78042e188be12bc79d42d781ba01cc037802305ae076c0ec81dd1dc63bcc9a182d703b622944858d2b00de01cc22680e1019e13e422f8ef5095e073473942d7914a242c22680e101ba033c039802305c213e498282d71c5e393c39685a3037a39f2727c073039a351a717c0e1019e113498284f900e612bc258872d1bdf117c6e942d785ae242c03980711bde073474c4def85ae22944858283030203cc01d807300de01fc3a5876d039a39cc087815685af0384067844d05c213e4452890b095e12a416b42e1819e005c17093391bdd382e0398017004a470c6cf4def914a242c0c080f300761e4c3a7807f039a37ba6ffc017228137be039807105063a62170c5d3114a242c0c080f301be03740678073004608540e682e11cfa06ec69583a907263a9c1e6832b1d3d34ae039890b114a0b840e6844d1a564c8c22f8ea89a5701cc6a38fbb24950b860e280dd019e008c00b80b7095e12a417089a3a35606f2170c0731e36117478f42d7819e005c05a81c5030203cc01d80dd00e601c4037806300460b5c17083a903763c747838f111e363c2c77183db2172043c4cf874c914b2294485499f813a08ac39d48a580e601b4729806d00e601bc705844d01ba033c013801702f2267c28a85490a3a393c21288a5220e268a452c06d00e601bc7058179025a037401181a32692229470a91290a89268e6ff806d00e634ac396806d00e601bc705810f00e238bc06e8023268a417c3ba87e3134638540dd93470706392417f83530775268e0368073004e005c21281cb095e37ba4cfc06d00e604b406e80231346267c0de8e14933f01b4039812d134646cc6f78d2b019e005c05b80b509621a5c994899f0362476449c534980da01cc0e28e1ca36701b403991b3039638524d1c07300de481c2a285b90e1e268c2aa89b6a68f03740119342a68b01b4039806f1c16037401181e703c2392470a9343872606ea9a0c6eb0a654cfe2d48534a67b01cc0388632a6770d340ad533989d602da436c35310d94cde16080aea66b1bac2a353338f960d2a485c90b0b5a492a80cd019068d4cc622a845b1c9d3e0e22f84611f054cbe115825ea6571cbc365505b85f2416a8c9c27b23254c0e0678017016d4a1e13c92f2a43b140c90b51298b7206f2765c17d03b6085275dc027002e1c0437f84289d6b163475a4e05a50e423a6ffc027002e10a434984249217390c894890a9bfb16a42594de990e61f0c7fe49cb9d763b2c0e38e689217242c0368073265637fa485c4590e1e01b40388df71c0a242c6f48dfd13ae188c32189cf25ee272a6fec06f00da17840d14de980da48742278dfd1bd222942ad89d69bd301b42268027002e16e48fc85e1084a37d425791b31bd148760368e029d57200483b8fd520f2002482f490b9d56174c485807300da48747294eab8e1e3aaa90ec70f1d56242c226870f01c2033c038806d1c6613e422886231ca24c044f6921d2606106c4d7532d8bde184a981c63d0c86276a7bcc6eb0a853d2e8ea874a9e7b0bfc3d14eab8aaa152472189b692174cb47bc807308b2118448593031e79242e079845f08c2113407080cf00e601c40378ef71ec23e0c0bd828309f212442578eab007201fc3a6907110d2008c00b814d056a01cc00b8025083609744858f4aa607066c981532d88b201cc995c4611db94ca62d491f69ef301cc23084591ef144a6011801702993c0689483209cfb39f478081cb1d1539f60e681c51cf910b637f842ca64f01cc0378ee902ee3b2a901c5030b52480a992c5970bb14c8e01380170d1e)))) (q (q (ReplayFast.packedGroup 6 0x844a2081d4a89300d419f8f0aa6cf0b041a546d1a6ce1b4436d928ea88f04b48fb54458f161e447fa871f0db60d22a21c69123b1510637d878b0f223fd438f86db068d50fe3468618a72f131c9cb53558b2e4d52a08c67f282132fe2ca858b197d50f6125824914ed50ee18386caa87350e42c7858b198d50e66798595198550461259410a86f17ec37854358b5214b2a19c24b049229faa18c5970b2233caa17c6451525062e03e818aa85b0e941d0830f055950ae2cb859117294d9e37a9366a8531bd484c54278c862adaa12c6ed073d50667fa8849069250643065423815a477a9b3d38110b21b549b354218a0a1684296541f8d1a4adaa0ec5f504a2184aa0dc3f5025a45e219ac3350e7949561228af2a2f345e492a541987ea04b429954178b3a165c66354158b2e1674662541380be016c2994df18d1a37c2a08c6fb2415503e33d831b1f5d334e2c8859719a54ff619c83a6a6db4ff47f1919526d950364308802975304dc2914a95975218fc54a540b8a920ff4290540980be10a2a03c63f15d5501633d886ea80713f470654018b1a164c5ca53ff826e3a9273bc6ed0c5d149e73b8526909b213440143939f760e4c39a53fda7fa4f62898c70722614ff695f8fcb09ce483a9fdc3c509de03a29fcc32f0e0e204a950c67b25414fde3248ae093bb1864309841f13b9405e1d69016a503165c66e5179a2f20d2a706c6f92501211e7068f948a3f1c3443988470f86495428f834aa7eb0d2c1a386e10c1214929f9c6ef074d4fc612593ef865e0d12999d3330e3d4fb611f932ca7d319dc9f44df18066007c6f853eb82160caa905d20b0e3d332e26980e8965f332c33f867d165d332e59e868119954fa633d867916554d4e9a982ac85973e8416553e7815a21bc408849e9be30fc41f18df0a7cb152c9e253e38b36165c2ce8cb6a7c3015c05b53df842244229eec24915814f6e34c8730a7b34f047e553d78a963a929eac6e10a494f4e33c867719994f4611f82eaa72f4e5c24453cf8a2606e42c053cd898e12229e5c0a905d91b663e487cb103a1c7c36c8524a7930f0439a53c7a69214929e2c13d1d494e0637d9098a69719e49c04ea59d4a4d2a9e1c6e70a7d2e965d2864515294f061f484cf09114efe38986791f5d4ef60fd8546a7773f741cf81f7037938361978e0ca58b1c4c2f5867725892ede8478347065e2eda9dcc6490c7a2be29dbc2110416297a9dac5030a7d4e9e2d493a6a76715542ac8a44a763137c24753af814e14b41f18035023614ba9d6c11b02894eae37a86f7174d4ea68d385e4a74f106c296498980c626224a8c06312a1246637a86fb12314e960728170914b22941ea53a3820a02429d0c4e901d14e7e18c83d4a15742ac386539d8702365a9cdc71725231bec9484f1983623c629ccc48f272f0fc41f18610847b08f41178612a5371a6494d5353860a4d4a9cac1690a894e4e2a5854f19494e460b18034a2630cbc8988ffca71f1bac29f538d88264ada9c5c1f5024206f29a5c70d10e61f0c40b934aa5a7134c969848ea71304f49c3c21103a948269048524a70b08448055383875a4bb29c0c5ed23f54dce09e9372a6ff00d41a0937d8a1e1bc29bdc50f02da151a9bcc50f02554dde02f825aa6eb3f8c29f537384224dc67fe921b07a94dbe1cb8734a6db123c1f7853ea247007c12d43d3a2460f4a9b5d1e7201242326f4cde91f294066197813d20323e52449c8931f294da620f82530c2d4d9e7fa8346a6cb1bd437c8b92a6c707b4074536180be0bb29afc13d068d418e0339062a3f71c4c8fd535d8a92152c656535b841a28ea9acc25b05d94d5e2938e7506954d1e37b9346a6ab08440e7535386221b2a9a8c235061a0aca9a7c13d04223b1a9a6c11b02994d1e3898677268d4d2e29193498dc20d1a8f9c71723e54d1e2f591fa96cb1c5c3898b64a68b07b410f534386f6373a99cc5490a962e1299bc2111d01202e25f880a8943167425051a983fa46a23d4c1e30f513c062698f0091cb1c8447253278a1627a2931c06924c548c60ff923090ff07a443f51cd85f64732852c2ff21493f7e1408fdea2df1bb48b75323820e087a49ec67712793ca60508f289dc71a2c771530580864cda4cfc069133d3e0e22c8f829df3163477c52138e52484a96bc1e525ad4c0e38092baa4d7130c935525d8612497214ac2fb0529222607b8888a5cf12fc443488583d62212441c2fd110538be0fc8e2ea4ab19dc92a5245862a4912966c0ff016d472e0f991ca85bf03fc16f487780ce21da434c0ed10d13eb637a8faca3b71a1c8ed4e1f861e387a952c71725494b2602692c88af707e42bd514980aa45227f8c6651fe13e961868fa4a50f189439c524f81a6035415680330911490626c831101d148ae37d871710b5471e116826ea36b0ce41b751b3860e09d28bec02f0036096a3ffc7ff00020034927516f87420e9c1d48ff0a28308b413951298be21a1c3094f3d82f63cf2883c0f50e7143c681c8080a1730f6421a50af81fe02ea80dc2b721e11ce68e387389fd308ac9664fcb8a16171c29f4fbb8b8e19727c5c05b029924f61ff92549217242c49e8f049f1316942974f6d8bde18ba7b0cb81027a323a79cc53d06e53cae1ff83fd15853ca603680f91f953c9e3b9815a9e4703e48da4f1f809e04640c781469e3b) (ReplayFast.packedGroup 6 0x410e04d9042a89b13ac3548488a6cf4d9c93ac719058a49d4a26536790a621643f48ff526ce0f5281ec5a520791b0e3618732aaef08fc14682e2aaeb1a34ab9d4cd204555c609e908eaadf0174212556d8212422aab5cf111fef3fdc84744ed8e660c4427683a3024e06f24b4c133251d1ade35b8968aad3170c8ca48198b2213f409a852310323c42ab3c30b24b14c96108932499bf4e4c649855519bd55960298092aac7028405384b69ca7028c05385849ca33e0c7298e50aac305b47bc555f82da150ca918540aabb05b41b9555baa1a4df2359c6b30c5d556620d8610aaaf17cc2078610aaab16342cc898eaaa7186430985f30849500e2c69402aaa31bb41b8554f89fa1492a44d4890b261664640548182ce06a25e3cbc7290155361d78344847b08f4159554b83da4092aa4c2eb05da0c9c15942c9851e0b22983c5b90cb93abe7578e19260e37eaaa3c5031e153a2e745908ea437091490d5545881e141c2994f498d5219b27a2c0a3014a0e92749ce931e920ae47a2552d814e54b21d0c1ff0741550e06680d90655550624485f3241954fe1b7948d070154f628586f0aa7737c42444389851e0e22a5bc0d1296d54e602f8610aa6f52142a5854f2a6b328ca99c63f159152ee3768231297554c60fa812102e154be147936aa3a700bc8e9552d87c600d2a95c3e32a53131c2435519aa3230342a78c20aa33152ca8c5391834601bc9c85513aa262c32a3ac3ef090d2f1ea3a8555178d1d1e18d8af0868b1d1c1a253658df64d92a93c169203a0dc4a92c31304e1548e26a844aaa430dd41bd521ba8fa486c846551f870a27f2729c4511ca52f1e5e38bcb0a962f42a87d50f0d955476a8686f0aa371a0416652f98cae202a71ece3d1c4a4be47a055198aaa3022a8bc245211954560ff8544aa272d9c1478bacaa232c842a58b1caa1b0ceca86511180b24442a7fcb291676152459a4e3da9fe38f2a87c4cd09f1543619e8034aa17132c27c5509862a09c2a83d5071482156464655078aa6152c52155058df2540e2c99501a11a19e47e754b98da61482a41c5950bb951cea4194732972338240dc679103553fe14282791c5553f695a94fb8a1e0cf437854f9952653de31e8a86a9eb05a44f485450a1a112aa79c165034547ce37d91f2a90352045ef5477a8ee313c632854918e151dea3b854f0a96311a71ecf5125f238f2a78c34322091ffe03587fea9df05bc2a354e5823a047c37849cfa9ca3d441418e3c87e714341f948cf919e18fc4e749678c7e259aa76c1230a8553ae11587a8a9d32bdc1308d04a9cf144c2c054e585020a2c71554e3802e009c0368073085611aaa70d4e10a9e154c50654e1963a156c50749ef8e0a27ba253c4a70e59537e27e858d201953762a191890a7d536e52e858f149d53661e09022a9af16fc95f500da01a2202a32c3ff28c953561e194d38d721ccaa32c3fd18fd13b61e19465073d137627684dd01d1534619794d0a74b52cc9d254d1a9a214ba954c6f72551518e389858f28c553460969006a9831bc4783c5f91e0d4f6e2a98a04a613102c29946df8cfe1b7a4f7c24b0cfe1bdc98484fb04960cbc1a287c7109627bc30646df8dee092c36f8858909316b49ed46df90923fd41a58345025a1b7ca608532a99f19fc33b8b42a99b1ac495f91650d95532e413948ea2f3173c398451f8c6e191457a451b8a3e146428d9178a99339d429254c7a01a1f02984c32f26112b5656a858f15d55316125831b0591530e2c98137266553061fa860c8cb717ac32d53a1a7420f4267ac7150e2633d29f4d0132743486c1a347798f861de221fc5cf087e151226dc4db27414b0e961865885cf01cc17352a984964aa27e8d3ef048a2bea597d3e9165d24f638986f91fa224f2a5fc055029552f618a92d8a977184402f8254a80b1c4ca0254b98aae3252a5bc0e509f152d6286843b07e552ce268848aa963143437854af898e122a7cec1ad1f394036413856e9d3f0fe42a4900d1d3d51a62d69468a95b4ad430854ab86ee1c4215dc2bb093d52a62688488a94f17bca4e54a5862a09baa51c32f200d4ffe2a993fea94308fc30a549f8bde1852a4ec4430c5d526e2b794998b5a1cd2a4bc68d2659525611f94938d1a184a40dc4fd08e215241fc85210936203c40d54918b5a4afa9f6c68d27d9523e27e8864a91b05a41ba4f9d89fa3e72a45c01d0066109277fc6ff1dfd522663e8595191942663d987cb068a1b6c36a9098a90b521431e863f1589520ea419472a90f152c2a7855314855216648864915c9520e2a68551194d52065f5854917a151fe197870506b151dea3b8c5ca8fb0c6c1e7547b8c7e2e0aa3cccf309fa338299cd339170a2e842a48b92a67351e499c855516f551e65bf854f171d51de2aa8c42a8eb2f642a78bcaa8e7298c525854914b551c6a35839ea8df0e841d180a528d551b605180a5074551ae19f83410069401e37d9006a74b3f8c24593a50a8d51a61d68734a8cf1c543898cfc8f6721ec3d953b1a76212daa32c3110e65518e44088271f3951861f18488a8bf1bfc19f85f50de14d269a4856ea8bb517433c867b166151765a1868119a1516e1228344a8b30c54319538d8d264e32a2bc23304a9515619c83c10741514e19c83c1073d514612293eea8071c54a01544f90a651363f483d4a897)) (q (ReplayFast.packedGroup 6 0x288286dd40d086d140686d95a8802b140400a5677827a3232b3ac4af239d451e37f86fd228d59ce0f382d6ace31c8cb37c2170b821792b26c6fd0e02593464a566da6da15fab35c6b721fd59a62e79194ab7b438cb2586e72b7a03a2b33c6fd0e024ce437f94ff04965996673935d1a05597e2a7965eacc71bfc37e87012cc332849ae8c8eacbf155466d565d80a6443ab2dc6ff0e02443a871c6e721c5596666e855914ad595e510824b14cd59562a5855314c1594e37381670a8207cc0d156498dd21c94b24564b8dce4c2ab24cf45035d1ad635a863093bf232c4ef964b0a9e232c37f9651027a2a44b2486371525594609e8a86ac9f119c964564b93be232c37e813d152d277e46589df0c761914323964f2c965944b24c6e5088618bc373853f09b2150c0fe86330d6a13d4b2456518dfa29a409b8baaac97232c31d86450c8e593c37f86fd0e02138c27a84e729c6592c09e8baaac971b9437384430a8618bc319816902ce592ab27c6fd2c9b04f45c2564b8d6a4a624efc8cb0dfe1bf44ef854f228d277e46586ff0dfa277c8a3c13d174d277e31f89df228e110cb2551478dfe1c047b049df8dfe1c047b086e70a7e150c0fe86e509ea132c4ef91472c971bfc37e870109e2579a4efc06f0dfe1b94b2480e90c66277ab24c06f0e0203a494c81691141232e37f86e50dfa1c0437388cb2c9a26b467389a90c7e19246718c8f2c92592ab26c6e50dfa1c04373863b0c8a191c67589b71372593464a48cb8dfe1b9437e87010dce232457188cb15d2190c31b8ac515ca5936221964b8a8618bc29f81fd09b21ad427a80e8ac931bfc3808c8f0886338aad1c0492b45591e198828f071d591634696290d95590eaec91b30d95590608d8e2eac7f166c80351d18e2e3eba2bcc31325b10fbe1f78579091d053e8e8814f0afd58f611d82aca8b31aec3175147a8b218ba52fc01d228d229e502870f14c6229c3228a5eac17582c8fb563b8d625272453c8a7119e55d2b1cc695204d58de34a8612aab7556c01a556789b2559ab1ac5d10e690e860fc83a0ac67142ca3a56318b4615fa85bd5ff050a42dab17c5032c5b05a42a1562b8e02168439656298e62459439956278e4e1cac17456258a0627a2b0dd1f90b4a582e02e852c9e9317dc7a44e79ac36582c73c56238d261862b10c11b023e1602b0fc6a9237d587605283112ad9586e0e68e789edf3dbc3118f52ac330bfc133528789864a1a98ac03f07b6125498a961781da020ab0ac3110565560638382612b01584eb09828704fa3d42b09cf4705023d02b08c1090bc9583e37c859b10a53ace7598e5ca5074a0c49d4ec3803e024275fce6d1d7e071c7674eb39d66071c761560d9cce397473484c3044e0f642278fe09cf33a1c0e28e78ac17072c77e560995fa2a5c1258a7e960b09141238ba69207240c5a78245161d240e1248247160923a602894568f33240c474824b1359010e02182c10f324c1294cd29901d157fe01e95feac0f0a2c0434ef1807a0202703ce07030e05ec7785605a03e09c2b01c02d084d42de85b831eac030d4c0ad55ff850a01faafec75110461572afdc039010157e62639460abef02b450955f3803657caafac3370715574602f8035081e5742af9c031084d41d67328e551cae397483a8e5ea9e300cc01894f0abe30bc419255ef80a2096c12a95ed8d2a1842af5c235061a09baaf4c04f0295579e67f8ce30a963422af2c10b2bc7119c04855e1a3ae10ccaefc00d0026097aa06d40d0d41567e343959e86bb019c034835cabbb120c8e855db8b3e16f42c055d9862a09d22ddc5bb098e15faaebc5a11f75575609e859b1d49574e358862e965b2cb453955d180be0972596c70f166218fc3228649165a2cac58d9089888617bca0f94970832422431950dfa1be4fbaae7c597252d57362fc84470c65572e37585810b0a0fc4a5455c9907a1772508c4d1090d283eae48a110a96283a59dcb351676153450955c98ab2154c59955c78bee18c2ae2c50f0a854dd67e69374ab87017ca9655c180ea273a883c2f3220d56fe685867d19a156f63b895bb899214fa833c1ed0146042483355b987ba12ec035809f03c21da43b0880d20ba11d40d890a2ab6f0f6c0258740ab6b14dc11d55b3a03e09caad8c0a501420b8c45955af83d20b5aad6c4c125d556ae052830d01d156a625d83dd0861569e0908e2eab4b07a40ae55a387b2113c28e8400ab4303fc26384a9016e007c243559f8be219b2acec6ab0d955636ac687e8ab371aac3364f1b8b423c6aaccd4990bb1565e07a8082ab2b1d4404055938bee2362ac8c59327ad563e3338488ab1b1f54ac349498e2e1c4c4a4558b827a3ff2ac4c32f12d1561e198838a92d315644b45585882a4c62ac1c50b0b8e151a4ebc6ed06e5233e467870f13ad560619b83af06b1233e98088ceaaff1aac8ed51ed875247b246cc68b11b155f63468415256d55ee3169508a39b078c8e642e182ea0b827a4c6851e91196e33b865a99a7166c66953698d2e4da28fac69323e93ca60ff8f289dc70ea4771530581e24c12983c59f260d507634a941ca7571bec9d54ecd8df63b3294fc713253d159638a8564911f0c0c4474767813e1d9a830c06720c140460ec9010a27b0be489e4eab80ce3aaaabcc04708aa0f64304851d08093f863128fe11d51) (q (ReplayFast.packedGroup 6 0x6bc7e486f090ab1a6c70a80db81b6033427c469d812e385424d869b0d39206e49489f48d8b1054259469d819a452c23184b28d37385438789d90936257c4e4858b0e2a025c34e85ad125214dc4fa93a713ca4eac33b938512e1126e3878e15012e26e4494869b09361a7604b84e701b600b495f844a893727d44ec85930df2267433c87310d321a744f88e890bda272439a8471075a196442a881109360fd41ff86c70d8a279430886eb1f9227a40d78d1d1bda25c234ec99d13b225b42c9881b1c691a6e387892913ea1c4c70a89d91372164c37c8173012e00b401585ad1c8227c429b8e890a7a17b44e484fd1cfa3a0c4ce84710cf2394c2b6861d0c421a6c34e882b105a2174407832d1c621c8434691a09c6300b405380a30d963ed47dc849b093a0ffc4f2861924f23c347188eed01da410a741ce41012e00b400c802b0052139c7e94e7d8e1e025c0168e89139224a44fa89f10bda006401580291fa616b434c8e5309ce2672729c4710cf24b0c2b64e419c2a025c72086b11c9717bc31880d7019a408ca0f868d292e1b2c85484630a7a3f0410f81a89c831c3c49489f51c2a276404b86b113ca26e4053802d00320294221898b085215241fe8f871ed2195c7c24e3f85060a2c76a4e15a9ae385271ac443131538b637b92c49c4709bc3184e15812e00b400c802b005213c47e94e1380721934b0b883b0ea9382638b86fb014202948e88f13063208fc1714ded93ea23c433d871313b2272e2cb93de812f1c3c04b40ab85060a2c1448f3e812f025c471828905160a0c06c80cd0032029401580a31396253c05593fd1c4e0cac12a8f3f06c63d1a055c09711c60a0c14480db01b2035c01080cd003200ac94c837b2b823d0477a832b04b64bd405549cb91c6025c144828b139625c448d908d0f821f0c3dc87e91bda382494995869c130e141e74deda6d606c474289c8939727644b8821107aa1fa43e1908d1235247e2cb8717112b0844a27409781b200acb4d80971bda272c13896a5254a1c3c4f888e3129e19044c584f1112a247cb09823f2d1e27d448d86fb09ce505ca80899c912b5a6c04b8ded13961c3c4f888e30c82262cb4796a5129e27d401580d904e2029c05080a50146384c44a84e7051e0a044ce88f11c62388c23896271c6a38b44e4872f0b05272e6f6809701ae00a400c8e152d561c441bb90d1028a272c489896b115604cc70449cb803200a40a2802b01b209c44e54e27814a028c7134e15812e036406680a501460cac70a894f1c4f0ce47ee4e159c4e238c18c8ded12e2036448d8e1513e200ac13880a31c7e3d5c78a827d070a453c8464e3f8c3e188c71dc6c71ebd389e4718ded2d3603644f88641131600ac13880290032247c71392a7029938e611f8f129c4f37b44f880d7019a272c6f3c4f1043d272e05080a31bce4b044e5491f819a028400c80a31f8a450c4e58623123e3acc0e281cb1d0538566f689f10056036413880cd003202947098f731e9a188c7b24dedad361ac47b64097ad365a9c04b8ded2a85384e71d86231c4d38261058df49bdb5a6c34a870f01570284052892f13e2238c1bd891b0e0e0984055832f2d420ea41d682eb06b208fc86f40ab81b2035c1e5802b04ee24bc4b8894f13e20ebc7b74097ad36025c0558dec939739f44e54ded8522347406c802b04ee006412a870f11c634a61bd96129a3b028405286952d5d225672086231c510a4606c80d7079502aeb53969a812f5a6cb4780a70142025c05280a32d621c3c44a892f13ea25c468e8d29035e253c70a83af1c2638e46f68e4b1c7e3824148828f052603c425d83dd03c2045cadc80ab208934a6b4780d9014a028c1d1916f0e525aca68ed69b2d1e27d43898971125e0364052802b014627c413b8d1d1a52253c1d383a32d42246c37786ed0e521cac4788e530c2619ec4e4823f0b22482a694ce15075e188c7164d1d9a52188c68e53378b2e4cdab4fc68d0d95385605280a31c765a7c70a56b3a38e4cb2b58c70f12e2238c49786ff2d66253c1d796b0ad67008406b80db019a036494c80a501460e9cb50837b0dde23a4b0956b18042035c06d80cd01b24a64b5389f106f63dbab53c0cd0042035c06d80d925324bd2b4dd6a72d355abe1d482e8ad371c3c4f2969b13e2036c06c80d70042033494c92fea2df18d4051916f0c655ab672d86091ccd5aae06680192956412ab54c54d13715a9e38789e52d4e238c31d902313e15a9e387969d13e21ac431a862f06da3de2b52c0a501465a8e1e093fc9c4702940518e27070a383a710ce231c4138d671386571c695a8605280a307520e8aa2cc5f728b15a7e1c28e48ad3b2794b4dc63b11c55a66285858693bb1a4c4ee56978282058c0d353418b52106c9a091f4ad2b1c4c33c859d10a55a4e2c8859718555a462cb859118cd0d062f88031054a0d0446c915b1fba134c0dc8486ad1f0294053915aad1b0a941d48ee32d170bac07e80b6ad1317d412891f4ad0f171c398474385a61d0a853d0a710d15a162a084d50a85548637486fd24ba4334a90543d821e0562255c4ab239d091e5478b9d048e2c2292ad43d24aa2ce2b41c169034557f6afe8080ad0311942a1567f839a350a69cc1cd1a7159f637f805104b608bc12b87250e424b247e082e890431fec410567b8dce150ab3cca5b027a) (ReplayFast.packedGroup 6 0x9f4714469b8cfa2c6a341c213114a176215fc053012109669068422829704f49ea9006804300ac00c80cd01b20084384868311360ad4195814b04b2236c13889472d4a095469442599136096415a81af803200ac34d414b91360ad412c8683003200ac0a5869b12d5052e06680d911360ad4195802102960964341968f035e1bd434e864906360afc4598715014e029433d828f0e3e3d8c3da847105924fb445d489b82960964341889b0d3b1a7446d489b8042052c12c86832d1e06bc324889b116e228c44e89eb1296525c11f88be91471a744b5489d8d1a0284052889d07524f4445f489d857e1c5437a8935128e228ca0f893707ea105433c886f103a227245fce272d4234741d683190d3a244c8a8892a916f006401582551325226e01086490d0609640a5889b116e19e434e88bb930e139c4cc48b7ad1e22ce34e89ea913709640d78021057e1a0cb4787150dea226c4f594971c72245a44dc68304b2052c34e889b12d51a76a6b869c913700840d78649057e1a0c38a86f501b2029c052802b014609c4477898709ce244c4cc8f131c1211c413e8f4f070a3c3244cc67928c51a0e010863f117e09643018683035e18f446184e7118e11c433c85ed057e1c5437a885311021fa43f286590d3243fc39988d1075a1f1240dc2111e211a762f786b1257e392c31743d388c6184212cc0211132191445b802111321914052869d1e92237c06680d907a60cac015801904b222cc321881b035e029c050824b1d2611c4273896c857f158c15f43d391360f4a456c6f51f5d226e0108691056a226432281af0ac61bd40508019014a00ac12d869d2b620bac7a48319057e0ea446f88bb0cee226a44cc0a50d3a3d244f0802111aa06bc38a85630dea028c4b288ad1132250471393fd11d60afc1d6940e9133243446a80190056096c0d780a1014a226490d88eb05c60c640d8958d079d22b601088d5003200ac12d81af0e12036406b80cd01420294051826f06f6584c1958ef505d60ea44a083cb113224b2455c13d27e9228e49a938d128d227649d92832a9d226e8e88899a53a1a720d7c029003206bc0a6802112be226c4af81af025a241c451898f057e008437a968f138a1c4c33c8899047e4cca44cc68d12be0084a4b86191386105444e41af81ae033444c81af1d0a087a454c6eb2ba506be01081af09ce25ec32488cc9147008424d84e7137a190c4bd41af835e226406b80cd23f2087a0d7c899120e00844d081af027a035c066821f1d4a153c278897a914302b409e81d491333a240108899113726f432288cc91333a2448380211132226c8fc91ff137615544bd489b8142028c44d489980421bd4b4789c5057e22644d0489d8c7a25ea44cc13d1c811e6609e963e89371a4c4ce414b9d12052a1e9c3d30041052e44e88990296126c0108029003202940a2890d0f3218dc7a48912913b22640a5849b00520064b4781450f33241c47f891708e21e6244cc14b0936008405080290032028c2758899028a24242ac889b92163afa448c59b0b3a165c4c684eb13491d762c7858b12e613ac4be414b8296028c2c480a7251a0afe2cb8591250a13ac4dd414b8936008401480190296257c0a28799057e2274347899d09ce22a4321889a857f00640a58029028a47e415f468391be5a3c46a42bf826600840a580190052051424d87991142224406680a1114622ac10686d11cb20afc24b88ad0d061d74434904b1be922b600c802b0c06181c12d8ec09157008405289d52d1e3d244e6863713a5228e0998e31004122864af8021265222742ac91f91376228423889909143008405288a113ea18dc4ea8f4913a52286b4791f70b4a275244ec021014a228c44e8471115a5a3c7414799814e02840518e8d1c2a39fc781414b803200a40a58e350936228401086f5014a224470a8e7d1bda18dc4558f49136a1c4c32a886f200e216440e8331065e3fd49fa893b12460d2c7138798915722ac2a989b29d0722a47a48637115539f6051849b01420064014814b11423afa71ace350042126c00c802902965a3c45086f51c8226d64da85531159390670a88910d1a1c4c32a886f200e216440e86e106620cbc7fa834b047e18641fa852512765a944914e358042126c450968f1c6a3a944da4e35803200a40a588a11c63385444886550da1385605380a101463a3475e4ded9152154c4d649f5a3f227324cec5a90836558a4c9c0211166191431f88eb292e23ba4b6c0211326191446348558dea513a40dc02113061914461469d9ece008234dc255292d126e06b80cd04310f4e4b28645117d06beaaa89a10b1e263204bc38106e1008606b80cd1c2a1c3c4ec8021012e272410d88b112be26e42a683d3041a06ba1e9c95f005200640a541af826a3b3a04bc70f10361c3c01088b11c2a276410680d7019a086c04b8471133a22c44ec820d01ae033410d80290032246c0a2813326525aa47674097814e0284014801901463c0c0a28e8c80431c3c49489f51c2a1a6c24d895f1392267423886790d3a1cac39389d90b161c5448d80970042253c0d889d901ae033405380a312e2087c1088f0280431bec010802d0032028ca3783ad0e5e1b2c4b8831904220f4a04bc70f10aa025c22189f108c6126c281869d0e561c9c3809625035e3d1437686112d3906be014802b0686))))) (q (q (q (ReplayFast.packedGroup 6 0xfc03a86fd00c208b481591c300b653cc1c0967f11b501860eb80d700e201d439287011b460bac0c382352bd6020401a834d0e9601843b6814902ca056c6b6480b83ae202c84f822d2056470c1a6816f006e016c47580810e961db40ad88ff1ae923ae0c388ea91ff42cc3a5876d02b634e46a8480b83ae367440595eb069a05bc6b6817b02b640e4859480b9b4e1bfc37287250e020bac6ca866d05fa23bc6d083db0cae32ac64983ff1015237e1fd86c700ca1bfc37286fd064e1a4446f807124f209c493f8da7006608946ca866d11fe46646cf861f129523fe3638da705fa027415a84e709c64f344348da103ae195c25f908491bf1d6c1fd86c7064e237c84f82cf11ca25ac47f8025002e470a4b5d19904831bfc37e8241129732c45668645195123fe36386910dca0fec3ad88df059e19b4193909f11ca1ba439284f109ce138c244886903ae22ec37e894b1bae36e46a78de105064c5424a88ff0c6e2b724a5c94b11fe0a0c6d88d3f1b5236d417e83db092a4be24a5c0650c4236dc69f8da91b6a061cafd82fd1e9523fe38086f315ca2a4c57f8af515b22ac4389950291bf1bfc3808da71b263674310828315f22b3457284e707fe2b623adc3fb0d8e1bfc3728701064e1d6c21184630c5e237c13893771b4e367c6c9830105064a1a46fc6ff0e02007484b475f86020a0c3af48698dfe1c9419486910cc2434c0508ec88eb70fec34882b50922139c257892b059e34f401c88690eb61d3c46f404b8dfe1bf4194801b021a45f402588ff0232046c4a5838106f6066c0b9834d12d635b46bc8d8103c241440798fd50ea20fecafd927b1a7a34ac6ce496b8062006c37f870112d643b44b9c4e7085125ae025803d0dfa252c1bd834d11fe0e040b9819b0236046437f917d00360ca44b58987051225ca4b5c0f301da34ec05b84e712d5261e37e804b0dfe1c044c3898d09e20a243048ae315fa152c579498d8dfe49f24c3c6fd12960dec1a6838102e623fc08d8119009635fc1fd8d7722023bc24c0cac50a962b224b9cd7d220635d24b5c6ff1b0249f46c5494b8096006c01180290652252c330896b01da350c26f80b692d723fc08c8d7300960ca437f917d1b2e252c01180290cc225b46c3817b021a444c4b5496d89ca087a4a5c8ff0e02252c0b9814892970394025802300520c9c01788ff02321bfc8be8d97023635ec4a5925d1b0e03cc6b9810d226625aa4a5cd730dd20dc46e3826f1b5a09ec11390a491ff1bf44a5838111fe373a4b5c3fb1de1252e0b988ff009601d437f917d021a368c01e8941069a05840d38d77128e05547ea875107f60a240424947869a031405f81e7232637441b18db692831bf49a148ff809601d401180290dce277c46d965302c65a1433048db8dfa0e046af415f93be357a025c3290036012c47f832702bd1d062e8854087ef277c6ac415f8036024401180290dce119c27180e902be150a120c2410c42188c6ed42419b72187c6d9404b8652006c47f81730dfe45f4086802f064e346c496834d02c234543638d31128234640ed81550eea40d4025824104e2347c310827d25d10906372949c80970434194801b11fe24b40b08d1502e60d3419383fb128234640ed81551faa1b1c03386ff22fa346c01880290dca1bf438084291a4e012c3048b81195a323c5658981048218fc3a095b719520fdc696862f190621c425488db1a212506363802300521dc43984937833634bc4ef8d12925b1bf41bd8d2491ff412c48648df8dfa0204041817305124e7246ad65115890fee1fd88d511be374c22a8dd491bf23541fd88df089a1bfc37e870106521a4475d84231f6e137c25788ff070224ac86981652cf524ae37f87250e020bac4729408922749fc93c82ea91ff372c22c8d2491bf1bf41bd8dcb1b9211647db8d2491ab0fec22686e50dfa0c9c36388d506f63724b2d8fb9003a388a46ac327004221c446a83fb089a237c693890d2cb60174b2948df864e0084438846103ae0d341fd816f11d635dc46f815a87f7117c1fd488b898a222a1fdc6fd08a20fec1bd8dcb11aa34921fdc45b08a237641a68021064e1a4446a86c710e223fc486816507f5243637e83811a4923fe69886ff0dca1bf416982db1a4219b468d860911de34b432b8afb0c92342a477c4a927812396019801f11c923ae37e81730702373a46fc44d056a118446f8d4b11a2375246fc4611faa1d443b790710dfe1bf438080ed007221a403f859d0c8e19241448ba719ce451c9ab43fb82e6075c46a88df02b60fec22f8d1091bf117c68a43fb808a0fd446a844d0dfe1bf43808329056a1dbc83888db11be0fe41fd8ce70c9249da46fc0af10d203bc68c82172295236e3ba88610ede41c407280d700e61c8c1938691056a124425b80af10d21b1c90783e90182030c0778d310c361a8468c864f0ee207b493448d5889a0ca4048804f00a623546b189df1ba92356193844d0652116c0488019009e4b244388d4b1ace438c0e68d8e91a30164b2d48cd85fa48fa463c5971bfd230e35495c6917f22fc141827d1c4922fe7a082891c5522ee7ee81f7073d22dea5d8256916703fc258950a914b2294106820b15752296502821113fd1a7634e8df89147049c0dd469d9c7e0a046fb40ab8d3a02ac710489d8a3a113c520489b8c12323a34ec2870512) (ReplayFast.packedGroup 6 0x1bf40cd837b06c60d9c15a89df1aee16ec6e88067021e21dc16982db25921dbc6e08da320ba027411482fb052e011c39d83d70c9e1b1c27393cd1bc6195c6ee419b80c2066c68f8db71b5a46141fb419b83361bcc3b8c0610eaf24340b4892c8de7066c194808d049e065c6af819b0652023412781970ead093e37e83810ee1066eb3d819b00c21ba437e8701049e0e041bd83750de634440e68d131e1e01cc373916513d11bce37283290d8e132423386310122007c22545bb9a9607346b3424f80c21ba41948373125a350c0e68d5f0483013caf1419b80c21ba4b3d819b06e6593c496419b8dd20b6c16980a100c21bf4193838106f605cc1ba819b10e207dcb278d151a42345c13e91168337346c8c281559b46277c6ab406182aa03cc12786fd06f6066c1b28363069a0e040b9824105a6018402583fb1de21d2c3b6904d0b76464c062827b21b2056c6b845bb8e0235bc43b843d1ab1055612786fd06f6066c1b18155069a0e040b9824105a6018401e8d851b0609ec86c904d0e961bca0cdc1550dfa093c1bd838104820b4c030807500961c040cd85bb087a068a2ddc34d02e606441b38d551ab635846ac80f305f6464a0cdc1550dfa093c1bd838100ea04b4b4141558dfa093c1bd838102e6090416980a100c2012c3748329056a066c0ca8155042e16ec405837509ca4332405c701051237bcab4925c8b771c8c3738d5b1aa2202c6a981bd0b76592ca90480b84520d34828876f0eea417481a829510d1055612786fd070206540cd837b069a0904169806106520ad40aa8d671ab63544114880a90d335841b1919f1ab1202e991934503ae07c46a992611ac21dbc82e829482ab093c37e8381032a0dec1a6817304820b4c0308329056a277c6e08d770452043c4a381550ede4174991934503e235fc14a8dd0849f01841278869043a13c44054869849e09040508329064e21a487281ef12d921a6380804b048210f403a81a690171bfc38084eb084649f46e4424f8482012c380824f297e1dc646d875793be373a127c061051205cc6c380f300c209041698dbb045200f419482b500fe1d343cb824f0eae18242578dc88eaf473c3048dc88de70fec042460583b6056a120c6fd0e0209040b983810292232a120c3fb0dfa1c041948241070218140a488da84831a443928061047e0bac052804b0e0209040a680171e5a45948d1424187f61a443928061047e0bac032804b048234d436380ed2bf635ac3a586f31aaa472c39846f38132071c6a9925f1ac20774181884323aa13146b28e2f1ad109061fd86910e4a018411f82eb00ea1bf4194860506f61bcca7986c707f61a443928061047e0bac05286e50e020ca419388710c5e244c12084e321a60a246f742418dca0902379c0a506520c9cade46059a8607340e586f31b0e35ec0f68de680c318143ab82cf11ca1bfc380869100c224ac02f84e708551d6e076928a80c31bfc3ab8eb90c0a018419383fb10161d6c3638d4f098a130c6a68e0b0ee11d6e1fd880b0186012c030875711aa181416788e5056a1d6c9458491279a1b1c8e588691bc213146ef4869897e12546eb480b8c0a1d5c16788e50dfe3ae403087230dca1b9c19483270d22202c363866d10d2352426393cd091e139c46f81ed03e6160246fc6e510e24334120c62f048121a63638d4f059e1a44372866d1a821bfc75c83270cae237c4388d470c5e187c93c89e70482138c43448df83e21cca405c04b0eae235415a80ed10164a2a46ac6fd0e0205cc1c092471197236c0c28dce901718143ab82cf11ca1bfc75c80650dca0c9c3488491101635046a286c7013a00fc3368d4f279a0bf46a483db119605cc040874b0ff6210c91181d710e2351a465c6fd0702350a405c4910c0a1d5c16788e500c2012c37e83290eb64f3440584951b7a1b1c6eb88cb02e60e046e448cb807202043a588071199202e01c809900ca1c046df86c71bc20bf4405817301021d2c4218f8b03ae359410f84f10de5202e37e83811b991d6e16786e50d221b1c33647578c0a0184032872506520c9c34882b505d634f4052809901da00e41fd875702e60204945874b0d8e1d6c8e58da71b3a369424a84c51b42131c8728d6d03d2210c18183011b36364c0f8807124791d5e37e939c8de71bfc380964d1ec2191446a46058eae0b6c1698d9500c21b9419386910d8e1d6c1fd866d1b4e0bf43798d9f09861812379c2db05a6365405087230dd21c9437386f28eaf0b6c1698d950142018439186e50dd21c943738329064e1a4406080c30d8e0fec3368da72cea1814379c073099221c4477877124ba07b445d8da10afe36946cd90bb1af118166ce86c71b4e367c1ec92230c3e431c4014061864e018407980ed1b02427c69d451980ba053221ec0550299018603286e5064e1a44363875b00c236046c5909f059e00fc4728d850cda363c3638d9105fa34ec6c58d0f07f61bf438086f3063210f43ab84eb28ee598c46586050a32513a3abd3cd1b1a125432b8c86887b1b1c6c886ff0e020ad427384e3279a538c4348d8d03ae12fc24a875680c31d6c1fd86c700961b94193869111be186c318862f00e21324434880b087a01846ce909f045a470c6a2805b039a358a030c1d700ca1b9401f806105a60b6c6ca866d1b4e368c17e88ef030e36847a5808080c3)) (q (ReplayFast.packedGroup 6 0x3cc0eb845909821ffc18182f51ce21a7e3638e6084031a7c0eb8de501360804734861f098611641ab8763051208b472d4201840605440d682011a6a22ec08b869f01c637943b184bf1cd635441f481d701c603740108de51a6a471c1a6927b1cce017c7dc952d2a1a18ac9be4763822e026c0eb80e30ec51a7e07280d101c603746f280c105fa0c0c17b8e5f1cca398411a92b903f607dc72c8e551cae05ec34f8d519cb600f414491031a9f0d34137469fa0560efc155400f80e60084074923d06260c2472f8e5d1cc20274115800f01ea1a7c979488b83e207fc72c888b1cdd185611a822d062617ec00e80911a9e39a423286152d5a274c19589c49a9f17ec217862e9a9b138c8664999804235247328d4d1332397a6a4c2f5060635226a6c2f105fa35267308e71021613348664d47860e09c40818307004201c477a95729a8b041c872484d9cce0f644264d439cc6067c8cb4d4188ce3b0c7da4d3f87d6112a134c44d08be112c1f08e66801f008431186211cd24484738400b870a06ca004c1e700ce0d4c00490790fa641fc00782688013002400590809a7b472c72c4d3b9ce2130c26284bf1cd239bc7358f490b8e3f8a69cccb31a0e15246764d3183b60774696ce5506da3992695cd2b020a3792695c62d1cd203ac01e84590512020c3a9810b0f7e3984190c2f1056e0c82694d0392161348617882b7222a428a68fc46101ea1d2cb0381871a3b042472c4d19889a03ac08481051cb2379473681872c0d343e73190a91cb51e5e32782b2849b0c040828d0f1a3239a4264824d0c423472126c06d0f3a1e8482e87971faa056c82f83530006045c9178e65014615ac0fb923d1cb603a472f8309049a398268ed2e90ad6396a008c0110026417c3b982649a33343c08283010c4a130c68b926d11ca10e47358e6707ae131c25180531c9d345e40088031faa40d482f800f04c9343e226846708d239a473383d9098623947f08801001e447259dc06d1caa076c0108fb71cce30b42338e690a8a0a044728e611002459459d4c2d820a15ac13e8e5a96773f54b008e6494f301b408180e8941f077417a884293ff027417d907893eb065473149eb85e60be473090d71cbd2786882922893ab398c1b38e5493a708d411682e3003a57924e6c105003a578a4e2ce5f1cb6398417182b7050e29e24ded2eb1f6e399a4dac3671cc5213630f8e672d5a1144911884d0c9526ce0428283051239744cfd1c71cb5267626883ee933357ac4c9c3631cc50afe1ee83db1cd2399c23282be93230274997498fa442395a4c6c12124bd217e082885f089a15aa42fc30109861894140898710be1a924c3c625098641dc83f843300263aa24b6c4a32bf10abe07b81df055d25ae0368105125b00848b1484f925a397c82d87a5109e1a8432786571cd6252e2be8fe2925b13540ff806d247a040472c81db12591a7e05f86210502416c3d2884f0d3e193c32b8e6b12963f8a34fc62105e61a7a157c62105020bcc12f809d0136002c72f8e571fbe09941cd830f056a1e94157884f126f193c350425f85e601a412f90911d3240c4112822b10c2396c15a8e5f0d42387c90f8fef0c9e0e5ca16475f8c4224dc3af494b83ae031c4b581091cb207640ef894a92d7133c039862105020bcc91e8e5f0456416c7ef87a5209a0adc427874b1cb61a8432793c10946399c8e0911f1bc9252e737857d1cad251e72a853d1cdd250672f905b0f4a213c35249378002002c81b492d8a7a39523d1ce55249a1e8a495c0771cc5244e22a8e6c921b065c441cde50af3115c736407780ee39640ca925080ef07640ef81dd1cae39bc73285391a6a01dc2bc8e5c80ef14f477b8e5f1cd254c40cb8de51cda115c0b980770e5e39c203bc07724d6001c8db407789861894115809d060201bc0348d351fc210cc13f827b0ffa200c83b88051cc2396c81a875511060d3403b9079121a05cc0ca91b901023964733803703b2077c0ee8e571cde399405181210a7208cc9189105006901de07980771cb2267c08690f6921b54c472b81d92192396247fc27d1cb645d473148eb832e398a472c62507b2130c21c424d84520adc12690a311bf47a4ac348dbacd203a20cdc71303352356a399507290e156c2aa8a5290ef58d41e48876919739e475b48bb8a6e407a43bc62d2bb121a679a8e1902fe3b9a405c17f030a061c75647718dce150239dc50b0a811bce1d488ba8d67152c09e8b708857319409e8b7687f7283c59d43f7aa1a0dc2127c167034d066e38a87171859057e1c2829a80c300cc11c94930855012e030819b0096243468c893700c23494025c04b03361bf40af8381033e35544ef8d8e82bf373c0af804b8336012c3808329228657a40cc8d8683370184025870103360d3449683f7049d0b4e1ec9222849f1bf40cd834d06f6357c4ef89408337012c0cd82d307f61c04af4824e87f7066c169832907f602342ddc15f1b9d110622086b287f7080c0cd82d300961c040d283f7809e0532169c20300c224343b881a88337066c101804b0e4a1bf4348838106f60d9c1b182d303460fdc811891287ef1c0421e42d38dfa0dec1c0819b0dca1c941938691230a0b4c6b386c71f6e0fec6b1802107ee244c317826b08ce21c4af796711aae1824b3143f78dfa0dec1b386e7009a57942a142d3a30a) (q (ReplayFast.packedGroup 6 0x1d2c30a808683fb003472e81d703fa07fc0f98e55046a3992064c0c30192003472e81d7098a39bc0fe81ff064b1e8c73242cf8192003472e86230982099c73781fd03fe395411bc3531cc9085e159848f070645b20afc76d0f4e030c0068e5d03ae085c732815f1cde07f40f98e55046b3cf472c421783e207ec0fb8e591caa48bc0ab415f818603240068e5d03ae03942d684bd1cd60fa43d181f51cae49a4780864f1cbe08ac0af420181ee03d472c8d431bc907260eb81fb03ee0b3c72a4165810a117c22c8e671f7239a206bc1ef03da39548288e56801b003406b8de5136a072206bc61501ae00340f78e5901e601940fe8e6f03f6399410081d701c601fc3a9874f0f7e059413795eb045a397c72d901b13fe398426286c71ce105964da800c81af003407180dd01ae34d401e803f1cb6399c116826f06d605ac4f0400d840239540b28e71001a379411a861507de085a006c2371cd208e40064237839205944e68d471cc2398c73882f71a8639641a6820103ae0d8c73283cd11121edc3ee83b8801b07241a68d431cb205947388e55046e351c73080f7001a0af64c98e64846f034400e8236846b395410081d71bca185410b80f31cda49847ea875108c2021a0b2ce550402038c11a826f02ca0d3411c8de502f639640f681f303e2395c9178e6f1cca0af4ad242399caa350c72c817d1cd908d6068801d046a08de11c904a846b08d46f28e55040605ec0d18876846b08b411a8e5f046e080472c81ed03e2395c1d38e65070a1b1c72f8e5b1cc20b8c15b8a70857b1dbc3bb905d100a0af4112822d046a396c72f8295056a0adc7ff8e60857b09c4abd861b1cd2130422c8436842f39640f88e6503e639bc0f68e570402038c10b827104de059430d834d1ce241443ba8861111d085e72c81f11cca07b472b82011a6634dc11b822d046a396c72f83a7070a27f410b8aad154a165c0ea87910f1e1c7c3f682bd14e24e7c17142cfa45e417a11cc1731caa07241a68d431cb208040eb81a506c6399411c89cd02ca39c46a383031cc203dc1e6832522ee1eea11ccd43034a05cc72a81c9069a396430287750fc615140e4835f06c60d346a18e590402038c0fc8239046a49fc978816525c108e60fc8e571cca397c1d3838521fa08442e08aac8393350c72c820103ae03440718d331a6e34d413a826f2bd6471c30d801d044a08e411b89cd1cbe396c82580911cd205cc22681671caa0b3c0ff81f91cca395c91783a7070a417c54c876f0eee072495d85c920ba20145548aab052a10d427e82bd07be0d42167c0e304de034400e904b139a059c2a2420181a2038c1678e551116080445d826f003a23ae475904a91770b3c4ea488b859e395406880e302e6222c6f2904b003a26d4137488b859e39540718e6311760d9c8e342cf91160b3c6f286150401222e06880e304de0074116888b02e6412c45d8de49117038c137801d01a20804048846701c609bc1168e5b11160a1c34f488b81c609bc11c862f04e90b3e167826b1a8e39841438e5b00a2096c2f78fb72bdd0b3e6a18e5901a2038c937827104ea396c00e834d209605cc1438e61065639b44e98e690c0a1ddc40289bd0d8e130c73842019bca075c0718d3511160a241458e6f1cb6398c73091c724de0d9c1b1835f069a395473282011cb207b47ff8e57245e0b3c8288f491cbe1dbc3ba83850efe1f8c96b81b325aa39ac2b192d31ce1222e0fe81ff03e639541008e5882cb038c138957b1cd209bc1a6861b03ae39b422a888b02ca39540ad87771faa20143a884352172001c73380851f6e3792445d57b1cd2038c1388e6d08aa09bc1a6861b01a234a44458e6f03fa07cc72a8e5904021814825877700a6201485c8e66911755ec73480e304de1304445816f1ca934a60fd951490ef37940eb822d1cb600f445d88771cca07c40fd81f71cb2395491780f321dd21de6f2822d117608d472f8237075a21dc72c81ed1cae0e9ca8f4877846a397c17d83ad1bca08b445d809d1cb600f403281d701e6415c43b8e6f03fa080472a4877898221dc73448bb8512396a445c1d701c609c4137957b0c360d34734815b08aa1ddc40284368ec720e440046158c2a39640f7924c8c2b061c73643ef8d320d3406880e304de57ac13a822d1cbe396c04e82fd07de222c30a8de487df0d34071826f047209d434c8201139a18ba006c1d70606130c7559063013a003472f84390c3649fa100cde501e639940eb80e301ba035c69a82011ce235541f782891cb6398c11691c724f222ec1af834d0c3618a473486f108b21d8c73781f91cae48bc837927b0eee3f5473388050ea227840408513000e10cc25d923687df35541008e711bca03cc73281d701ca038c0328d351a520d348158e5b007a576413795eb00fe186c31682251cbe1d2c3a7901f1cd20bec4ff87a71e2e13047358e6f07de07e4327815f1cad34a66f280f303ae356472d803d1a5201fa6acc2011ce237940798e65117639a422c8763010e39bc3a581f90eda41bc72b4d55840239c46f280f31cca075c0718e6105ea0f341458d53069a44ec8364d539bca0a2c73283cd05ea03cc8e38e5b007a42dc15a82b71cbe08d47cd8f8d055a39a430d86671e2e39aa100cde501e6080472b81f90d321cda6a8c0f3079a0a2c81983b89177038c316926e8ec7) (ReplayFast.packedGroup 6 0xe0c96b8e6f09aa39a431283dd122610ca23dce6b1ce212e404d82bd00d21da440690790e9e4244430864f23b611ec2b48e6f09aa39a431286a088f712e4018801b08f611e41ee83db092239a47338427089a11946f285c10506021a1aac4b9021a00bc26b84d909a639a47378e6b0ad24b5c1ee87968017213472e80690242395c04d8123057a043401783ad03c61d8c3d687bd0f06002c25c84d709b2134c3b48e691cde39ac406856925ae0f741c2888308f50d3e00682810506398453c8de4801700a4011800d01d21ef43c187630f5a048472b81e3075a213472e812502460434018802f11ca274c1a78e6b12d621fc7e68e5f0ac6002a1a7c0310ec61eb40908e5701360af40f1884d1cba01a409181250052008c00680e911ca42443d787bd0fc21e0c1d6810d005e34cc69a866510fe397c1158385239a0a5437887a903660d541a785e70cf61592332c0691a6a193c37886651255274e3b187ad0242395c4268e5d0062048c09280290046003407488e50f7a1e0c1d6810d005e34d473789d31cd64b5c1c28e5f10fe199437849d39cae25ac4dec48f0912168c2c0496b80d2193c333892ba9d6397a472cd3511ca39bc25e8e6b0c2b185437848e59a6a14f473488e5097639aa472c4ef252922ee29e8e688f7b00c409181250ec61d440908e5703c6026c15e884d1cba01a43d687650052008c00684b901d222ec73787bd021242fc0828e591cc241ec6f248bb9a6a1304734810b234a4b8c68c8e608f5b008c014800d01d6422a3b1c1211cae213472e80230052003473887ad01d603a426484cb098e39a47378e6b0ad21d8a441c64f10fe397a3b1d26d0ec622123d6ce710242395c0f1884d1cba01a404d82bd0f5a222c3b29079107241dc0b188bb1cd223949358e67089a559444148bb8242395c01880230052003429e8e6f110a158c2b48e6b2332136c7df47ad9ce2048472b81e3075a213472e80690136049409182bd021a00c40178d350de217dc43f8e5f04560e143d6829b0cae39ac44587650f0606cc2b18fcd0e6d222e0918121098a130c7378fe71cd11eb604d82bd021a1eb482e87830ec206cc26184bf0ac639a47f18e6a90ff0acc97682ac909b26d443f47dd8c561bc23cbc47b07061e5a325cd350fba39c4261861b013611644958356857b192c44582bd067a213469a830305f639c472f866526f9223e0118029020a4372445c64b05de21fe017826e909b192c177802f04de192c4268e7106060af2426c4cd109921de43f8e54909b192c1778023005200bc00680e9109a0acc72f82fb1cca09c46958d0e909b00a417780230c9600c400d802f1a6a51ac28782710fbb18a4378464b9cba008c1808e71001a13344f5461589a6198c93445c182e64934731836524a10fbe0f5807706ca39921efc4c3097e39a473580a710e10c9672c81db069a0334730800d02f6398c1b18e651a923542167c27f2b2d093626b800d0616008453c42378616422a113c0f3030e02020fec8631cc507267368105099603247348d431cb201b4006802108aa03a40e48e6101ee07f44b583150622399472e8e5f079a30b4311905b20fe1eecaf841fd9cc204147348e711f6e15ac72d82871099072603684cb020a003401080e91cd243341858e5d0c4618d46168acc819303240828ec281931354a9180c9039239720b2c00d05de0bdc0b241c9804201b400681051f6e15acad590cd293e5ab44e2416594f239820afc72f1cc9035e1a98f272c3103266a18e5909aa14f472a81db2a46186c036800d020a0324738896b1cca00841a980e902b60c443ba8e5f206a3fa2064cd431cb239540ed8b3b049900360068e5d01a203246f28d431cb2035c730815f04fa398c72d856b22ea39b40b28e5510023f540e4415f819237946a18e591cda07f43bb815f1caa07260be800d1cba18140e4823682bf035c73080c91bca398c167800d1cba03440fd9175032e399472d904b05fe089c00f815f04c90b3e73687a503fb20140b280c91bca003472e80d11f6e02440fe801f02bd07f60648de501ae398440281651f8220ec73396ad08b6192a0b2c0c91bca003472e844d08ce11a47348e670c4642e206bc0c91bca350c72c800d1cba075c14082f301ee035c226846708d239a4733862307b257848a282ce82bf186c3118fb51cd1035e0068e5d050203246f280d11f6e15ac73396ad287e2b2c22d8e6c8193003472e8283019203cc72c81ef03da07c472a8e571cca0d4c30a80d7214a1dd47ea8005206a1d440b2861b2c310326064800d1cba0a0c0eb815f1cd2188c22c95e105fe39940fe81c92072021a0afc61502bd07f60f881fb1cb205ec72a415f82be39ac04f80c91cda003472e828303fa39bc23080870e961d3c3b69263039239920afc00d1cba0a0c06481d702be11342318e67007e08d4738832505e61a7a192c615001a397403481d720ae026c72b81f503ee0c9211ac28306021d7a0afc3e9001a397414181fd01ca038c69a920f0c36057c733803f08be020c3a5904d20b6397c11a8fe324d2142c0db835184760aca11ac5f70cce18c20afd20f07d2039425194b7278247e498f85f704b103260068e5d0506039406180c91ce207f473784c1097a39a473583e902be113422f920f1cce128ca2694b682bf032473880c303fa39bc2608e6902be)))) (q (q (ReplayFast.packedGroup 6 0x572000c0310992112c2338de508c6399c01f800b249a113472a810d004600a400681251cde07a482f80011faa03ac07a875101d23984042830720910496264807b001639540118029001a049473091650216399486683531cb9049601884c90896119c6f2800b1caa008c014800d04020a2c00081db03ce3964732810922c6003c738400180621324225844d0016395415e810d024a417c8208fd500025652092c00b249901ee264801b024a01ec9d18de480f701ec7308201001639b492681571faa1d44230960683c7350c064817d1cb10496005844d024a3f543a884671bca01ec730924d03c5085e8e08e6683c70804b03415d88c649348598e66800b09fc167800504c504960058e55024a076c72c8d431bca055e0058e55021a49340ac412580163954086815c80f7002c72a810d006201ec185830706120c147388e5d1cca397c09286211fd240d423387751bca49348d641258896186c96587731fd101ee014800d10e101de04e800b1caa0af40868029005e00340f380771cc201ec72e8307024a433453c81071bca39640bd815720c20f7c738862d04e1055e183802f1a9d049603b8e6100f63974183800b1caa079c04e8067057a00bc25c84d5099e135c3b290911cde39ac73887e110c2195c96a834d0d4e186c13b407b801639541a9812480ef01dc72b8129024e00bc69a807b1cba1f740ab800b1caa04960f382bd021a4b2c3ba87e3077501ee0058e5503ce0af4086822b06a640ec3d587df21460edc18d90d90f423f549654077801639540f383ad051a04340d680770366158c03d8e5d024a39ac7f1864f050241d2092c10d001639540f3807703660af404e856300f639741a9822b0fa63e64239909280f7027415e800b1caa079c033828d035a04943b28fd524e22184017807b1ce2078c30d862b247639ac32b86a083c7002c72a81e7057a043401787d302af0d34139407b862a18b403d4125801600bc0929245067a4de2092ce71098a12fc7378e6b24761bb47f34077801639540f3828d013a019c15e80310f021e0c3a790650eca01dc72e812502ae3ee47da8e67238237920abc3151a75049625c800b1caa04340118029001a03a4084888f1cb2055c6f2407b84ee0d347cc40778f0a1f8c3d7878120fe08ac1a9829504c60c6c87e400b857a04340188d350242048c0928e570136002c03b807b1ce20c2c18b8311062a39847328e5f1cba08041c2806903c639a429e8e6f0c2a39ac96b84bd208d078e005807b1ce20c5472e81e30622397c11582bd0036034c1858e61042e188c132421784fe23ac6f241e3801601ec73883151cba01a40908e57062e39941888e5f070a08ac1858e61040201dc073809b057a0434018879d20fe41743bf9079053606cc25d864f042d01ee00581e31cc20c141838e5f1cba08d43ce807b0c36416c47f82831bc901ee11a879d0016078c73083071cba01a40908e57061239941828e5f070a08ac09183a700ee026c15e888b0ec20cac73486251d5223fc7318de501e601ec72c819514610cae00581e31cc2048418481230d323f9c39b42358242395c00581e31cc20c2473283051cbe0e141838e5d045601dc07382bd021a00c482e877f053606cc3278657042f158c2478e6a83c70494091802f1a6a078c72e82171cd21f740b68272842f078c72e8201042e37941458e630242395c0918125057a00bc1b3864b04e5085e00580d3003623aa0f1c281040201dc00581211cae026c15e81e31cde131410b8de50c42350c72c8069040242443df89911cbe0c3c4448e64842f01dc11a81e588c239b20f1c88b00d2080403b800b0242395c04d82bd21221efc81a81e31cca07946f28d43111239620f2c07700d2048472b809b057a41e429e8e690af2261a0f1c30f1cbe08ac75488ba80ef002c07380d30242395c15e8023005202fc0f281d903c639bc72c8e6522c6350c92e83131ce237947308e5d04fe14f47348579250d002e0148023001a01dc0748d1d001639c444581211cae076423d832b1cd6002c73883550052008c006807701d203ac4268e5d00d2026c15e810d006200bc3b290910f0621844c886a71cbe193c10b447b801639c442686211cb90cae0058e7106aa00a4011800d00ee03a4075884d1cba048472b82bd097e11ec7348625021239640ec832a88f7002c73884bf0052008c006807701d203ac4268e5d00d2048472b809b02460af47f38e6f03ca11ea195c9132bc1002e0148023001a01dc07480eb001639944268e5d00d2048472b809b024a048c15e80311a6a1cbc3788e6f03ca0cac73584bd08f715a43b288390b6d0d560148077109a0d3c72e432b8cc626f203bc00b1cca213472e8121024603541aa807708f60a047308e6322fe3f74195447b86aa01dc72f84b901aa002c732884d1cba048472b82bd0052132487c84cb1cd239c4737862503ca26421aac0d5001639944268e5d024204943d684cb098e161c1aa8e57098e39ac2658e6f0ad2132473886351cba1324734862515dd0d561418de52306398a03bc00b1cca0d54731836500ed0d5625c884d1cba01a40908e5701360af43b290910ed21e0c430880d06aa39c423d84cf09a239a4312893726d911ee0908e5701360af425c884d1cba01a43b287830ed220341aa8e7120f241dc0058e65021a00bc735847b0566) (ReplayFast.packedGroup 6 0x1dc0ae8e6080ef39740348e71004201b4006908b050201dc734862300d239c46a18e5906220c5c72f8e6502ca416a0e4c0691ce20084036800d062a04140748069099a39c203bc10500d239c41268e6109ae00846a18e5900da003407482ef062a0c4418b8e5d1cbe3994140822b00ee186c1328165a0fe1eec444406980d2186c30f8e6900ef04146a0406980d23edc73681651cba01dc72d827d2c1901de0348e6909863edc733845107b210cc401903500ee059472e830103c60414010806d001a217c73081c91cbe416c47f8e5506a6399418484e301d1078e082806d001a099c7f482811cbe39840e4c4e321a505960b285a700ee01a473484c31f6e399c22883d908662014082806b0042350c72c800d24fe397c17e81c91a621da41008d4d1cc1072693f8e5f2366450473082e31cb60a1c15b8a7a82cb01a434c802100da000431a816500a208b401a85f90c5d059634c80690c6a01dc7db810500da0034a4f816509c656aa0b2cfb72d5a01dc0828021001a35344e2407780d239a47db8e6708a239b426183d90866200441c81051a86396404a8173039239bc0ef85d50b6901a6264802100da000403480771cc20a041438e5d1cb60144116803507c20fb4af7407780d200840068103219a39742338c2c80d3008400680691cba01dc7308103219901de0348e5d139a01dc737810508ce02540b981c880ef00840b28d431cb2078c03b8e6483c7131444486a5100e1eda034c02102ca350c72c81e31cde077c1128e65055e3984100806911110abe0f18e6f098a00840b2806d001a040c8698940844b13140108d431cb200341578e61061229e20f1c02102ca350c72c81e3018e07740ec8e65109e395a0f1c02102ca0afc730820100d20d5472a8e6d08ce078a034c069004201b400087bb0f6e41fc8ea826525d239ac1128e5b07d2014401a42bf80420594036800d0206434c53c8e5f0612416c73287a10fc220e415f83531cc639540cb8262857f416c3d087e10f3a20240818001001a1e7c1dd8e57070640942b1857d1cd612fc15f888686ab350c72c8001111239947318197210d0d3e0f481eb1a590cae006810b21990c960bd89d484ef034c9378e5b0ea61efc3a587a704ee39941958e5506ce0c92195c74b0f4e09dc73280d324de396c3a987bf0eda079c99d83259f1a397c084901b1cb109de069926f1cb600341b182771f1a08946908e5e820f00f407582270106396414281071cc1001613f82f304020004006874f20fe021c0028173249a0d340b842bd9caa079c3d142378be2185a0adc0f31cb227d401082011cc2003403a80d710e239a422c80eb00de08dc738861f217e03cc72c8d451fb614fc27086eb0c5e291a008d24d1caa00841008e61001a01d406b88711cd2116406180bf0182056c73790bf099601c472e834f0c46004468b843282b7493472a802104023984006807501ae21c47348459018602fc0ad829b086e01c43118e5c82b7116440088051faa1d540ad80df069a000c4d940d79bca0804730830b060e0c147388e5d1cbe1884141905b0f4a201406b8e6908b249aa06bcde5040239841838e5d05060c2c7388621060a397c82d87a110721f841848e6501e6396406b89f504c7000400681710a7a0d3473792d5110a1e7c1c1856304c5035e72a924d040239841838e5d06123994141830b1ce2188405f80d68537003407580210402398411b8e7110e203a473484c704be0f7473542958ff656a2131d0251cad097e22c92228473003403895ab1cbe1d2c403802101d20c5473884bf119908d60ef9264842b17541e6821482bf00340108073098a39c40ae8e61097a39ac06184631cce00fc22680830ea21e543a580c71cda55b426d8e592782061c2ea864f0cce085472f83cd227a39920aec10b046d055e72c8de502ae057434f4157804200340ab830b217d0576038815d1cb9055e72c8de51cc2055c25c800d01d2057472e872f064a37940ab817b1aa50576436815e82af0c5418b8e5d10da39920a9c5ad0e6104960b980c9a1a23962005c6250502002a03dc6230017475caef84388003002c00095c480ef0c4c4c9826e800303246f280010c3601ec1a6800b1caa0af4011802900ee39741a98e65024a02fc0f481db03c2054c7378e591cae1354910925d1cbe3984115827f04ca41343a58156824b01dc72e80290016395403d83531cca0af4000861b024a03246f2815d001a08d44388e60846b000411c8627057a049430d80c91bca002c72a807b06a639940ae834d0062006c0118029005e003469a823484730af410081250002186c0648de504fe264472f800b1caa01ec1a98e65069a39c412f809b131d0576184830f1cc2397c100827f132101de0648de5024a01ec1a6800b1caa019c017909b2bd609bc7308e5f062608041458e6503ce01dc93883af0f7e57c2064c0010886057400580c90a1e1502092c239024a399211cc00100f60d340058e5506a6397431695eb1a7504960928de5097200040118029001a0414074923d062e34ea0aec00b04710496005815d249a049211ad37f0795057625c807b069a00a4017800d02ba034c14582831cc2433472e415d84de4122092c1250186055e0f28086824b031c0058e55021a439a000c00b1caa043401884c90896119c6f2924d0002031c061905f2072)) (q (ReplayFast.packedGroup 6 0x21c72d803f004e08cc4f08e6680130bcc0348de504fe0014260800903be3472004c00501d601ea003c001001a001c4da8170800f00140698d3502d2001c734853b25b1001e0b481731cc2001407580d300d23794003874b2bfe267a003c16902e6398400280eb01a601a46f287fb1cc624348e395a91cb639ac14295ff04ee186c21b90b90986399c738896d1a56199c72f4005800a001c73480730022032472e82f300d2379413f820100ca00342648009004203a41888e5f013a002c83c89910e9e186c8e08fb91ccd002e00480071cd201cc264800d004203a418b800a801300247358e71000e39a426480050022032472e82f300d2379413f820100ca0034310800f0ece002e73281e703d6251a004ce71000a001c73480110192397417980691bca09fc100800b1cca0024907844d057a1d7c29e81eb1cdd002630d80c9000e39a40088e71001639940028e5d05e601a46f2827f0402002472a853d1cda39bc0f584610ebd009e000800d02e605c41b08e628017001c73484c9000a01a46f280110192397413f800d001d00160038e6900e600440648e5d05e601a46f2827f0402003425c8005057a4934732923d1cbe002c0138e711f72399c01f807f0e964134310905a804f00340038e6900e6002c25c801101923974179820100d2379413f8005057a399491e8d3a8017002c737801101923974179820100d2379413f8005057a39940038e6900e624b2005c01101923974179820100d2379413f8005057a39940038e6900e6003426284bd1ce239ac18b9068800b001c734807300d2379400880c91cba09fc000800d1a6a00140b8834d0a7614f47368e6f098a12f47388e6b00420fa483484610622397c86c904d0e960b3c8e080371cce54347858fb8800b031c0038e6900d2379400880c91cba08040b9853d1cda39bc2628e710042118487c80051cca1e4c7318195042a3962003c00b018e001a005c0691bca004410080c91cba0bcc13f862303c5001e005806f004e12ec0038e6a804f00440648e5d05e601a46f2827f040201ea003c0691bca003483485790022032472e82f300d2379413f8201250e39c418886231cbe416c3d2904d100a1d2c21a8007059d002e21780110192397417980691bca09fc1008e55004e186c0058e71004211640f184c11cde035c73291631ef24cf206bc27f06a658643d0904d1faa1d2c9658003059d002e00880c91cba0bcc100800a804f00440648e5d05e608040138e710017130c00540279caa00440648e5d05e601a46f2827f0402003431184590b4e441c39f888d1cd639bc0ab80271cbe416c826874b249a021a013d61d0cce009c4c284e729510326064801100d2379406b828b05de0c54738830d1cbe0c4c7328125089a08040348de50002056c0b2874b0f6e021c4448e631cb2218c9264165900e1a8a0adc3151ce20c4c73280691bca130c2628e691cde118c73391c10ea61efc4448d3c824b01a46f28201089a027403280010c9e195c735896d1cce00fc041874b0ea61efc4448e631cb2218c72a81e71086130c73484e72781035e064830d1cbe0c547388011040201a46f2828b01ae396c83e83210c9e195c3dd8e6b0e9e25b410b40d78022032418a8e7100d2379414583131cca0c340388001045a035cae18e6708be470409287530f7e222472c91cb26d904967a4920f159a187c73440d7845a00440348de5051603241868e5f062a39c407380d900e20004735865704724704733805f006a0f841f38e690ce6116456740c980e200348348e6b01ae032473440d780e2003426480d6819301c400680c91cde132c06bc02101d103260388011040201a46f2800d004203a42668e710c3e0bdc39f80c91cc500460088e6081930fbc0f48e5480ef1404041401180d2379401080110c36059403b8e5d065649e40fe8e5b007a1324734861f08b239c404184d30e960a5473540778022008400686210c4639c4734830b05cd00460348de500ee01c472e828311ae01dc008807300e218d439792be802301a46f280711cba0a0c03780111cca0bfc15e4077804201a46f28001001a34d40e4807705060a2472e8e5b1cc64334815822d06ce42a425c835f0022278473380d71cd246e40b983250191035e26a873680ef0724738802100d23794006822500ee397431a815b21a603a472f80d70612416c73287a1209a1f8441c874b049a01a40f28de480ef08940e48e71004201a46f28001001a433425c84491cd2116426384cb133239ac73783dd04be20143aa80772056396c01e8267010a00440b9817080ef01a46f283dd04be20143aa809f08b20084006834f00ee0d5c04280f302490896010800d04c63974195830724f2396c0fe8267044907f60348de5000203cc00881fd1cb1099e0348de508b200f425c91c484c70724738802100d23794006830102b6434c0748e5f01ae0c2482d8e650f4241343f088390e96098c73484c303c5098e0348de504d201a46f2824d810e05cc131924c82b70c0401080691bca003407384b902b6078c112c8711cd1078e22c873882b701a46f28001001a004414d815b100605cc81a915d02e10726010800d02b905960348de505060a2472e92791cb501de0348de5000234d4001803f007a399c72d902b045a27841a6836b10ed01a608281c900d239c4010806d001a) (q (ReplayFast.packedGroup 6 0x1c143e787e9212a0d641ad83d1079e0b8407b879e93273e54449899190e6261e3ea81c52be91f36269848685e718fca7b417d8d3e0f7a08bc705075e0cdc94483470f821f0c3e687b90fd251fcafa909507a20f3c1799011022e05f407b907320bd21fe43f83a90e5607c62df87351c2207c415e487fa9ae21fc4c3498f89321d6a43fc72b02d205bc43f49878b7e15142a084f10a1a46624b5c1b119b204f45cd43d38a8a3f241e948eb91d618424a3cf11173525060d88156927b05243518144926f00c400f814c911f2514486487f8b7e21fa011c017004601b4447492d865a4c0a486d4fb26060514486950c922f245c48a492b988a31240d886370cee479c6258c4d123b0a347a449178c8a19246244915a84e2af2489d5231ef124361f0962e91ff1c94a4b85ef081e53942da48ed83621eb609e87ac91d72514129861891cb5074a5648cd8362531c84748c79f7e51d42a143f781b254341fb48bb96ce04f461448b3968a04f45d9488f829a069a446cfed0a310fde82783f6911703b448e415782ae294409e8a1a910f221c3d48a14910f04cc09a8b5a910b16440e7878b0f0e3fd44139348910707c4b1a487fac2208642f2400b8e6a002c708487787a21fa43f587c310ea265a436ceb50362205440e87b910f223b41c5486b8b3604f4a2083f090d359e409a81331725218e98391af0b721cea430c3a90f5d217e2ac9296909f1c5c1d7910890673fd4419484da03e523241cc0a906320b8a419c42b211e2dda406c3af2be9200e4518ff903751f8e2cd813d25211f8660b854b18311f4e376833d29591ef6b3286771a711eee52a867714b11ede39486108f671c943ee83748f5f1cac32e47ad9fee0fc23d4c13d026628b23d1c13d184d1e861978211027a0ebc9d0465d8a16171c32e479f85e641ca17fc2ff05f63d323cec38106cd1e5e0498eae8eeb142c32ec7750cb91e4e353941f0f0b33a431f8ae68f073ee47bc4781970232b42fc8ca08eeb46bc2a047738d565a1a3b4cb61184630c42fc8c3a86a31ba437783508ecf049c0e047658282050c01a43ef8bee0fba005c109001518160be86048ec7164ca0542c98cf60b22313c62720451d862cb91de8ebf12ec99045df8bbe22ca39fc5a926111ce607695fa8db305e4ad746cd8d0a566a356c5a10d991a9e34391808d4b1a14b0f46a38a06586a0e1c1f503851a7e07f96748d131c04aa344ed878613b2339c6912a91199637d90988cc719f449e464b8dea1eca317c6f90db1189e98094cc8c4b164c74f4615867650da2fcc59b27c9179e32193b8843f039410f45cb81f6473a2e0c6f50df62e6a2dbc463229516d602d90148b6305140a4805d2841169e2be8fcc8af30c4433391e485a71144169456587c2414a14dc6f50a960a6a270c637195d0a6e27e886f280620bc14d856c89b71c3c5d684db0d1a2e9226dc70f175a245448b95731529135e370838a89a3084446344cd8b8e16847e593c10d99124e2e59194891f050c20b853088f716440d8900c88731bfc987400b899a002a21ac701243110ce20d941e87e304f42cd81ce859b02b42ce8fa105990fbe35d91bf0ce61a2c7d243e78dee1be464743df85da0b8c1d496148777104c98c43b792da46aa1c2d1d31f150dbe2a1811929b90d26198834886cf0dc41b983132c090d7e807835886af0eb4afa42378d0e08da1aac717066e21aa1a9c5c7264d0d3e2e3850b219d0cae37d94c2864b191455343218512117c3048e12862f1bb419e833b256a4c6218ac15b0c023fcc968414f8a0a120c0a78532861b104cb114007897e001a180c0d323390b9e93b82e707f22b2a173cf2b24ed0b3e1678135027a287a167ca5702662e42165d4b90e190afe26085d5086220842ae42bda2561cd2061c7fd0e9a10c40618080856f0a24304808526261012157c4bd0baa16ba14dc49321690a5625e9248850307c410f80d3079509de1d482a506824eea134c611230217cc9d842679f463c42132c0552599098e08d81ed0379097e07d824d80aa02da11cc67105d6134c96f4235890645ea112c0510125085e0ff9022842b1a2c15283a905d508061f8848c83fb1a3c7cf41e78cfa19dc66041e58d52564a0f1c6af0d59072620e8ea6832b140c8fb962f0a5a050c0a084472a1a3c2a0afc15f15d6057c4dd870319e2233c322957519dd057e0af90fe82e3082c89f41658bf2111c317415f8d621c0c67887030e0a2f8c8c583c9137e270c27b966a82b700c47744157826a04cc5c64125814e01c418a8cca820f5954b2c40d7814e134492b40c9aa1219b2043ce0710d1020e28193a680f71a049f340698d0202b42ce82ca804f3f3ca2840138d160a9433840118906461a007c7150df2537a006c6ed06dd002e18b925a8013046c0de400787b6490a002c689237d00060028007000201a46f281091cda49340d1846109ea2802003c0691bca001c1458e60800f042c0024001800a042c00280691bca39847368d1f10660004734853d1cde39b473080071cba0bcc0348de504fe001407580d300ca042472c81df0baa08d473585b50b6213140af85631ce2483c35d8fe2800339840038e5d05e601a46f2827f00021d2c3fd904d1226188c1328013086900060348de51cc2001c72e827f000a03ac06780cd000234d40048e6f0a7239b422b81070106) (ReplayFast.packedGroup 6 0xec6a34856e850b1c0c6304279827a0d6c0218c5f0c8a2ae2021c22b025a1bd443f88610e5647dc669813d0f061e140218521036233543228ade8087218443f812d02a608ac39591f7027a1e0c3c2821100862f5c5ed81b10cee1d8c3298bdc8087218443f812d04561cac8fb813d0f061e14108827910c221fc096822b0e5647dc09e81330f061e14108804312821eec329876284f32b7c57181b10cee1d8c3298ae68087218443f812d0456010c39591f7027a1e0c3c2812f027209e466a867d09ce32d213cc1690422218443f8cd30dea0ea415a81b10ec60eb41d887a9047e09244d489ab135a269cb1a87330e6a06fc2d687930fce0f543b08319050a09e405491eb0d6e0b8c04593511c1d1ea63d484fb1f66191431f8ce28f5342343e0882703625264432478599b619145704783827a21fc395812d008647dc0a987830f522f623c1c22b0e2e218443f872b025a47dc669878325661bd409e891f0a4206c41438ade8f0704f4430887f0e5604b402191f719a608ac0a98783047e42343e487c310821fa43c287a90f471f141d694990f451ea643f88cf134a2b843ac863f19b91e8e10885da8f0b04f45ec892312421e143e24783827a1cac096804323ee08ac0a9887f10c21e0c5ec892312422f5c10881b10ec61e161d696350e6613d435b47838e524cb4099813d025a010c39591f722520c343c2872b23ee19e4526816929261e0ca1f40f1907a1fa410980f120251d663928729283a4adc2f794fc808704f402140f1a8d21762021c8610e5604b48fb87290086322c4d0863d0c4e335a021c7d10456204c108812f0272218443f872b025a47dc66986f5056a06c42908763075a0ec4021897712ea1cd42d687930fce0f543d18760808708440d887630762190c3248043211a1f243e1878f10821fa43b0948307aa03c43ac4043842206c43b183b10662010c38686d32b921f54414838f0f5215ca021c211066221cc43c887b0f121f5442087ef0ec20e3ca4183d50452010a409c13d10fe1cac09691f727ee59da3e8c72b025a47dc43f87d12cee153c9fb47e786621c5c3c587870f223fd441387b90e3e42342b78571071e13fc32a822925b51f4643f872b025a47dc4308cd304560cc437a8729056a152c2aa8c8b027208440d885210ec60eb41d887350b5a1e4c1ea87a30ec21e2c3c38ff5104e1ee48468571071e0b5414387a98caa432a3d1c3190b5a218464581b110fe334c19880a90bb620f43e187d5211a55dc1c7479384221fb442085da8ec756341e845218e2e247c959871f23e60c6411f8791051a0b8c054876085ab25e431b82bd8c4e3242115c12d0e5647dc1154281875223e439482f30c4e2d8a115c2810e560ea4115886110fe5a4c15e8b5f16ba2d6c10884fd05aa0fd4290881f102e1fbc41e93250b5a1ace488873485ab0ea415e887f0e120b543b4941f150618fc5b142d587520af45ad886116ba13f443f8b5f05021cac11582d516ae1d8c40b883d0c7a4c94a488b6285ab0ea4430887f2d261cac1158281057a2d7c5ae8b5b0422221c0a988b302d20b5433e84e716b10b5638a86f528064a5c1fe85ad16ae18dc2a2844316c50af609e83a915520ea4395822b0502218460f871510fe30841089693057a192460482d50c8a308a329c3ad23d50c5ea4c932485ab0ea449d893902a622cc39284e7182e507433c87a30f2617c4a7e42bd90aa0a1c33242818e560ea4115886110fe5a4c0a9812d0e121bd439491f7116654643298b5b1272308449d8c1f0f52084438a8aa9050221544e5864506320eb43b486cb283a0c5ca4695752a110a061d4887f0ca604b439591f72a320af4611867d05010af61d48153025a1cac8fb88b310fe194c5ad87a902d224ec49c88610e4a1ca415e87a30be253eca4982d504a60944909866d006a134c24088c6857b546433c828189ce1f820a9c87f0752054c14082bd0ca7152c09e8b5e857b0a0439583a902a608ac43f813d0ca62d7a140c72b0752054c096828123ee221a140c72b0752054c115834d025a1c2443f91f71272308449d82110ca6546415e81670f3e0a04b1a42bd869a0ea415e872b0752054c115886110fe5a4c39485db108a1fbc1ea831909ea1adc365465384220d347ca889310f20eb44209635264a0af62d682bc845704b45aa813d23ee2fea0a9c87f045604b4395815323ee1acc4ae87290c4e0d56630863f1571054e43f88610456054cb48813d16de06c427e83370e2e1c1437a94290e1a21cc3ea83552bea0e3c1d6865323d6136a0a9c87f10c208ac395815286b71caca2342f98e521aac7d8866a82a704b41ad815305f247dc1d691eb18c5054e382870d10f22104b4891f718ba318c2ec86ab02a50d6e09687050e1a21e442088730faa5a4438b94290cee19e41ad87d10362316c628920318d11f46b4895f5075a47dcacc8c5c86b704b4b4887170e0a50a4386887310521f5419b82f9038a0eb4b48838f0caa47dc62d83598e6a16b42b842f98e0a2644386422b875e264c1d783370e2e1c1409687090dea21fc430872b056a47dc669835b0f861f544298f8f2bea261c1e88f370fd61f9c0a88179224a1f443b7835920ba0be411582970ca6204c27d8517132e18fc13e93ef26723ecc5c8499790c206c456f4987875e261c1ad479f86f606921adc3af066e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x56d4b1742818a0614b48fb805d145605143628119145e18dc7d98a3082270eb4281872b0a5a47dc43083a910fe5a4c08080430e4a08ac089815383aa02a4098c14107521c94a7885b50eca08ec17141138f1651047fa8ffd06962ec43628607176d040602186f510fe21841d4872b0e4a50ac0a9810116be2d5447b8b5d11f2084438a811316b6140c8fb81410a5a04c42aa8b5722c21b142038b5916c21d9433e88530e3e1fa43c883d503aa16d411d88388263084414083d111261fb45a2884102625892140c8f911ee0eb41158b451f2a21e439a8841026316b499241138422152c08989c1264a207c2d687ef0d65040643f886128561c2402186f50e2e04045ca81b102622e3c27e82810f0e205444081d31d6a149499c849909ce2e22140c86110fe054c0808b7102622e545c784fd036250ac41387b90ade20342d68b4d050a0a049ca428596fe18f495f8b9e8503110c5cf82798c7e2a3a098c87f10c204045ca81b112122dc4467815328561cac392850323ee05042968143026209e43e787e9050224345a68337212a2a3a140c909119e25147838b9d0c6e2e7a13cc7d5105257d41c58b4d0dc2239c4f441319212233c1d683af04562d32080c15310fe2184a15872b0e4a04045b7821102620a14281852d23ee241c48287170dea45843628407170e2e5c3b286370cfa2e648848615075e2d2a098c86102022dbc108887f2856010c5c6813113821772080c15310fe2184a158043075206c413c8211050204045b6854b1d6a4004a4741018752010c43f815310c250ac13c828104220404392850311fa054c39591f711f614b41d6822b075253c43b28733283a2dcc31b86b116e908ae0a185032c5e24341f086ed109a1d92080c5030e56054c29688fd11f606c439282930a8604045a381951f7104060d8871710fe2184a1580430dea57d43ec87db0f1e20bc38f81d30ae2040424b822a852705440b48e8f168d0a0610885ad0baa1cd41d6886d16da140cb12854102ce44aa13cc1b11e221e2c3c387910f1e1df43dc88450fda044c0c48b6d0bb616b4b128b4706ae1cd2115d16116d5054e43f88612856010c1d48153142a286c50e8a17036208449aa87910f1e21143f6818987a20eb4951873482a721fc1d4815316be2d54105855903121fac41f83d128d240120c4c3a910fe054c5af855916aa082c4308b5d008621d43bd877d0e1a062477c82810e0605445ad8b630a063eca0a9c87f10c250ac02186f50e2e054c5b88b95041606c478882670f0e1e3c41387b90fda0f441d687350b5a15bc2b886e108da0e3c146820f8caa45ec26d415390fe2184a1580430ab2083409f886110fe50ac48387290bba20fc43a86270e1a1c0c5cc413f841a15647888791108a1772089c54b1d69040647e88fb027d022e080856a8087008413c835b10fe2184021822b0e120ea40459339041e054c10e811312823c141068211142d054e1d4886104f2022c107887f0e120d6c0219339025a05a40a9820303464b24485415384f205a41d48861041e21fc384835b00864ce41158153050a0a4c78c420f838204a4018820e852706c40b98f051dca067c08781591c2e3f5401d875105260bcc3248b6885e70bcc3248b7e85e70bcc324808085e70c742684293950a2a3c77984d0850b2df43248a8c827f1ca4142957502770bcc5c186491525022e1ad812d10fe022c036806f180a068c480408b811609e41ad80430e5204ea045c043011609e4394813513f20a1431f8759143d044e5c781351439022e13c835b10fe2184021942b04561ca415a808b0262044c547863f173e1d64142411382d205cc2a58b6d1516044c1d68735027e16b410881b10ade20a40e8c83d0bb504fe27d8fb30c7e2e42089c21103621c5c37a89cb07a21fa43c487d5105207441c5838d00821b84089813f0ae61dac24b86550c8a1d12098cb950a962e32045c27906b6010c3948131011604ee54582850c7e1d645c8413184f221840218729151a0a1431f87591731022e13c8169087e2184021822b02a60ea4394813b026206c4142941d0eb21f4c04581bf8e665424a46408b82e611341e383c901d206fc075808b1dca385c8788158850b189c14286370c7e2a42142d42f174509e602181530e5223d413c8b4f0c6e189c5a842798086054c13c8b510c7e2a0213cc8f311ea55d2107c767037e4e2c07281f929de07dc3d9844a8413543401a85ff260504be00c9602808704b439591f704f221fc02181530e1204f44ac895d177e04bca3b875906a904e6ac3838f075a1e0c1ac412f8086054c09e8bbf10c204cc51c895d12b209e41d48725050a13ec0978c630be2175c3db86f107c654349b48a111f7e4802097c22b008621fc430969104f204f462e8c5b027204bc142820f09fe1b4c0a991dd036204bc09c895712b60cc4ac3838f075a0bec14994990e7a15c43ef8829107a176410483b8841f13fc36981b112ae256c19887170dea0ea423685670bae318c23991dd2b0e0e3c32a8293252e1cf4104820f13fd175e9099128850b010c09e822b10c2316c0d8887f18ba09e4b4883310e2e1bd43b0883d0bae1f5c3ec87db105e1c7c2b785730b5a1cc414286ab18c50a164ae89590dea194442e957505091e0e236828d0caa456c63145d78362561c1d694990bad1d863ea88292b0e) (ReplayFast.packedGroup 6 0x9a43c78a3303aa47dc05481310a59045e38780430752057c115894d129e045c51985030e4a18544308c2f0e2a21fc61b8211032a1beca18872904d20d2c1a3823f065a4c0c77f85f7187630fc33b8853139651043f483ad03aa0f5439980a906320f7a134c7c30fd24a74809415f8456065443f804310c21c3c134815e863b3fdc40d415f919e276467981b105f22fac08b815e85f33ff4804880c8457065443f804310c21c3ca1883a90e520be461b8c2f18520c743f4822a863b13f438a86fb0f86205c429834b0a4a0fd430592b7187508ae108822a85f3423c3e087c9104e1ee43c78209036233cc134c211211e1f0c3f4822ba53a0f42104d58726aa0eb467994792935065643f804310c21c3c1d4872b025a04f40c5821106b622ec4b5929d0ec5062e8fb8ce082bf423c3e4878f1e22082c453413f841a04cc84787790273155c0c541178e561c940ca40438086045c09c41018a06040208bc44d0c7a192455f8021117a55d448a411387c24662080c52d2c5e0a04b1240438e52010c0808113027204fc03182b5022e21fc39580210c7a190c0af854f0ab6189c67f8cdd17d22984a0e828482bf04e443080430202044c09f908f0f821ee441383311c0a1b4c0af859103620ec41c5413fa11e1f2442085550b2e08442ee41398202044c0218209027e04e20e9c4632c5d04fe84787c30fd21f2442085970f45045e84787cb10f6045c7ca41398412040408983310e2e010c43f88612d2204e4847900727ae1f043dc81d3027e316c62f81b10cee18dc8f38c63123a31820e9d08f0f821ee4495413f8202010c089908f0f821ee443f88612d220cc438b90070e561c94259841723ee101c8b08e4303a609a417c8c6912ca04fc0d88a3b07160eb411542f98cfa19dc31b895518ae31542fb890c83a7423c3e5887b0f921e3c3e0882706621c5c8038705251e00840e98fad0cfa0be43b28a3683a731a462981b11e22074c2ea84970ae10be633e86770c6e315c62a82a31e9109a65e1867d177904e643f88612d220824080811306621c5c021872b200e04e428186c512a2254c622813f146a47dc0a08143128a4e9c2968c410cf20be46264139a7ae423c3e087b9104e0cc438b900718b606c409c42098202044c198804310fe218439582b5041209a4b488c4718ce258436281b118ba13f418e8bc1211e23b43e087c9104e1ee43c7881d213a15bc1c581d30a4a12f40f583b501de46ea18ec87f12c6233c3ac8c6f0c7e2aea134c20910fe233c08081130662010c43082b504d206c464b89bb02be4a3c08b831c84d309a408080430226423c3e087b9101a082443f88cf10c2325c4dd831d97c21d64a038cf084d304040218113211e1f043dc833107160eb48f387c90f1e209c104871710fe164480381d301520c74134849706b10c7614687350b5a15c4236865522b63292134c1010086044c84787c10f720cc41c583ad104e21fc430872b0d8a09a465b84fd293509a63958729082609a2104c10102260cc438b804310fe21841048ca119de16440d8908f200e1f043e488270f721e3c1c581d3075a1cd42d6856f0ae213f424b8cdb22c23312104c87f0a3e04040218113211e1f043dc82090cfa21fc430831d0362325c2738cbc863b0cc4179d29d07150826080811306621c5c021887f10c219148038cd30412164464b4209a2c22b52089c10100861bd443f886107521cac3949693022624fc61588cf0e2a082428182f329a2401c42c8bb5065a3fd48fb852d26060d2c02e823f063a30343628c310c6e30cc22195610d110c7631e864318664cb461842f3822621fc1d482f3181a0bee3248aac85e70824089887f07521cac36282f318610a4e982906b0f35082643f83a90086040408988612d263084752951918561c54394829305e630c427387e10cf2082461a952b0d4d0bce1d4867d09ce3062149c6f510b23fd43be834b02964fd411f83f50c3230c2104c67d0cf230c42eb8c3482270a4c1d4811310c2010c080887f2d2608242a582f3184a18fc55442f38752044c4308043020221fcb4982930412152c49d87290c4d0a4e0898861075221fcb49810100864f5c5fd428187c2548a089c861075221fcb49810100861cac392811317fa1c5414082931bd22eba149c861075221fcb49804302021c94395811317fa1c5414086d1126624c41498c010e061c349478879125a21041798a2923ee05040a18285128a17fc5ff867718050bce10685dc85271c9439583a9022624c449985030c2a0a148fb852d00ba051448695610bde110c5ff864317ed0a1628191f72c5e1d941f0852c850324cc49885030ab215548fb852d14522fdc8b086c5080e2fe45ff87650cfa18dca688c010c2a2eba089c861075221fcb4981010086044c104c21105021c3436a834704121f22140c879041321042ee411380421cac8fb83a90ab21554140814110fe390c281852d00ba084443096930202010c37a872502260c649b883d50fd21f0c1a3834b0db60cb442986890c0e0a148b086c5080e306c5db8c3904125a5431f8ab2850b017414941138e5647dc1d485590aaa0a040a0887f1c86140c296805d04222184b49810100861bd439281130f8a1fa43c487c303aa3ff41a3834b01521b6c11f89cb05c6181c14282939762223c60742858d8a101c5db87652c4a)) (q (ReplayFast.packedGroup 6 0x1bc03680dd025a069c28a8900804701bc01140dd8e22033c28a806f01ba008c45740dda49656442df88ce819f01bc036808701ba033c89646d38a9613c446746cf917a1c3c4b7930112cd1b162828f968d131a243628d090c8e32c2362c6410c7632b2344cad115fa18e458046558dda1bbc31994bd1ced18be31783470db61b8490446518dfe517c9bf462d8d964fac314c0d322e1181e2fa822d0c2517761e496348bb7535439986cb0e620f1485f45d7878247aa2b3c1050ace15ce02780908acf159c95f810503e645aa2b3c105089218b404880190ace14f40b390cd0d961c9c34785e52295159e2b381a48ae357546724247a4aa091a2b7c0a326c5159e9d1801d20aa18b43994525869253fa290c4cf2c65144627f91f726521c9c996842689ff10a421286932659058602881612745134e1d4839e89a3027404c809f1d3912d62d28534887f3e4c299442ba962556a0b0cfb7045a10ac25a843f045a0144036914104e2058412d80d9128a57ba25acfb7045a119c7bc95ee892f1d9429844058a3a012420244738de2144c2888034887f014412d85ef2bdd10ae028904b01a649bc7db822d085618a4af7442b887e014482580d3085649ba21fc0512096034c9378fb7045a18acaf7442b845a3db412d43f1823e3e2a1efc4b5239d0ee600984d311b10ed61d482a522190ec637d859b027a4cca1c7c1bd074d0e36269958e86bf0294920435b83ee0e6445143598bfa17fc3b243578e02459a1aac9131f910d262a7854b16410c5e39995670e690bce04e82f120f108ae317834684131d7c86a95a883cf1beca2281d483a71a54475941d2569062e9aa85971f450626376863082a7054c6668681167d054e33f867d166104e6a678b3f0cf6342a098d3a70dd647d208bc87f00862184387822b0262045c1d48139186e50c4395815319c20624096818a831333cc0d882f9211e2fac3e4878f1e22082c1ab8a6282a733cc0d88515027a55c43e087c9104e1ee43c78208827321fc02188610e1e50c411581310752084409c81d302a61f243e188410fd206220e9c13909fa074c0d88715026204f4115821110fe010c430870f28621bec1d481e70f921f2c3c7881d0e3e075475a85250a92126460a84e71839079e098822b0752074c0d880430e1e2ad409c813d0a2a084443f88612862045c7fe834706962ee4196823f04921da40f3881f102e1fbc3c8883d07a20f540ea83ad063202a418b82e30a9a49fca468a3283cf13f4394852507ea18620e9c131027208ac108804310c21c3c1d483f10f161e1c3c78ff5104e1fb41e883ad02a65264a474153aae230ba09cc22b042221fc02188610e1e50c4098811707521cac392834903ce30bc55a871502a60874519838102663b1c0e98347200e1f243a48139182a1b148b08c3b0cfa30720e9c503065a0cbc5dc836702da051402e84b282a70ea438780430a0604c408b872b0a5a054c1978bb903a604020a9c72b23ee04b4281852d10c20ea43878043129e2534115821110fe50c4098811706ae0d1c5dc87c926e21e3c18c815283cf1cac43f81170e1e08ac108804310c250c4098833106aa33ec57881e714ba0d5c5f2870704c20ebc17941e786621c5c395813327d204fc80383ad193e1b148b091eb03ce33da1abc50306ad0d56098822b036208443958763075a0d521abc10103a614b21aac7350b5a511c44243498456084443f804310c21c3ca1881310df60ea466c89b7137230a40d887630a420eb4b1a873323d61adc676867909de32ea179c35f07a10b463e180f084d304cc18e422b808621fc115870f18e108ae115886100861c3c635422b80861c3c1158c650e5609a43628c4f05a2106c20784210752045c15a8b19036231e44b7897102622184560813f147a04048fb8bc506f61d940a0826104a207047848f8d23664b3417142d180861c3c1158c650e5612ca134c70f008608ac63285030e5614b4021870f18ee09a433b8c7b10c21aac39486cb05a23ec4337426980861c3c1158c650e2a045c0218c790bd2140c09882b516320cc443f88612d221bec395885927ba5062115c70f0455099e0d888ed2ae21754a6587c08457010c15a8b19026206c428a842b02be561c1d69499291e20cc415420f9cea3ad20e8c20d0a9a2062098c70f02610656a558a18826321fc430804307521cac5d08b7717362d9c10881b1026206543c48829128e523c09691f717250656021886110fe50ac5bb8ba104220744098c87f0b5a010c4308b9b17421cd41d68b77042250ac91683a916ce06c43ea882907160e3436786e1051a39ec2b9846d041d045ea4880430e1e0ea408b8b6710c22e6c0d88b7710fe2e84108929d245a1f54414838b0dc2219208bc87f0086218438794310e520ad437d8117163231ac6388717066206c4098842b18ca13f40af838b075a5264a47882b105e3fd43be83490a4a08fc996886f0c1631da0afc7d70fb21df43c7882f1d6a0fc42ea948e801f13f40d88717001e27442ea82668263010c38782b5022e2c644308c6b03620cc438b887f0df650c4394813111021ee41794131a0460eb4ac387d9026231ec35d8731237e16b4236878c826319dc33c8c7718b217bcaac411790fe010c430870f28620ea439581950456140c0af8c37129a253c108811717723ff49b887c90632) (q (ReplayFast.packedGroup 6 0xe1c398415f8cfe057a26bc017001e260c23dd18b21fe0f1427b86b6826b04f409a8a188717082c1ea429b88e238b20afc24b0761003e007815f0dfa0e2c2d1850b0b8e1dcc39a92bf05364f642c3438b8cba003a14dc1f70376144c401415f801e057c0cac5a30cb9057e0af800f07ce0a6c6478c7d0cfa32540f88c430b3a1b4c646821108f618740ca429b801e0a6c3c085c7257e0af434443378bf22de217cc67f0d350a6e431800e852319f433b8c8683a3082c099931c832b23541a98bc682bf1c3c0078c1518121b4c35d400f802e0a6c347800f12f2323cab98c910c762b12007c00f05361a3c0f8877b19a6135c0af81951932311464b8b7d158e08441988249068a4acc1d6867723d632720cac195188e0744a558a34832b0a4410881d111da0652148cb7f0cbe52ac521415f85361a3c3bd84d70522057c6228c9716fa1e845e4415f87ce13f417c8c4916d2312c5dd8c47027a0cc42f487070362057c1c594691ff50be627e83e703e20be40d886e3101a1f5c7fa83372b162e0a19bc5e9066d1b8e0d88bcb169208443d642f997023d845e681b105f1135e00b8935181e55cc608863b154d0a4600b95730522408a19bc3370e0e1b8c40642d58c4e328a007c29b0d1e003c64782d5192901ce2c888810f7206c495f90230b5a0eb426b807288f707c494b85ad0c6e4afc64842cba6ba3282007c77b0e161e040078c9f16fa17e464b400f8ec24ce400786770ed611ea007c58d07ce1dac1658ca70e92003a3b0c58d07ce1d843d1c6770ed61da23cdc11724211e4e5bf96771d491e361599615061e1cca3b0c1f10fc61d8223dd3930f790b2eb3488d509fa07c49c985eb10b211ec16585ad178e4afca7a4787994217e45c047858cfe19dc59347838d5643fa3bdc4eb05351da626d93c519651d8627e81f1170a11ec2d68637257e2e0a385cc15053613ac35dcc0d0bf22d5a32fc20b11d918761d789ca8adb191456244e18b5a11ea14dc70f05350e1e8bd86bb0d990a6e1f3829b18fa31fc27e8c83180e07c41c392bf0b5a0fbc643867708f50e1e6448c830c6e3212165c3370e0a217215ec6450c6e2b3214dc3e703e20a6c64c8c8b193e519433e859910b221d43be86371936535c64b854b05950a6e3b083e70b1e1da433e876b0536324c4bc8c9508e217ac8fd828f163a18dc34882bc85370f9c1c392bf0b5a13f433e858f03e20a6c238870b0ada262c416862710a21a4432f8b2885374afc2d6858f03e232cc14d94d719490e1e1f384fd03e213846598cb10bd611c433e858f23f638b444c83870c3a3e9a3bcc6991c59138633e81f10e1613823b5c0170d56104c494873122ca47aa3b4c58f0ec20f9c0f88c8f195a13f43b48cab0cf211c444c8fab0b5a4afc65487030bda44e49a547698d56260c2098767802e58a23b0cc0f182a302c60483ff0b3219f43b08c1308e2500c3b38e2c8ec3302c60486ab0ec2500a385c5eb08e213f41ff85991c1a22649a3870b22711d9e34c8761a1fe54621f7d45911863efc1f7475f8dda1cbc336439b802e577486784830d0a0e6c33784ef22c51d66152942500251b3e21092c70a6507c638781f10d9e1c4c3af8cb30eb2337c369c59f0da51d663af871303e2324c26d813d0eb11d7e3b986ce8723408c1c88f488d5b1ab437841f183e2481c36746ad802e43d20f8c6cf0d5a07c23acc71b0e261c6426d86d119651ab600b85a10b8e4f3c356895f0a0a1c042968fcb00ba0f8c3ac46d3802e16f4742800b0da51d66a24920e8e9304f464a46d38b7a1cc2367c0170e2a1c4c64e86850d9e25ec2ed81f08d9f1c5438986ab19391aee2fe8a1088271a14ace41f18e2e07c45ab43cf8b7a17921bbc68b0e5909f62e3854083e31c5c0f8870f182907c613e871703e217e460641f18e2a1c5c605859f0e364ffc515835303e109f638a871718163024070c5a10cb9033e35d873080e7164480640718e2a3ea2037c3632bd501b6205943480c709ac31840258cf23bea011c5a12409005e0119197002e4c0401180cf06ee009447088d30c6e235a012c0170046033c1bb8025002e4c0401180cf06ee276c32289ec804b18fc31d89e2802f4c040318023019e0ddc3a4801711c2235c4648703004a08fc1869129118a23742cc87130cf21b4ca1440258046033c1bb88e12602235c38180630e92232427888b5119e152c97e870d1d8a22e200bc0cf00e201bc13e875906ea0eb400b86cf0046033c1bb80630e9226dc48c807100da0c3489480ab133627cc18c8599277d005e00b802504aa01cc375930a80e71a54038806f019e09f43ac837500460ddc03186ff1232038403986f10c2213ec209899b0a8a142cb1985ad138e1cbc3358fab13e509f6067807100de09f41d6875906e909f6980827d0c7e243a13ec0630e924c04067807100da005c012827d06320a1c05582550d2a1d2427384f1119e4bf4ace863f129226bc4ca89432a0a279a13ec6cf2602018c038806d079e1fa43f587c310ea18fc4d786d31f2209f41448e328eb31bbc98540638046033c1bb898900c623043ac863f13091d6603192f70c8a25fa3a4c07300da4a9a3a2c3f528411b5634b82ec844719ec94f40bf817e020206ed1530e71033e8748023819e008c06e8e43113d0376036806f044606a2011c0dd019e225c28a802281bb) (ReplayFast.packedGroup 6 0x1a441d4962b06ae327c644865d139632cc1d684710ef21cca070c073195a003c1f380e10cea19fc33e8b2904d23222070cb85182a1bdc0f88ca70b2e1c7c3e58df315a101ce070807303ce0a441d4829b0cfe1e1431b839116490a6e03981e705220ea433a8983164619ec65586ab0bb50a4633a800f06ae58ac14d82f90cba0a4214dc00f0cea58ac1ab8c830d0219e4591865d1955079e03983e703ce1bd4007829b0c6e0b1432282d10b2e2b22168c6450dea07c416889cb075a408c56642d183e22c84a08869a85371bd438081f10d22510c1d4962b06ae162438f87ef0c6e1b8c3e283ad2046326c642873323d61a6414d8cae858b07c45bf82c51705079e1f386f503e232842cb81d18422272c1d6873502e316b4805407380e603866248645156d01ce007817100e619d40e880e105a20be2070c67d0cea079c16a82690cfa0a4435580e11902084463f8733036215b216ac269180d079e1348b7883a305c4039800f0b7a13ac31b867d05220fbc642407382e2003c0e880730e020eac32f86f503e218dc16a81e72566092c59082c51649079e37a82d501c2079a039c1d102e2003c37a870103e20eac2de81fd109a18dc19281e72566092c58f8073164907460b8800f03a20b8a18ec3f5025a47f2171c69105c6045cb1542e38dea18dc16a8645159a07c40398ac683cf07c40f342d583e2303460882c5a53a272a0e8c00f02e216f40e884eb109907460f886f50e3e1f2c00785bd0c6e0c940e8812d211e079e5be80731705074600785bd0b4a1c040f88f890a6a13ec37785092ad207441d691091f5e080c18c85e509d6171427b869f14be04bc3c982e282e305c40078b8103ce19d41628b230d02320c168c3ab06ad0b1633a8c0f001e0f9c6508211022e0b14b15812d063a3262162c00f240e4ca464c8c83036219e43b186531955079e60783310dea003c0f883e71942165c4e59007075a0ebc09690230e662f348fe91352c5d05c60b881e7148909a608b835683cf191450041d183e2408c39a8c1109c2326a0c5c63f195105c600781f107ce07441348cad189e329c37b820b0b2e2e14099817116520cdc33f936703cd05c609985970dee07c434883a92c560d5c644865d052205c40c5843f200d09a61f3800f04d21d742cb883f19421a3c16a426983a20f9c00782c51892311c106855904d219fc168811716290b160e883e7001e1c0410582c510da217ca2186770cfa16842d4865d190d0b1610581731942215c5c0868304d204cc07888770f121f0c1d6935503aa0d1c0d682c5065a218232fc589200620fa168c6750cfa0d5c62042698dea07c4ae794290b5a1c0c382865e83a30f9c0f88269195a313c6538c150b2e2e14099833103a2401c1d686770e661aac659426987ce003c13485970b2220fc64b868f0f5e0d5a134c3e7001e0b44134895317ee2da462381330ab2381436887030cea2192134c20b10ea1a4408b885f06ae58ac33e8b791902301c1348c7e85a305cc1f38c491942215c6078b8102660b448474875841621b642f876b0f09217e37a81f122120eb431b90230e6a328c2d6885e8d0742ac34187030b5a4afc65448658c4e312a32dc28f0cb5218e2f589ee8ebb257c3ae897a90c34bb4591485d8a0620aa005c00b0e61215e65693b3194116f62d28505240e576c2de93a890ab58842d8484d8b22167463f483f8b3a165c64042e390360b8a41ccc15189e0ebc5e840e581aa039410c47bd8b9e03a23a4c85301e11aeea7884268adb0eb43b14337866e2e12292c23326ed11ee8d292e287cf40f4007433784962ca2007c70f001e323c2b68c94801f1c3c23d800f188e313c2fc8b688597142cb36400f8e1e11ec00783e703e20cdc16593390d76329c3a4815f0a4a20e43b587bc9073062c3cc89cb087f06b41969382802f005c21f435f802e0d7a2b7c0170add11ce00b84728bb7005c2ed400b802e002a215c0170855125e00b849686b3005c1ac4651802e1942142c017050916d600b85b4862f005c18b4765802e1d92419c01711fd074e00b81d287ef005c1fb482f802e239206bc01701ad20b600b8f069057005ca6041e3802e078a414c01720d1206e00b89e09033005cae1415d802e0572409c01711b5203600b951c9007005c4a247eb802e4dfa3f3c0172ae91f8e00b96448fc3005cae847df802e51c23edc0172ad91f6600b90668d6f005c35b47d7802e559a3eac0172a59137600b84dc8fa7005ca8647d1802e51aa3ddc01728dd1ede00b89dc8f67005c9d747ad802e4ad23d4c01725711e8e00b90d28f43005c92c4793802e48f23c3c01724a51e0600b925c8cc3005c330477b802e458a3b4c01722c91d8600b90be81d3005c0744035802e00d2385c0171f251aee165800f0a961aec34786e392fa0b5235dc54b12fa07c4a4486370d36504416a869106910cde23d83e7066e32b465385930f4607c499b4337802e003ca6a966908f60f9c19b87870b361aec33b876912524fec8f54337801e0f9ca4487870f261aec33e83368cbb1aac32e42d58c6e0b5235dc1f110b2214c43a883d1f2a18dc32f85ad264a1a6e5e594d91945197e95f93c9179d135e348862688f71c3c00784d71316005c23d44d787ce003c26b84eb03e2166c32f88591fea1df445594d70c6e2e0a32fc29105f21aac42b865d854a)))) (q (q (ReplayFast.packedGroup 6 0x200ca584077914a18fc3d0400d87ca003c37f887b001a0f040df807702d20da41e3805f233621fc16743c780ee05b40df8021001e003443d96690bba0e1c074868d0c221bac2f9880308960f1c12984f70a7e1cbc3164077837e00341e0887b00421dac007948500ee1bfc35f83f50226183c02f84db16ca151c378953d233610ac27d887f283a54dca008e0d0cf61d245834547801e183c37f94fb0dde0cec44785468d7f1a3431a8610837f003443d800f0d1a01dca1f94930bea1ebc0df816906ca559445f94f8837f524ca1f81131ef1003643d800f0dfe462c39a9537001a06fc30794fb111e0cec11682330a720dd20dfd669001e1a3403b86110dda17cc2fa81bf08960894728947b150d003643d8387001e1c24a4986ed0bea00340df838080ef01dc1f2c0210bba0e1c13642898a1e557a03bc87b001e1bfc38480210d1a01dc28181012aae0a2421087d32606200c0b6879c8513003c43d80770202140c37f870926321bb43ce816d001e1bfc03b850310f650fc119868d0bba555c080903d004216d401a802300ae06f43848381043a232a03bd6690bba00841c380e909ee21ec35f8113290a59a42ee8021070e03a4075876b001e1a34a9b888729160f94aa08fed0a7e223ca4995530dda00dc02e8053110a1af409b8edf1c063b74769828908b201da447c3872cd217743b5800f0dfe008402f82551036010c21c866106720d442ef9626910f177401083870c551afe007887b2cd24c642f9844b0dd61afc2df853e8d7f003c43d868d2cd21dac37f85dd070e50fc98c85f3078e550422585f50dda1baca4280212a6e14fc2e388850d7e1af4aaf8e51026e16d443295911dbe325c2388ca4910b1ebcb3485dd00425234397862d0cc21b2a1e3c0210c550e1e1e394d286d70e1c207836a870f17bca4f86112c720e1a43fc6ff0d263e7c02183aa90f700843f3800e8f0b171c8d8410182021e14393955690f3167456947b380661eca417c695105d21de307842a8f6700c400f90270d2a1eca43ac271060e0b921c3c6ff00421844393838686d717bc210836a90db1d947c4485f8036108442f86d090cb2b0c31f8c8490c332bc33d8b2490bf555c37f80210c221bac1c34857aabe05120bed41d0c3244a40be484d8dea192431e8a7b09422b62064d27f01911ece01087ad100618423d7c2712a1250ea083c1070c7e1ecc3d7855914051ece2a593da801b17d4138800c8f5f337431f8ae08f43082c1088a608f13328c64893e517051e1628189e92a4658b23bcc119028a016c368475d8aaa18923a4c6490c7a189454993e515c91c369f082e8860b1f4c98142ad855a0c14069950e8dc7555c01086110dd617d424b46d180421864309842110051afe11295650c311af635e863f0c92291a35eca010c7a282234dc41b242a4e9a341c40d26310b3e384800f010623541c0821d02923b6c79a82cf0c7e229232fc0212aae106c90186110ca717d43b246358be60d52315c4ef09be03a2312c6490c7a2bd210fc0d5043d15b637a85f90e1a339443984e72d2a32e22b3c59f0e5914260c58aaf15f22bec38b870309ce159c2ca843f8cf250a2109c56d0dea18dc322851f1562282455f8aff0e2e084c33b86250a123a02007c43f001e062c01086b90bba09b2312c4e7031510fe007818b004210fc399456d8ada18dc322851f0ab228222b6c56d0ab20af22b8c54b0ae2579a2f3c6370c8a147c2a58ae48b7b31cc31f8abc8ae318fc57142bd857a2bca2b6ca070c7e29922b3ccc90c7e2b5a284c6370c8a167456c42bd8c7e33fa0c5c5e7057a179c0c58aca88931a3c3654441a35e5a6221fc3c9078e09b21b5c7010e162032136c4e3087d003e007836b04d90f9e2b884da86d7110c0b488a91f6509b600784e30882003c221826d0dde0dac2a1426d801e110413683e70e12008427a80e902de07fc04b4441801e110c97f43bf8e521b2a1dec3bd077e03a21f3c00f08860f9c9c7844087cf0f9c007826d0891138608b82ea8893110c010854502de10fe27a80e887cf003c221938f0c650ede542864516e50db6b0587b2833716a40c4852f0a5a102c3b241898b52141c3858765083a14d20b2c13304163b1a007c6b1076e0db448b87090dea00840b283e70312408c313800f2d0e0f0433a86850d1e1924321819b15e6281c65f874883130624b1243e78d4648742758426876f1ac495f85ad29ae1c240108627001e5a1c34786490c862bcc5718ad70c4a2bb21b6c70929ae0edc95f86b1031109ae0b68144831300840b2818902d258bc224836d04da09ac2b382850eca068c3d0839086db008431885fb07de0a120c4c1650a0600841c0818906da150c31583e707df1c9c31343e78e02582c406436d86da408a0c4c63503123ce21dbc709076e59843228980876f1924321854f15c50e4639386ca870f16d4299433783fe03a2192c59d27010b3634082cc85f3164446642e38fa610aa16acce30bf22e8a168c50d1055051e08d8146858b166c2cb8c8c853716942f24291a3de0eda134d5eb0c61079e35e86bf01d105c6387800e81c30c3c1c3407383e22e0ca088b24801f01cc65680e1001e0a4433f83a91651003e0708073195a1bdc627800f03e22e1481e8ca70b2e084438f87cb03ce2ca49f88bd102e24f220f3cc4f207a1bdc0f88ca70b2e) (ReplayFast.packedGroup 6 0x1de0db85848087011c3488015001a0084021862709e210fc1d682d500e6090c08383b7057a0b3c10980771126142431f8bec876f00840e9842d09ce00c4244849f0b550b5634880210cc21adc36542438042011c3488627002a010c16a84f104850b56278802103a610b4273850f02c609f42d54243802a0c9415e82430c7e18dc381856d1521090e15e832505aa191454995d515c9045621f80e9231e1d02023c015008e40f41ae8115002a011c8b08b2f099a134400690af0e1200841bd8243076e01cca6a826c876f1bd416782bd0c3a0eda289c0730379134638a871319ea18dc67c43d3a66a4c62023c01509ea00541e98046893f144c2e681b50b0d0f4e3468021087e463436590f90e5e0f4a21fd6350d6e1cca09dc883290101ce1e29634808f0054278811502762cbc15e8597064a011c382807328521c4c57f863715f50f9e512855317b10ede1db8aaf0c6e2ac21dbc6450c7e30e21c7d3c112da11aa167c5bd0c6e191455f4243859e090a1aed585082a47fc2fa8867287d011e597804704850c962f387090ae20af628f82bc848f110c281836f23ed045600a9089022a091c19286450b2e167459c84eb16550c962cb859d14ee13ac5394247802a091c32284e709e25052171c5970b36336a123c015048e0b8c2cd85910b3a2b8c576902115ad0b8e00a84e705c60c942ce8a88864b1c142c4871b0496218c28d887885c7167456d42bb8b36165c5704247802a00342ce84e71539045608a8b2f0277139c00a41158276090c37a82ad165a04543228b0b167a2c5cb4a832f0f9e1fa494e9094822b0034121801514da29f419787130f32401c53a8133022a27da121c00d161e1914537413b8e1200341bd82570dea0ab485782cf0276090c26d83b70e260c6c94e88ac8487514412287cb1b321c7a09dc00d0e120dec1568015215e0b3c1218a9115f60cbc38990070f3204cc571813b140d090e006870906f60ab400a82bb215e0b3c12b86f505c6136c5448713280a02b44088e910c12127c2368471151a091c545813b0485091e2a591ab048d0b8ea08824b1b310b3e12b800d05c6191448182cf17a50b8e5408a9f153a092c167c0ad1d210aee12b864b0f96011c38294290e26366426d824b1fa10ab6010868f0c4d090e37a8853282221cc4fc8fad09e22a3a09dc00d022b1c0401085030886123c7d9865502c620aa05ec32f027a0ffc11540738e0a1914a14871307cd011e12b800d215e011c0068645120619945a7404795022a7c54e824b015a3a5200ac2cf02760c940f8870d059e0054348878900e60e3c432859d022a19e405e85a5008d02f62ce838f065e1c14a9a80bd12d21af208ac2cf159e18fc65740bd871e555ca0e81f10dea008442c8ff50dc64fbc210823f006a1d24b1b40738d22197c27586bd071e54d43829588802b10fc00a859d064a0b3c4324015887e1e2438680150b4a0b8c19286bf03e2011e37a885929a23fd4375949527dd005619280730c7e2b3c192843f107e0b8c19786bf0e1a1e24346955700e61c0c0f88515059e1bd44298859200e4a7c3e78ff5025a045427d835d27de481c298823f008e12341fa80bd29261b442fa82ad09a2189400a81330e92283200ac1f10dea21bc4088243002a0aec9a5462582661d2451f42e3864a01cc31f82e2887f21d43c44073864a07c438682cf001a1bd45e78caf164a218419780730d1a10fc642859d200e04b40999207148e326c371847107ea01ea21fc00d059e1c341928caf10ea01ce5928bcf03e232a4039858910c50c96167813b0c7a192438682cf001a00841928691087e16943c4941d2aae13ac42f870b15fe2a8456c886d0e261c1433c859d0d7a156ca14443f859e062c34d875d0c7a1924006862515fe2a8456c85970e261c1421f469b8d221a6a192c2cf10ba13ac192845b0c7a192457f871310990c96167885d0f8a13ac382863d0c920b3c57f8a7b15b21c4c33d832490bb0b3c3e2870510b921d6041870c90bb18f4324862515fe29ec38992a08f8b18f4324800d15411d260b186348e1b0b3c3a4870d29091d26167813a8e1b1d240f882cf0e1a1f1431f838f159e0cbc27587990cf22b0a3e2c7490e1a07c4167800d179e32bc19784eb0f3219e4642470d8e920b3c38647a18b3604f4293479d8d3e0bb23c4c2cf03151d26167813b059e5214167800d0c9218f42a790191541088e27e822280e72f3c0398ca8802b11c423780148e1b04eca4282c527ca54cc3c4438f801a2a6c31f8bce81f703ec17442cf871e0b3a35fc6bf163619e459346bf8cf61a04643462d8a061b7a167c2cf02e1185634b835689431c0442e42cf859e12822a3c76523ed12861c794d70c86003437a80210c4e408c33a868f075a50542a387050c2a116c2aa8b391a0212846624615a852192c38987ef18ea1f14680454797de2f0c5f3871327bd128638984a0878f1bfc3498f9e871f00843f3436b8e1a0b92171c00d15350b3e01084d682030f041c740fd81fa0932007d27f10e90036007800d0a061bfc38480210d1a555c1b5823302021bfc210860f05c504062ee8387004209b400793190dda1bfc384800d06d61a34aab8503059e0084080879d02da16d48fe436b8d1a0b3c28186ff287e524c36884150dda05b4080879c859f140c37f80210bde1854a7d836a837f)) (q (ReplayFast.packedGroup 6 0x3cec22c8e1a92831a444a047b780361eda4a0d0fb11ea0252385c70b0a6105966278a4b02ca2e1249cd657142513067ab84c11eb9102620c840912721eb21cfd27f2a4a0e7a49fc6ff0dd617cc47f493ba83a00d412985fa91ff1f4c47f8034927305b448e83f704e10dae34a85f504a2185a07dc0fb06d524d61198910926758bc21d87648d8b1b140048f8891f71694142486f87ea08fc11b432b8df621bc40e832b0a9a4c3411f88fa8ae317b42b846538d1a56148ff95570ca510ae02f8034883f1844309805f08551036206841f0fa524c60d6892d87525152495c13d19d9248e09e8cea924304f459a491f83622e6a48ec33d2ab918760ad861c923345542138530922f0ce48f6491580ae4162489c5fd06a9244611d858690cb0ce41e091ec8b3b167443241e783ce48e2487c0a501420ba22b5c1050ad50f261e4862a805b006401684292ac5243635591eb0e6207fc315490b8b6a1d7e01991228c87190c07086030c79084e355811723d6084c90884b10795185608b8614819f033c811875f0f8918f627381708737120c009863d0dd60e6a483c03103792416236828d0ce1038600a800d00421a143b986ab0bb60382481c1170755236e46d95488f371c043cd460ba3da405c7714507827a0d2c30593c6817b167433e80bc851300c4144416b867a05aa240c5fd090101b6283806c91771bec89848339066507a08ad669022905f634a817c8ef31de40a448858e021f7242ac71d24e91d262f787488ebf0e5c3af403d88be00f22b6c5a110aa481a1dcc2a50ada0854442801b003e008c1dc86ed117647821dcc0130772121a134c5f704d1240605180a70b0523fe0b6836691b7015446d48fd8a06125a47dc3f5287d0c16210840f06091e2628196252c5e05a4a918635081e1e2242bc50323ee582c0ad885691f305a431a48f7827a5324ac548f582060bb2479c6ab2b3d23ae34a82ec91cf0eb48ab423987520a9411c48e5a14e222a470c50f11c108562b6805904292386a7686f091bb1e0c00a48db8b0e093406982b291b344a400a48d795ee282c2a68ae891a7441445a4473900611ca467c5a320052336015802d0c0105ae1e4816b06e9232687d8fe505d1231e52e8471149d23167cb938b0a81230656e80ad14fd22f66668cf708e2342a45dc6f3037922e662c8c7b08e231aa45ac233234122ce1478927253616f205cc05701711f3e42987cf2b01038635580e123d521fe9e995be81c321fc07087308d0708ec3c644b18d22034c193830f06d612c417440178d06005a457c6870c0e09ca456cd03042231da455c6a7002922a62cb8d06914f166c67641b58b9a06d4a7348a389fa01c2450c3192795227e2ce8cce91331bdc88c487f8d5621fc8f548978e2e1c4c61f489394be4414300488f875e28f2337c66d0cde17f424343af94660ebc51348858ada015410a487fa2d21cc243dc02d12e6558a43cc59714c521d66598c8908e2327a439d20f226a19aa436c5a92235218e439886d10c521ce7be8e4708ae3dfa436c45d089e3922229ce1908a63cba38dd6612cbe59922c3d68b05c916062c0871b0b0d0836106820b18e1219e53182111479114e2298f3090cb16442cb8cbc90c739342298f808d831b048bc44818902461a430c3eb0a85217e29d837290bb4f047a4920e909b3f8ca6e803126e912369d28031091920fe18392d8905b02b4a8d482b8e1a2c0a408ce511f064cc2406c5f705a34df416880348fbf483c97191da8f8b17dc98147bda9c22cd42a88a128f6f00c421447898a5a1c9c30b455b8ab6282c2aa8a048ab7156c2ab8af684d31aa41348f488f0f1a342fa86168ebb017c213417f9eb605fc77547598eb218843118f7a8eb33d5c30f8f5e8e830174214473f9f7a442a38dc4a527991c3656e847115e11a4e9338cd0893754941b9430590060c1200bd3410936106c2d486932a8a4ec402b80172d124162382d225105a2032381c71710b11b8e0969328879f167c1e7427d8a1609f2368d2c905d91b0e9b6850b2c611afe05280a105d50a46148921c8d7b1a44939469b822e10d22acc4fd0ab10a861d48f4505421d920c4c49b2d1206249d3468987520a82341c41b00450a8619f82a1074a1bcc004466587ea4cfa331c05b1e39197e7e6936c84eb09d4aec83130e650d4634880d306520d4417246559f96483c3c2464b8ba21ef2324d3b726b631b231ac5ef0c69062e0c5868880c308b403045fb8c4a1eda031c5fb00c518f61d487588c4b17cc341461d8a0e1cfa0a5c59b0295179e37d93668b7b1c4c4d84239847219b215bc06520ad00f601e82b680f7167403d44ed81c613b2173c49105cd0abe0ef82ae829f168c0a7458981ee283a030c01d00c116162ce88a08ae3163c729456d8d165a322acc6fb27f1154e08495bc8a971c5c9594349869253fa28fc67f2989146e2cc86628a13165ca1144e3a8da1f7a1a4d5110692155459944d18d2210d2221c4430a06537224fc6f1220a14a4ab743e7878a0f0c3c343b78886140c1b791fc85b70f0c36142d5a55a5294a5340b985b602e2167c3e70a96156451142bd8b364a02023c32f0f41010e0d581190351005600a84e309ea010c023802105aa038c27184f5022b140c08a4243882a50fa109c5d10e61010e00a84f50086138c00a4107836e01dc2c186ef0741) (q (ReplayFast.packedGroup 6 0x3a5c0858f5101a213cc27489cf071e0e343278f4d05e20ae40e38299114a3c241c1804303750b363a69071020a38ac07f8e9702163d447ac85011eae0b3423189cf1eaa12548de9315260a0ad415c86031e82198c7a642cd9eb214047ab81fd1ebe36b41668031023a047c23d42cd820a38ac0848f2501fe3a5c0858f5101a20a2c16681c713463c22166c10502120b267ad8f25094e2b2429e82c58baa3d7215ec1051c5604247928207830e3d6a0fecf5b03fa3d540858f5105ee0414715806501fe3a5c01c809902123c94075845d044e1d2c1038f5d098a077c4214207820a03fc74b81091e4a07f47aa8e2b0072117411382070577071c78442078e9a41c43a581fd1eaa042c7a882f7020a38ac03280ff1d2e00e404c81091e4a03ac103858910863d4c0ed8eeb024202bc24a95a71eb102be05782b924be3d32103c4c3097e3d5c7ac92cf129613a4461920e83fb042c7a882f7020a38ac03280ff1d2e00e404c81091e4a03ac6d681fd1eae130c7ad8457044e1d2c3a987fb0b12210c3df8f5303be07640ed8f5d1e123bac1488f410582081c71e831e852304840828109019a0a448d483691292206a148c121019a14e421883d70b6909fe0e68ed683fb3ee40858f5105ee1a640828e2b01fe3a5c01c809902123c946d68f5b030e07f429e8eeb04fe12fc7ac95c712d909fe0ed83e101d6033415b82d91c7a04344a3842a83fb041471581091e4a3d6c0858f5105ee019407f8e97013203ac0688f5d0baa13140ef80cb038e158c4628f0883a30e1c0744177847e236209fc9030b8e0e4a09ac2bb027e0b8c44887e7026a0af209fd3e30d1e224431382bd0c760aea09ad3e309ce190416240e5826a29040998b7a81170394180856f21ca04aa038c17711c901b663c813f187a01b40388ceb0b36074468282111756248c045944110d64e1c0d680a9125a2fcc9b994a306321c4c1da8d0c811707f4036813f187a022c15288f2811701c45d5892318f20744682821100da07f434a8ceb0b3604fc61e83a91a1a19e46678b01052208fc129834b0f921f0c3c787e9270e4d541ea83d1015206b418c83ad05d24bbc97687bb24fe0dec3768937269e3b5c1dd808b04fe37ea148c0711756248c63c81d11a0a084403681fd0d2a33ac2cd813f187a0ea41868cb10a920a4440f88451d6a148c98d8cfb09f616b42d1966c852308443f7879107aa22849c341fd80da07f46848d0500e233ac2cd806d18f204fc61e8bab12460a44686886517e6562c9b987c906321e3c1da80a9270d0a46038892318f234141088ceb0b361be4036813f187a1c4c33b89cb294621ac1d68bf3035a4bba0e8c1fd00d901c681e8d0503a233ec2c8871517561bec380806d18f204fc61e94430b52333c32e8d0d0cf211c444089cb0fca0eb439987350d3216b432c86dd00e10746380806d027e30f42d0944280db01b444f85970b22166c6828cfb052233aa036cbab168231e40368ceb1246074416485e703aa1e2c3c794411fea1fb41a582c307a90b265a0806d19d62eac49181d10592343433d854d07610b2663c82111a0a2d040368ceb1756248c0e8815f1a120b2434084eb199d0b262e1886f0761074663c87150e321c4c67d94411a1a07441018211079e34120e8c585069e333a036cb0117561bec5a0813f187a31e44f8831b048a0744850947d0716080c10883ad14d234142d2966f079e1b1467d8715059a333c036819b09ba0074153895283a32d045d5824518f20c6c3f487b10f8620b41a586e3199d04fe164813f0b2e0f1a09fc3f91a1a04fc667867905922eac37d8c790e2e07f40e88d04827f0fe468682c9175607f468285930cee34242738b01196204fc534818918f208445d5838319d623b40ca8cfa8b270b245d583310e2e401c30a892287f347ac1d682c9175631e40fe8d0504220f443b187e903621f0c67d908f025a481c49142c996022eac5a08c7905921dac68643c79a0a07f694990ff07f233ac2cd8593075207f4355872f27922eac6868bf3027a1c4ca5186790cee0f1a2e1c6f90c5d164e1fc8ceb1756170c61e43f98d221a6a0fec69103fa33ac38085a523b22eac61e83f90f823a2a1fcc7b92b0e06b40d88cfb0a0a576a0fec4f11962164c28a8bab027a170c61e81fd0dfe371c6b08937029206743a092e310c507f61d4813d0b361a442b381fd19f6333c27e83f911ee553c5f98815122e4bbc4138f9d1a19170eab887c10f72561c0d681b1260e33ea2c9c6910d9627c42c986610b8a1cc22c9c5c30e610f1e68483c7199d15361228b00868f04f45ef433799b2330c1fc8c9e8473132c19b409d813a45ca11bc92116190856b048215160a50cc586421595fa2c1459f40118d2a17c415282370472004410a40f18b2604dc2a680f10f86205c1a34507902e1f0cb07859b0a0d0d1e1a386e117510b2618d8245059243cca8b494d84a6094401a42cf929a0b3c5ef854d17d5254e3e883a6916f0eac45b83a685570aac3654943a3d61cd42e394b28de74c642f985f1279911464a1845108be38720a5c3ff02951946281840f08421942240c6ff073617c4152936909021f448f086f31f2e1bc24a8c6fb26651b2608b86c905d925361678a26929314e411949478a6e08ca4a2c0d301a20f2a253c1a9010e2802252c4a5094d0bae14f82ea9287) (ReplayFast.packedGroup 6 0xf647ad844f0006174c0b9915f0ffa20043fa88230806190c2b0408d8072093474b842f0006023426085e11e4a071cb208f08811b3d6c0038f55089e000c2e9817322be200441180e10ac1001e00180e70b3e03747ab8007011a3ec47ac400781ba3d5c7ad8457000d0376073852b01ba1462046c03901ce0f7c74b80030b3e3d6c2e9817309760f740a38e2b011a42f477581991e4a10c40ed80ef10023aac0e38fd50f2a3c243028ecb00120ecc0fb8f52828f00e407383df1d2e04367ad81730305039e0738f571eb63edc71584571f6e38ac34f8e9700ba05cc39c874b0ea21db4411810d0a2a053408c811b030a3baa086cf5b0006174c0b9855c81cf000c27580dd0a3214a47dc805d0aca10b4010883281bb037434f8e9681bb0464775811b1e1205cc073844d08ca037471540e782323bac08d8f0903c204347ad817320be3f543a881c71e4a3f6471584610e71001e7db8e2a8007000c01c800709520932003c0e7000e38ac2338039011a15140038e2b218a3c94073846702ea3a5c00184c7089a051c0f181f90575051e27389372799001e74b800702363c24073844d02e61ce43a5876d02320b32003c07502ea001c7c588be800f05fc7aa80e702ea3e2c2268e971e82182427380e11c25000e00181471d2d000e010803902ea000c046817f01ce11ac7158f551eb20f6c22681730e7203b424a874b0eb64c5c3f882b50c0618247a0805b1f863c747928f4d038e0ae40038f091ea23d7c0fa830b10e1051e02a81752186000e7ac817f1eaa039c2268f5b00060154027805b1d2e38ac7a088bf0c124c52001ceeb1eb20b1c0b980e7089a119c7ab95a910023f548928f0902fe3d540ba814703323c940ed905f00060824162c491092a3c8c74b420981ce1134ad4880110461ff43fa817f1eaa0f6c0b982090806158c32180090ac207e416242c79dd605fc7aa80e7089a05d40b98e2b007e06cc3a5876d224a0b9a0d9ce2b02e6021439c82c682ff039c226817308d2118c7158f57036605fc7ac41b39c563d5c7ad81b312da131c4a18d2903c505fe34f817f1d2d0b1e74b89cf207e22fa073cf5b01ce3d541718e2b08ba05c40ba87111eb64ce409681750e223d6c6d7830106320d2401c8385205a3d041638e96863319d40738f551eb60b8c715845d02ea1c4446a8173056a0c6430b8749087a263c74b43199eb605d438888d51b5a3e2c1f8811d0e921bc2180c8d5026a401ca51832d203a2f1a179c5731c55039e07381750a310b9e9a68f0883fb1ce421e8e96836705cc25784a31d2e060c7ac40e781ce3d5c0ba81730232046c7f68eeb1e1244947ea8f5b03fa38ac7ec81b31e4907f63a8817308ae1ce42578e96836712bc0fe40e780ba05d46d6910f07c2109424882e71e121464017810d023a046477580e70bde4df2073c1e107c205cc907844b2a4644d43ef8f5901ce12e47ae91250ad21dbc3bf8809036611e41c182b3255d0b9e0ba805d26990b8e01c857285b34d1478442cda24a3baa10dc0e10abd05d601c81750436452ca8593b48437086c1668f59089a3d541ed851502e612cc8a48e97008a125420087f30ff21fec3aa95a90e723d5c2338e2a859b3d6c0ba8039098e13e410d85152842121ca3a8fbf00620f5c29691491d2e3d5c226817308d6431479282bf05c63d7210dc175007214a42db821b089a0b347d8896d098e078c2e48f1b03ea15020f1c64f00423d5c01c80e903c60bbc7af87590986436a166c21b08d238ac0ba80390b6e3d5c7ad805d1eb205cc0c182c9a59a3a5a14cc8210abd086e0ba80390b6e3d5c7ad805d02e652dc31488291eb24b3474b8183012238aa0bac0391b5a3d6c10d8f571bfa104402e8529095a128c20d8fb906ae1a943878117226e024471588bf02e9086e6fe841b08223d6c22a8170830b4494784418388ae05fe1ee84bb26221ce20bac461002a2b420b9c03902e605d479281831c5605fc0f7821b030638ac0bf8f5b030a3b5c0b981191279060e0ba8f25053217847ae8f5b02e616cc7aa818308ce3d5cad687fd0fea43148978ed72af23d0214cc1751e4a0a648628ed6857b0c447a6411f8292051408f852c85333d6c0ba8f2502f23f1c77542079d72242a0c1c173012905d60b98039040e38ac0c18eeb02ea42f476b4183840e38ac01c8f5b0306023476b409580720252148c14500aa07f60e38e9681d7073479240c583963c22057c53d1dd500e608580ff020a3d4474b8e2b057a00e4145888a807304147158039008711847ad40398e9a41c43a587fb0f4e041471580ff1d2e00e40848f2502163d440758dad0086031406381df03ba07640ed8f5d1ea63c2477591af131a0484ad383831e9a02bc7ac9227092a3d047aa82910a7a3d5a021c1091e4a03fc74b827f0e9a41c415e81fd1ebe041471580ff1d2e0424792810b1ea203ac166829905921244021874f1c560194235838f1f62199c7a682f30982071c2be8f088087042c08289cf02163d4407f8e97020a38ac0fe8f5f057a1d3483882cd05920a643a7806502123c940758a0100860b647a682f309820b8e0e38e2f1e110b6624881fd1ebe0354333848b12da493ca108f5505ce1a54aa042c98eb64c1415a82b91e8215e47a64299820a04240858299139e13dc164429987d21d2c3d381fd1ebe04140848f2501fe))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4033804d05fe0d7c0fc800680cf3d740358f5700ce02ba05ac0f7019501367ae80b91ebe136404d8f5303ba01047ac809f00063b5c01c90910f7e011474b80a1009a071405a8f09056a07e4074830b1ea20f3419140cb8d8e3d4205dc065017502e605c807e817740bc11340b981721a7c7aa40b981363d4c18181dd1eb601047ac809f00063b5c28e809d1c5602e40338eeb039a3a5c06380bb00823d641ed80031dae012420087f30fe211d42b181c527163c2205cc0411eb2027c7ad809b1ea60774181809d1c56000c76b80b90116031e22692c8817301047ac809f1eb6026c7a981dd0606027471580031dae14741fa8f5d018e03bc07b8e971ea2013416f80b90fe61fec1698f5708ce3f042ef8f410c3214d444d40b980823d641ed80031dae147402484050802182424880b91e81031e0208f59013e0774181809d1c560f6c0018ed70a3a012483c87f7058a100204ec06508ba03cc817808c81373d6c7ae820300823d640018ed7007207fc26587931e9a02547aa80490a3a0f6c04d8e2b0356019422e80f3011a1d2c3a6874f0fe21fd420084951d2e02843bd8f5f013a4b9c0ec81db0ac63c2477581c302420ef48c4409b80063b5c7ae809b1ebe3ca4045409b800602547ae81ff0072132c3c9820301361da405180a1119502ee2488f2281373d3417e80411eb2195c34c80031dae3d6c7aa851d08b6026c7ab8467072214d48c88c9281370b4c30f940c812b000c76b869f0117073474b407f808a3a5a03ac0df0eee20148af404180823a5c03a804d007212a405b407580ea3d740208e971eb611b4715807f0952039c7ab845700063b5c0b9869f01c23d5428e82992b5901d603a804109523a5a03ac0411d2e00e405d80031dae022c7aa804900ea3c24088809b00823a5c7ad817300720ad404a801f009a015ca548e2b1e82193c032845d038a3c9406b82ef053e3d3411482970f561d3c39e808107b2039c7ab409580820b22045c04101963a5a03ac0411d2e11b401c8dad098e12a403a8f5d1e4602dc8578e2b00fe007c07a80f309123d44792868b05ba3ef49a240758afa5682020c0031dae03ac236804101da3d740f98039014e000c03a8f090afa3e5c0de95a7024e069c04540758006072c76b404180063b5c01c8dad00820fa42338fb5028e053404a80c51fc617dc05381ed0fb201d40f382a92a9501d690780a7005e006c09481270a8220344a540418006010403a8f5480833d5c7ad80c702ea3bac227804082eb3d6c0018ed702e600e40c9808f00a63d548fe889c818f3d5c7ad80031dae05cc22680751eaa14740208eeb0326031c7ae95ad1002208c0e5855f1e120034a9840c78bc23f1a020cf5707b2000c76b851d040605cc6d58daf02ea010497590b9018e0b5c3b787770fea209420286370abd010628e80410ffa20043fa8823080215742ca8499201505d636c8fd72b5902560c98094829b36b401c81470946483c0a681750e7503b671580ed00fd05d67ae80031dae3d6c7aa851d265213ac387941f11aa1c6c3218c9519c211742ea8e2b03263c920a6c0031dae15f40624147899e483c9e08fbf09f214842fb885d260e16e42cf86f1073a1dd2073cf5b00063b5c01c8dad095223bc7df920701ce118c2338f550d4e38ac28e80f51ea202e47a088bf0c122b8a073c4a91f7e0fa426784f9263e159c08b90ae80ff3d642d68f5b00063b5c715803b02e600e4263807f01ce13e422680810e961d443fd876d100e208c36c8eeb028e25b42db8f570982078c21b81d703f61d643ff8f530cce0bfa0a3c4c7007213e42268f5b00063b5c0b98f550de61474ad68f5727823efc90381471e4a06ac2ea8a52828f193c05381730072439417786af1ebe1314350861b064a157a073c0031dae00e42548e97039a072c16c8f2480ff13ac2e98f5b00063b5c715803b02e6039c03f87511046051c91a8f54828f131c00183e31f6225b490384f1263e09642f8842281cf131c7158003028e3ec490380e6828f174c7ad80031dae00ec0b98f5508ba1474afe40e787c613c498f82590846183c45f40dd8a7a0692065c039095502661708eea80eb0f8c02984691ce50116001827e807f000c76b81f303f23c94003c1c51e11000e0038003008a487401f8eeb0232001c7aa8f5b1e3e38ac22e80ca808b00fc77580071eaa3d6c00185d302e61d44411921d1e3e38ac22e856111ba000a01fc0071eaa05cc03a811b1e1202640228e2b007e454c0d9404580ea026408e8031003600a401780451eae36b42338fb505a217bc0b84099800e3d5422d8f5a80eb001c7aa8f5b007201d4226845d05e501d60a880070006026478480dd00ea38ac027921d029901d6792807503520a4206ec0991e123d6c00185d302e600e489287771faa20943a8855d0a2a032c8608e2a819705cc0fe409980ce03747ae81e901ce469c0038263284205240cc8e2b0706158c0228f57007213242b7814d05de000c2e9817300aa016c74b8f4101321ce4076874b01961e9c2629227057a3d7a073cf5b02a201147ab80071eaa000c2e9817300723c941208e2b035202343a888230aba14540a440dd82a201147ab8007000600e42bd92170292037412081a881bb1784001408d807e089a022c04509d6000a022c08d1eb212ec01c824d1d2e001c7aa8495008a) (ReplayFast.packedGroup 6 0x2664ef8da2812b1b9c2d1857f00ee137c27787a306be1122045c08b0d1e168c1d4872d085a1af40838095053a18aa04ac04b0dd20ea434782e909a602cc26f83e68117022c1d4868f0b4615f423e872d07521ba41d092ed074a13bc3c9408b8b4624041cd86c2810b1f44a9e40818be2004c12882530682121401a407f87ea22aa03ac38707921cca035c2610005019e033870f001a2882033c04d06f22882026c76b00290126b2189ce80871bac3078532805700ac0528019014e0974345867080832b843878ce1134a191431f8cdb0fce3372013c6fb004d00fe53f8b03156a0854a978a9680772c0c38989cb15ed00de01f92ad0076001c38786ff089a0d3448e80030042010400687b300da188c0268067152e012474d8deb1d464364021904d006a1d2c01b805b010a47fc000813715d1019e01f80030e1e4ab4006806d0c42001c4e782830d8e3912026c03f123a00ec01092ad0f66253411784090d4e0ac47f591b4809300fc003800d00060d34301844d009238dc86c87a510761932024c00d0c06113470940438462217c1194041800e00fc01d8021123a1bfc02b8803105e409c12a87d304660dcc29d911108d500fe01086ff007e17bc01d822d05aa53ec3d6941e807f00ec8a0926f01b208b420493190076450493780d9045a40a493c86ed2aa224fc8f1816d00ae016c07180d32a1213c41df839f044206ec465403d827a170a01dc03b292617d4a1f868d292e001c3d780ab1f721b1c9c7873300421da201dd43f0832524c387830d11b2238c401824315d244a458186eb09e22bdc56e85990df219e43898a970656282c0b1827d0a822bc438685ad114500e608b88ea800f001c46c870f0dfe50fca4994970486119420c86eb1ef20084401956102c60464ad9837d2096040c434961309e2235c76d40078042001c028880308d24c62003c6ff000e119430788e0800f00140b1931908ce3de2002c051020a412a001c005007e000c2318f548007001422680031dae0124715803b000e1d340d9400780063b5c7ad851d02e6012471580411eb20f6c002803b089a00f47a080390fea1004248849527c23a5a002c0491c5600147aa845f000a3d540018ed71eb647f428e800709221c440708c94800f05cc001800523fa3b5c7aa8f5b0a3a290402481a702c6093c0208f59000e3d7425e83db1c5600ec20087f30fe211d414a8563037a3c22003c0051eaa0124715803f00063b5c0b9853d0a6e069c7ad85310a3a11745204005809238ac01f80391f72019c77596751d2e010c0018ed7021e00840248e2b000e3c94020817300721ce43a5876d20be0564892967303d20d347848f531eba1dec3b48045009a273c0028ace80cf00fc7dc84c90042000c76b80491c5600ec0038f2500823d6404f8173007207bc29e804321ca3d7417784bd00ce3d4c0f5873702ba3d444e780f5056d019e01f84c9004201240038f25008200e487c87a90f0218c495789cf0bee2b3a024cfb7007e119c0038f250082000c76b80491dd6064c7e392e523563a5c9c580c48093000c76b8f5b1eaa14740208f5907b6012401f8467000e3c9422d92c91d2e125420087f30eda1b648e58f5c807f00fc7ab80071e4a01047ac80031dae05cc03385d30bc2178c7ad8f5d00d601d40c98e2b0306115c74b95a90d3e20047aa8823246501d60208f5900063b5ca9891f723563c242b4815680d7001c7928039007e07bc10c8169007d019e0038f25007e01047ac8f5707ba000c76b81731f8e38ac01d8f5b0306115c74b95a901861a7c40087f51eaa208cad1851d0922086a01fc03f1dd601047ac8f5700ce56a422a8f5a809b00e4051877b00820132033c0031dae043c0208f5907ba12ec0b980390ffa20044048fd508ee50f406f91252ce60d347ae8f091ea6028c3bd804da4424aba01fc0031dae3bac0208f591eae12ec0b98491007e3d5424a8e971e4638ac958804922be20044028fd50eaa02fc16b403f89223d5c0038f2500721a7c74b803f1c5611a42a280458bc2542a01fc041021a3d62003c03f00823d6404a8f55000e12f40ef809f00063b5c7ad809d1c56071478480450ac6019c9c5804c80cf01047ac809f012a3d5400384bd03be00fc04e8e2b00063b5c28e83db02e6113423382bf1ead01167ad80411eb2001c04a8f55013e12f40ef803f013a38ac1ed82af106a20241628474807f030404a803f1c5601147158f55000e080c0018ed702e63d6c0d585d50a3a117452184b5148101160018ed7012a3d54024800702e61134040875110463d6c2ea9232807f00fc77580451ea2019c7a682fd1c75019e01f8eeb008a3d440018ed7039a1d0c74b404580720bd417882f71ea63d347af80a521f100fe04a8f5500063b5c00382e1007e38ac0228e972592000c76b810f00823d6425e8173089a119c03a8f56807f3f543a880c1012a3d540b990b2800f080c0208f5900063b5c7ae8f5b000e12ec7ab803f00ce38ac01d82270e961db429e809880cf3d740208f59000e12ec7ab84670a7a01360018ed704060694972808a807f3d6c00184611c5600fc22d8f54807f03742d940079eb6001c2308e2b018e01fa003c0b91ebe026c7a981dd1eb63d740208f59013e000c76b8039000e38ac01d80f301760bfc01f835e800f02e47af809b1ea63d740018ed70072)) (q (ReplayFast.packedGroup 6 0x25e070821d070205cc0018f2f1e4238647998e8704f6125456e4031a60617c40b68031005200bc28181130222125c7d9870f012d044e387801b005e00a4018817711fa024c90e821d02da0cf438080970702044c1fb837126f605ec070817308a605c20bdc1ff005218aa0bbc0310036140c075891882032b041088af6815f21a4763409782da0cf401780af012d03ae08080eb02da00bc2878fb3067a05dc38780ae82ef05b419e919706e105ce1068866820303ac01881010e8257cc0b687012b8a16a442b91970227143c19e87dd1239040637f80eb02da0cf40a4841b0c6a127a075c031005200bc3b281111fda1edc080801b005200bc075411182da118cae241018062006c27f828881d71bfc20688768073221cb34811300ca03aca3080390b8e560c9e484408073221c1f2802100ca1a340758147021603fc01c81110fce177408086ca8223017c81391d3060a109201cc6ff022e00e421c82512c4e183c20f83390f190406a4986ed0bea3fc4080870f08421e240b941019fda16ac2168101075503aeb34877325ba55fa032c0210fce0e1c0758064820b17cc1f940eb84e249bc3c3406587ca008408981470216041434686ff02ee044439a948d06ea14e40b693190c3220442f985b501d647f403241118042044c1f28147021604140bd816902da421c38889cf0222039a0bdc11302f61cbc1e9417b8042051c085969e82ef1bb498c411380421f9cb3483e50226112c2f9931882eb17bcb1d4173870224fa0b5c57b2c164eb4297415d884610a402c86d482b3140c8fe8543050215020abc02f00363fcc3f541318f020c5a08fc0a103363c8a00bc41b002e04c402d811e829b1c3c0934147acd217740e84129883622aa093c04d1465047e08f8534824b0494387800d1495049638780791496049452482690c7e291a092c70f0c9e00545254121810e38f403cc70f141601e43218a0680f3002c3878a0b024204942ad807901d504965058067024a27ec0bb8846824b003450541219416280c50285f900cd044610e88a508a1043e1078ffc817f5a3c05f409181224f32086c68b05d5041e2fb8912811b1174046404582120112081c58d2a9d03de37f847281eb143443040f3889a1ef2077c13d09fa06c417c946911bd03b62cb82c10586512a075c70f01cf013456840818672020413b40e58df621642e18ff507ea52841a5408b811644a2009c5f12d1e004c40c84810681037ea748bea804b17b401240cb844a2502034c90900d2032c26b8b9e819709e406540dd822e47ac258890c81af0e1c0e9816b04d901a603480cb8e1e2e82034c0d7002a032c3848069173e23cc2eb8f8d169a2a3c03fc37b00d501a600a86870be21bd4584806107561c5c06e8b8911b208fc03f806881bb1bfc35584a523b5032e06580d78c862e72065c9090fcd01a6034890500f5031e35588f323b60a344738942818b0174a1f40c18cb64a6c1c440bf8102004205dc625127501860608aad017e1c3c61b864518620184abe804080c302fc556870f186e1914618941f0bde03049c680bb0a2a0b5403092aa817f2ab4619870f017d02ee00680ba8187016433940c1981a1c3c17d8c36817f18fc61b40bb8e1e30da05cc37b000502be1c0849a815733dc1248af0813f0924505409180ee197a03ec5f12b0901e620a88aa801713ac37f868d0016159c3c191ab022e1394a9d400b8e1e002a032c0e50d39002e81e800b0b7e13c405588dd01721e0c27580b5029221a404880af0ba602ec102807900ca3b8203cc07908e2322403e870c80f332cc03e8b0280cb12f4032809f198633f45cd8c9f066e33642d7846f00f21e8441b8333066902ee43481491d9d02be057880b030e4e2c76885691d61024605588dd10d205243c184eb017202d4048800b1bea082c45c40b98d1a13ac3c1939711ba02ac04885bf001602e414d814910d2380205cc68d09d61e0c9cb88dd015613c400594d701723ccc05d8a4b08be11647ba81131eed02ee0c0817b1db21de477740b981560e0205ac8c714d502be52e8cd90aa2327a055c68d015e02cc2df84f1003e02aa059d5390c2502be27584f10d1a16fc00585e50b4a024437f80af0c221c3c212888d034606ac1bd8361220902be27885bf0be602ae2f79199271d024627885bf09d6002c34686ff0122184ca1f86ed00a60a6c8cd409189e2014427b8090814719e42a5409d868e2d4a005c5e10bc60084005409b8be6185a04ad5f7149d022e34282ab2b3d00ee01d8ac080ef168c1a782cb00ee022c2d1868f0136025402f825504ae1bfc28582328137168c03b808b0d1e095c216834f204e029c2d3809b015e22da04dc22f26a5025648a84b680ef01dc04a85a31f7502560dc80a30bf501de04a8235013a01dc23e847f26da169c05580b301364ff427783bc8137026c9b6899d107e1a3c36584ef024902ce04a823500ee4db423f85a72d4602ac3478095046a01dc9b6847f0b4e0274273862b015e0e9c37690e90e221ad40c540af8e5e1da436540ab812a08d403b85c926d901de04a809d0b4602ac27780e3036e01dc11c8582813b1a3c2d1809c815718ac16d84e7014b1c3c0c5409d8032257c43d4077836e4fcc03b409b8e4a1ba41d240958d1e022c04a848326a60a9c052936d0b9a18aa04ac68f0b46025439683952519) (q (ReplayFast.packedGroup 6 0x1cc08b86912cd2041a03ec00f003240f410e800906fe01cca6a88130162232a021c91f16cd003e38085032bae40f40048005022e003c014c5a92005003e0b9821d06fe123401b8f3310ea024c97d882a800b002400780050886091c01483ee806342b41764005822e1344018800f00120dfc002841522c21c04021821d0c9250546c4807d002a21fc5d38a6717e204cca51407d8ee619741094043a2c200c43218043000a105408b86bd0d22003c004837f082e101c2818701043a05cc79a807d0a563b1c0438213109a1a0c01b858702f208cc4698ee7024600d2043c691022e1f4432e80a70de101f608b86910e021cb2021c1170d2258aa018c00f00120de2002c00f006247f443e805b028a04640ad800906f20dfc90e821d28424584a94807d006e0014043403786fe087400a80b502e63cca018c00f00120de4004800f076e12cc393916123fa00c407e84e11f1a4874a10815b2a5203f404b810b217900c608b84b30e4e45848fe8009001e0edc17282ed1f1a3c8c126825f01a2449c9288120801f458408b85030e02003c25991fd28421c9c0a08031295e010c487808f11fa0dac3448207006d023e3938117087604143af914905d9013e471806b125d010e085832700420452018c11700fa1af4018832706520452018c00f23fa4584a10802b00fa045c35e835911fa52d425980310cce45248864031801e0e44259402b806600aa007c00f12521c3c8b08407001e00c42d0802b0a56140c2478009006a058c3cf84070a06123c8b0800f00621684015803502c616940048701043e4b7402182a50425010e345811722b219bc07d87d71f9100ae34585ff005500c63cd800e80570a8c0bb400fa2c200ac0078503091e045c38080d88057101c20a811700561af42a3402b801e101c20a8503091e458408b87010e4e14ac35f8587011e058c7d981570e4e552415980d307bd003e20a8503091e1c048a6400980121c040158031001e010c02780c50a061492062d1fd00b64c0c18a850304d63eca027c7010a0600ac018800f0012013c3af88b4809f140c0188701244a0024007804f0b521d740078009008621f48fe404f8e0200242818233001e504c12d40438012003c0188043009e58bc22385030e0208cc75c917d103623f2027d6252c5e13543808d3e808758bc0b48009001e00c401585030e023ecc21d88b48013003c018802b022e140c380800902d2010c06680cb1f660314247804f126603663488910819b010c00481690062045c281870123fa14b40a187270d7e161c07a823b0ec9032e02180092c4a58bc26a8169001e00c408b850314be57cc09783e1050a1d9401a95230e4e221402c8053291a0bb43c081a2808700240b4850322c21a5c6fe9155083a010a027c8cd0de100260278009018b458400780310056045c281870123ee044c8fe93030e4e105c08886bf0942029a047c11723ee47f439384170d7e00d2027c00923fa013c018800923f21c3c2818701011e16a4912821d01c214440b980530702030e79a816508c23862047c503001214ba027c0090a06455408b8031001247e4007870f0056140c3808691009e03840b89303014e007c1f694b70e7e023c05bc17308a1013e007803100561c04449930280131a44004800f006200ac28187012606013c05b901f0c021f742a140b780624c0c004870f0702275a027c03100121c0407a4043822e1afc01885030a8615041f095230a061c0407587048013002402e80b6806f013c46d400982de045c0159421001209ac00e8055125a5522007c03126060f9447c9197006e00c498185f30bea140c77f86950e1e00ac08b870106ce549c0b680430b4a16a42d0820101b623fc182894d001e032c0618055012d030e01885031dfe1c041b3816d008616942d480db060a47f2021c7010062140c77f836702da4c0c34a8117018614cc02186bf0609030e38080310a063bfc1b3816d260617d4a93814500b6031205bc0eb0289029e30088b5009f007448840318dda00c4af68031067a0cec19c802b022e140c3808dfd23fa14b4103872711b500c6018833b067a013c0508035060a1d7c20583390056045c1a880b6809f00c419e833b022e013c8fc814511f6033406c91c91dea10d2027c039067600ac19c81170ce6096c018c33b067200ac08b805f018500ae018833b067a00ac027810d014e00d41f4962f0289043634580310dda1aac335404f80561a2c380805b00aa013c2d486c8809f1c3c015805b01c2017402a81430d46013c1c0821d02e63c847978e8706423862015d207021a00c401586ed0a0607243458fbf23fa105c3528872821b00ac086805f23f90436015810d00b247f20bbc66d0f9a19c2086c02b0d16045c08682ed0032140c29f854302de1d82083c66105d900ae018833b067a045c345802b020e1bb43ea866b0d161b1c3ce408fa5ca23d4047410780620cec08b868b00561afc385402b80621bb401581068227101c8fe402bad1e00aa083c03106760cf4083830504b5041e018833b0e1500c601893030bfa17c42ff868b022e47f4083816d02de4ddc35f803500b20bb43608660820f00c428191fd260617c408b8701020e044420b86bd0d5900c698185ff0bfa00c42f887c50d16045c2818701040e003c35f87650d5a017402780550d4650d427086690e1e) (ReplayFast.packedGroup 6 0xdec0358be480ab1ae402a4059a83a1a3411e961500ab0c9c3654037a83a1a343d780d6806b1aac045402b81c218f407084e700162df464b85f90252322a014c3a928a65a9419c83c109ae49fca9f40238622199cb1e4019947a005e0118a6b002e299c33b80290032297438a80670df6164442c877d00560154527402b89d6019c37d802314d6005c53386770032297438a85910e3e1fbc531803502e600dc24883d505ea01642d494470df61c7c3c8802b12a1016603386fb004629ac00b8a670cee006452e87150b221c7c3f7803702e60f5417a80350922298c3c88a5b10d20ec4015d38704920a4a00bc023001600ac52780850b52005a015c02314d6006452e84710016298c2c580670df61c5433c871f0fde12440b9821d006e0e041d689431e6500a60118a6b0032297438a80670df6284c33d8029149e536c05a885b101e025424e402980ce1bec0118a6b142619ec00c8a5d0e2a00a4533800b14c6162c02c4029804629ac509867b0032297438a80670bd6092c2c8815f12a2226452d812d0cc9008e01481270032008ca6d8a4f14ba1c5403386fb00563d2435286a903ca0a347df8a130d021c7c3da8f6d14ce147c505402b8d0a00a40938023149e0064458806d00be19f43408a67142617c400880810056032403c838100d6289a02fc0670046006452e8029024e536c38a85d70cba289c5098027141500a600c802329b6293c033802914ce19f404f854a805317c400c8a5d036200a4033936b051a1b32011c0230d56006452e814d0362019c458807509d6223c0b987628047008c52d85a90e02006452e85910e2a019ca218a1300be18b4533405f8c3a17c420d84330776002c8fa9199024a15ac10e80b68047006452e871500ce13f409e802314ce057c50981e500da17a445d85d7144d008e01185150be20eec00588d48047019c09e801914ba043c75a8a27103e0ce43f787cb069608fc305805f14250066032812700ee0194093801914ce1bfc3698a6300ce1bec4588a4f0b2a01f453587130cf21c7c3c88087011e54f41969007025a1944011408f8b42293c3698a632b9606b400485091425021e36980858702010a03ec6d300ca049c00c8a670be201f4042833906fe010a042c01914ce1bfca9e407d80ca049c00c8a670d0e17c437f88b10b42141436780850b42056caa240658032299c3698a6300ce0194043812d211e1f043dc807d149e16549cd8679018e29aa03ec38300ce106c0a78a6b2bae00240d696471425019603383310706006453386d314b604d4434939b0b8e023c52785a324ce01f40d6852711be0fd403283ae811f19e43b98a6a810f1b4c53180670b42008c1fa841b149e1e14004859508da284c95e8681101e48aa03ec6d311aa09f47dd83e52a6100663698a6300ce006452785950cfa01f452d83ff10d2170a03ec5a10032293c33e86d314c616540338603006a481c2b6816b025a16c4a209387023a02548f0939b0299006603385a30032141403b814d0e2e01f436f8009142501f63698878803300641a78a6a8033019c37d86d3026a1c4c33b871f0f961e4452d817310d2010c0af81cf00320dfc4988a1280bf091450540598e3e1fbc0b990a1141501560a5800914b5010e0a4821d02e602ba01bca3d02e60f4201aca4f14ce29ac01b803514b500de53386f714d619dc5318a4f0b2a1c4c38f87cb0bd6002449c834b063a226201ac09f0a3500ce0058038805f15d49b64029847e44a200fcdf1012100767b88f33079a3daa00dc70111aa373a00cc067211e0532007cc590422331a004c7010012003c109800f022e1c0443687010a06003c1dc823300321684aeb836d0f09006632e800f8e1e001600a903d0012045c00d8005123627644b8892f28da0cbc10883ad068a1a4411f86be800b003c00d801d033613340028329022e140c00c816709da192cadd80e88033140c2a085d10b9e1982002c00f003600740cd84cd0052045c281801f000a00bc2a085d10032192a017c11702ce058c01a80190c9603a4222853e80330f0c14e8018800b1a4400780290036007400f80050336133406a848b005e045c9ac402f803a007c0b18035022e1a54401840f020a0ba4981853d26dd001600780290036007400f819b000a140c3808543005e0f843e887eb084e3bfc1aa402f8a06003c00d801d0052007c08b852d092e1c9c176955704b5007e08b8503003e582c47e872726c100a6007801b0142007401480a1003e016447e40298142003c00d801d03364b3200ec0050a060074017803328be0cfc48c82a10942168432a401b801e045c2818701006e006c00e80291269006e0048043003602840cd805504ca47f202ac0a10336047c38094f100b2172c3b293908087140c3808682803700dc0028009022e140c38084e105d208cc7e0801b23fa4ca402f86bb0c1e0dec9819697068500de34b80368037050c28187010466096c38085030012050411981430042006a01bc0050012140c38087270d2a582c35d852c80371c0401a8343037d006627189070745003e81e80050012045c281837f043a003ca98801b0c2a1a4400c962b023612343cb80368037006c00cc1170d2258ac28981c0801f40f40b9821d00120dfc28195d71dfa003c00c8ec7039201f424680370266010a00cc019003a045c02d80550ce6)))) (q (q (ReplayFast.packedGroup 6 0x179422e8457003637246e580130355016e02a87711b9e016c230800280b707bc08484f1044206342dd4059858201c202ac6e70eae1502027c0351a461c9437e87010e42277c6898119297e491c68882ed1a360b041fd80f309e2000a025c45b08be34ba023c0030e02011cb3340498c4601b2022c45f1ba900d601a804b0dfa0dec37f8257005e365a01ac6e90dfa00d418483072a7d00d602593ea805f013410a4015842a355a009c05d221d000e387804d006a05c44c5800300222ca400a8c9f0016329c2c58bd10fce0214013802f170a01b46598c95065e088a008d41d000e004400986a6807b02140034003807a2ca460a8015193e2e140b8800b194e313c0d882110ec60eb404280030e6900f60b88033182a2e1419886fb002a327c0b888390016329c2c58927010a32ca00acb85002a2ca40f881710016329c2cb803517a20cbc01e807719121a048038799025a481c64a403d806a2f440b8800b194e165c00a8b290df607c40ca8c890d023f3c1978b2928b6039a01ac03302e1005601e8015006a05c200ac01502e100f601e801d02e100f601e80bf02e100f64c585a30d2205c405d8055036a18aa011c023009a1c3c676402980ee519a011c70f0052008c38c84db0c0601346838c7b17ea0844ac585070f821fa41e883ad204647c40368cfd008a1562014c0230e32136c026870f1a0e31eca6782110a0e1fa441e80f107a200641d687350b5a4c942a48353002e00a41338c3e8047136c09a804d00921fa43878d0718f624ac108802317ea0cbc3cc886b017a519c2e381ad0d25008e26d804d007a4e6ca20886b07a20fd41ff8c3f03aa06b41d68cd10152515449693fd0e521c9439584b727921ccc4ce80228093136c37b87c310a61b6c9af40478a9e0202022c5e90bda342a01dd40902b900be0139364802b00cc003c01500060074a0e869506f601140368273009e1cd44a2808b000e00ec375850f0a1a253430940078d2a507400e8003008a1cd41bd801504e601b40278945011607dcb348055231e002401786ff07d6112c0e980070a1e04ac09d8148805f5074377802f0685011600192be805f048c2a04003822e0074a0e800b0d2a015402c80390ba259a400a90e904de0f2c388902300da013c330862b05ca0054001401d8752002c34a86ff00aa510c017801d0dda3d140238735078a0112023c3a91e8a1bfca21869500aa002c1d080458c56011a00ec02f0066005434a8055075257b487480732cd21c449cc805b00d61ac4397946d04da19847db862b0092011400e406b8042176a02dc03321d21c44b3480730d2a0154a0e826f016657b41d486ff0e6a4afc036804f011619843f5910501fe0e5c174402f8dfe510c017805b0dfe510c376806b25da15dc39a406b8d2a0ea43768f4500be124c2f986eb078a1cbc3308581037225340be405f8ece1b2a02dd1f12a7a0e647504047801216aa001d41700da08fc8a0837b0006011c02b805b17722f540518bf480b709841978ac12a9a2ad202bcb5304c22a5a023c10100da037c130821117890076560882b0039010e2aa854919b10036387800d177e2ae40218c5f008e3184632837b002a22bc035400d8e1e0034632404792ba1f9c62f80438c861c3c632403b8ba24ef4b1a401f8066009c042801f07ea005487487110076010c5748aa3008e2a5a021c03b0066021400a90e90e22020c021806d0006002c00f83f50112009c09a88bf04c208fc5ef8b53013a4d5a01dc033010a005487487110106010c036804f0016000cb34801f07ea022401381350d1a00ec02488bf04c204c430782cf17be2d4c5888bf5035619ec389812d01c900ee00a8ae915462c0c53f8a970e0e1c4c2f6867b065e3b3428b822a803f022401980850d1a1bfc30c8611124a1bacb34805b003e038c06896351106463c00a90e90e22017a00fc68d0c32249430891d31006015c37f86eb00b659a401980850116034c04381bd0376007c03b803a810f43a446587db010d022eb3480e90d6e1b2c184873281131a347db86ff0c32184437588e8810f4fac36540838d1a181c3d78043835e1f9a01dc0850016009c34680390a163a248f896871d421f9c1d686b903ee0d6c07483cb28be06e407b801521d21c44021945d26ca022401d93eb0091009e34680270b4204fcb154027810a002c01c801501061c3ca2e943928ce021c49788f11236009c47140878d1a021c045840f0135022e281800b00721f9c1ae80870e1e59a4225808b06de1d943c3945f0a56240c216408b86ba1f9c0438085001600e400a868d23fa0564210808b02c6200c309408ba3fa0decab2821d02e6030a043c5030dfe08cc8e9805b0fc247f202dc05b28ad0216b4786ab0fc502062aa804080fb2ad43218aae80bf3abc0d080188057085c95f40178ed600ac00b805f0e1e33dc5cd8691166e092c3478cc319fa01f45cd8691166e092c67e872723ee506c259407d8a36336202fc02b002e1c3c02f8cf680cb33cc44a8c6a80bf2724313803780da18ec5784017802e1c3c64f40178ed6002c02f80370e1e17045cd8cf3166e519c67e8c6b0cf6019400b8653026a3364a02878f09ce019c66140798cf60cc44594067815a4e22032c00b19e62e6c0788cd90486458411f859d0266254202fc70f139100de0ba868d006e590c387806d15e2) (q (ReplayFast.packedGroup 6 0x2cbc387802f000a0e041bd871300c60d8cae685470019003e01090230ed24afa005c70f00160004278800329ae18e4032400d80024d9409a800f0a3601044e5800c801f003c884804e809b152c31d8030800301340004057809a015a033c04d0201003e026800e807f013401f4065809a01b202fc04d11810176026951280b70134a0b4059809a246a02ac04d17a9014e0268b3080a301345c5404f809a3162025c04d16ed01260268b66808f01345a94045809a2bda021c04d11e100ee0268c1c807301345894037809a253a018c04d156900b60268adc8053013453f4023809a2a5a00dc04d158100460268aa2800b013463d804d003600141e0902300da00cc000863b1605001602684db17ea0014676892b2b161f2440e80111a0e1b4c0098103009a002c00083ff09d63342008c04d09b62fd40028ced2b161f243c7892b114e006c10880111686161401b802919a1004602680050ba6008c0008011003500160268bf5207a22a4002804d09b62d0c013804d065e000409c801504964fc436b94670f8e212c3a2860c8037013400d80311a0d006e0268c3f09b6084400d8ced2ae223b43e180130fd2171c359401b809a225c016801b009a08442cb84db056a00dc013892a805b013426d8c3f0662225c000802d168600c44548014806301340188c3e805b013461f802d1a0e00c681e804d0da6004c26d80ef19d900b602680010ba60014011401b800a2d0a00cc04d006604e200bc6ab1252017a000c017115a00640008ccd1a06165463b8ba72756006c68587130012133459f88bd006e0c7403d401b802e0064681800118ee4eac00491eb0ee6054c1d680130e2a272a00ccce7002e0004016801910fe20c42e381170b56006a00ccce7005a2e9c09e8c77002e340c1088001199a1654435939b035a30ec00c85ab0b8e1dcc9b68ea0805b2e9c09e8001199a005c681859518ee2cfc0a9944100cd005e000903d174e1b4c009803b1876339c27e813d199a163c38a80170cba342c43f8031294600b200bc153042a0ec2000c4eb002e168c09f8000802f005c4f294d500e618aa01bc0370bce512a00bc013174e30ec456801711da00e201dcba701de339a01cc6e319cd00de38e8855270e1e2c3c78ff50fda0d2c07683d4806b1bec4404031a0461cd4399806d0b5a1a642b8402d87822fc2000c001119d006e000837680330004a214017915a2e9cab58c3a802b19fc95440138026002c02680150e1e33da00ac04d002a1c3c57840158c8e005a009c70f00260134635401380260134679401380260214009804d002a30bca1885c128ce33f400e8b370cf6006a009c04d0026519c67b8cfd0b8219dc4e583ad204600da009c04d19ee013400a8c2f0032004a00dc74700c900663428017019e18e403640139736336400c8b3702be1b6c009401980022e6c4e485d717ca02f466180dd2885005600a804d173500561988015047e42343e48841009a50c4108854b068a005c1d6873523d616b467e85d90cee19e433d8557008633dc6618b370312006200ac04d00360cc4a1880150422152c67b83450cee0eb48f58cfc803701340558015a8621704a4b806d010a33f42f680790072001c59b4013802e010c1fe87a0800300ec00987210e4a006c00086ff04ae01448e186e7006a00c484185410026006c390872500021bfc12b8051238608bc464819d006a00c484180f91d7243840b086e90ef60dd40234001802a013400d8013006a1bfc39286fd0e021c8400080451b8a368c016828715d22a5c10a813705ca0064037819f00962b02022c9df002900060008467002500b66db86e50dfa37643198048802b1c0401681490e4200d4392804505da013437f86fd0029011601690fb002500b6000804d0036004c01a86ff0dfa1b9c0cb819d1aae35741438afd0c125a046b14001802600d43928721005a1b44000402dacfa004a000c0132592004c00d8045033a065c026804f000200b404c4001806a355c6ae82c10001013e00180130dfe1bf438086e7167e2cd411b83fd1ac6014c8878542808b013400d8013006a1bfc39286fd0e021c8411292e505da21a40228014809700d46e88dc5079a363a023c0130036065c37e879e808b004c380819d0291006e00d804500261b9c2dd818f21d5011600987010dce16ecaf4811921d5006e001801b1b9611546e7401b8006006c6e4845b1b9d006e00986ff0e025972009c013003600d4390932a8027004c27a8021087d00ee01a87210d9500b637f86fd005d004e016800308c200b40098d15009e277c68981911a49004e00181510026012c6934013805a1bfc38086e713be150c0098d12805b34bc00d80350dfe1c04016803b1b8a375421188d107c214f42488d4b0e8250246bb8d67051601646d1403b88be000a016cdd908b2000a00dc6e70a7e006c02a802d09d6000c37f8701084600ea016c0550036000c016803b88c20112016c05b0036015401a87230dfe1c943808721084612bc1f08491005a1d04a04803b051605540238d4b1ace0a4c0e682ef0aa6363a02dc01b0006015401a84611b89006e3738541006a1c8436584f500361cd41b2964921f1006e02a80350e421dc46e1805b1b0e006c27a8dcf2786118c6e486cb011a0084145875321f21efc4448dc68037000c02d80550e461bfc37e87011b9e) (ReplayFast.packedGroup 4 0x64017804d00450086029803b001e014200fc011000e0ca408b86bd028d00263b580090e1e004400b8013001a0004032863b00fa06c401f401d8066001a00dc0050002010c01b800f00b1005e0088007006600440038387001a1774744826d0149004603994d5001a008413680030ed6005c00e870f0022019200bc70f004209b4001800d00ca007c008c6390001001e3878006801f092c84687c70f8221443dc83310181001e0068275001e00f40038011089a18f2008c00d0315003e00780070d1e005a007c00d00ca003c02b80b8801f00340028007001e4584013818a801f1bec00680650bda002c09a800f006201e4014400f801a019431d801f0001001e0068065000e00b402a807f001a09d2003c00f010a001c00f400f801a019400093ab0cfa003c01580110492011c024804b0e2e1f3a008c00b0062004400d8067109d003e000867d001a01949d5800b001e3fd431d804500621654381400f80020034032800f004718ec011400f80020034032863b211a00c2006c6b1001e5a7c00686910d9500ae005805a801b008400790230056095c0068711005e010413694d506260c3c20996131e860014014828f0061010600680030e2200bc00082ad04ae4afc005950b01fe3a44323805e801b003c1569023075a1ac400584130722))) (q (ReplayFast.packedGroup 2 0xa2003c0170026002c034858b001200443b5805d000e007400d8005000219dc9d5800d00ca17b42de93470d3211c403a8020801300240088007003217740088007003a00040068065070e09b431c8002803b004400e4019822e4722004c011000e00cc387801f0016002409a876b0022001c00680650002) (q (ReplayFast.packedGroup 1 0x7400093ab0cee0024003800f00c200e42c58015006a18e437087e50006139c010802510923eaa007c76b000a00740008009000e003c00680650c76) (ReplayFast.packedGroup 0 0x70f0ed6005c0098715002200340058065000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35360 : (runProg 6 (evenMask 217) (s35360,get4 s35360 0) p35360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h14 h28 h30 h52 h64 h78 h84 h90 h96 h104 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35360 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z754,(R Z4756 u84 84),Z754,Z754⟩,⟨Z1734,(R Z5516 u96 96),Z1734,Z1734⟩,⟨Z2556,Z6742,Z2556,Z2556⟩⟩,⟨⟨Z163,Z3873,Z163,Z163⟩,⟨(R u52 Z977 52),(R (R Z5073 u84 84) u90 90),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1903,Z5656,Z1903,Z1903⟩,⟨(R u62 Z2792 62),(R Z6928 u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4274 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5185 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2105 u43 43),Z5839,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7300,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z557,Z4491,Z557,Z557⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5357 u90 90),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2344 u125 125),Z6294,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3445,(R Z7778 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z809 u96 96),(R Z4797 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1758,Z5544,Z1758,Z1758⟩,⟨(R u52 Z2620 52),Z6793,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4012,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R Z5097 u84 84),Z1054,Z1054⟩,⟨(R Z1950 u40 40),Z5687,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2848 u56 56),(R Z6992 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4330,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u56 56),Z5251,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2157,Z5982,Z2157,Z2157⟩,⟨(R u126 Z3204 126),(R Z7401 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z593,Z4560,Z593,Z593⟩,⟨(R Z1496 u125 125),(R Z5401 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2380 126),Z6378,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3762,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z866,Z4839,Z866,Z866⟩,⟨Z1797,(R Z5587 u96 96),Z1797,Z1797⟩,⟨(R u52 Z2676 52),Z6832,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4142 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R (R Z5125 u84 84) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1995 7),Z5728,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2865 127),Z7068,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z470,Z4400,Z470,Z470⟩,⟨(R u121 Z1280 121),Z5305,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6054,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3323,(R Z7491 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z650 u78 78),Z4631,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u127 Z1592 127),(R Z5436 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u107 Z2434 107),(R Z6478 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3563⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨Z926,Z4884,Z926,Z926⟩,⟨(R u52 Z1838 52),(R Z5612 u96 96),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2745,Z6890,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z329 71),(R Z4182 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,(R Z5150 u84 84),Z1119,Z1119⟩,⟨(R u104 Z2061 104),Z5772,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2947 57),(R Z7167 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z522,(R Z4441 u96 96),Z522,Z522⟩,⟨Z1370,(R Z5334 u90 90),Z1370,Z1370⟩,⟨(R Z2267 u43 43),Z6134,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3384,(R Z7614 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),Z4680,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5481,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2489 104),Z6670,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u14 Z762 14),(R Z4763 u84 84),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1741,Z5522,Z1741,Z1741⟩,⟨(R u52 Z2576 52),Z6755,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z178,Z3877,Z178,Z178⟩,⟨(R u52 Z986 52),(R (R Z5077 u84 84) u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1920,Z5661,Z1920,Z1920⟩,⟨(R u126 Z2806 126),Z6937,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4288 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5201 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z5855,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z7322 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z569 u28 28),Z4506,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1469 u30 30),(R Z5366 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2348,(R Z6311 u28 28),Z2348,Z2348⟩,⟨Z3452,(R Z7819 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z817 1),(R Z4813 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,Z5549,Z1762,Z1762⟩,⟨Z2652,Z6807,Z2652,Z2652⟩⟩,⟨⟨Z247,Z4028,Z247,Z247⟩,⟨Z1064,(R Z5105 u84 84),Z1064,Z1064⟩,⟨(R u104 Z1954 104),Z5693,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 Z2852 120),Z7009,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4348,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1224 120),Z5256,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2171,Z6001,Z2171,Z2171⟩,⟨(R u126 Z3208 126),Z7427,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z597 u108 108),Z4566,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u126 Z1535 126),(R Z5408 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z6402,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z879,Z4845,Z879,Z879⟩,⟨(R u107 Z1808 107),(R Z5592 u96 96),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u52 Z2686 52),Z6849,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4150 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1098 u30 30),(R Z5131 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5738,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7073,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4406,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1312 u28 28),(R Z5315 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2253,Z6078,Z2253,Z2253⟩,⟨Z3337,Z7516,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z656 14),Z4644,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u127 Z1598 127),Z5446,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u107 Z2440 107),(R Z6538 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z4896,Z943,Z943⟩,⟨(R u104 Z1857 104),(R Z5626 u96 96),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2764,Z6894,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z333 71),Z4216,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1126,(R Z5155 u84 84),Z1126,Z1126⟩,⟨(R u104 Z2069 104),Z5779,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u121 Z2953 121),Z7195,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4451 u96 96),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1379,(R (R Z5340 u90 90) u96 96),Z1379,Z1379⟩,⟨Z2310,Z6158,Z2310,Z2310⟩,⟨Z3390,(R Z7663 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4695,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5489,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6716,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u14 Z774 14),Z4777,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1749,Z5527,Z1749,Z1749⟩,⟨(R Z2607 u116 116),(R Z6769 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3918,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1038,(R (R Z5082 u84 84) u90 90),Z1038,Z1038⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6949 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4295 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),Z5220,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3120 u108 108) u123 123) u128 128),Z7336,(R (R (R Z3120 u108 108) u123 123) u128 128),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩⟩,⟨⟨Z575,Z4528,Z575,Z575⟩,⟨Z1475,(R Z5377 u90 90),Z1475,Z1475⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6346,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),Z4821,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1787 u43 43),Z5566,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2661 u116 116) u123 123),Z6812,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z285,Z4044,Z285,Z285⟩,⟨Z1074,(R Z5110 u84 84),Z1074,Z1074⟩,⟨(R u104 Z1965 104),Z5700,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7053,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4370 u96 96),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u57 Z1242 57),Z5266,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2186 u108 108),Z6026,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7446 u28 28),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),Z4571,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1555,Z5419,Z1555,Z1555⟩,⟨(R (R Z2424 u43 43) u63 63),Z6418,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3801,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z897,Z4860,Z897,Z897⟩,⟨(R u52 Z1821 52),(R Z5600 u96 96),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2725,(R Z6859 u108 108),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z320 71),(R Z4164 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1104,(R Z5136 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2018 71),Z5748,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),Z7079,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z493,(R Z4422 u96 96),Z493,Z493⟩,⟨Z1353,(R Z5322 u90 90),Z1353,Z1353⟩,⟨Z2257,Z6102,Z2257,Z2257⟩,⟨Z3355,(R Z7578 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4655,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6586 u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z966 u84 84),(R Z5059 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R Z5636 u96 96),Z1879,Z1879⟩,⟨(R Z2770 u125 125),Z6900,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z337 7),Z4248,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5170 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5818,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z7253 u28 28) u108 108),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z540,(R Z4464 u96 96),Z540,Z540⟩,⟨(R Z1390 u123 123),(R (R Z5345 u90 90) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2319,Z6186,Z2319,Z2319⟩,⟨Z3425,(R Z7735 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),Z4704,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),Z5497,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),(R Z6727 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4787 u90 90),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1754,Z5535,Z1754,Z1754⟩,⟨(R Z2612 u116 116),(R Z6783 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3988 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R Z5088 u84 84),Z1047,Z1047⟩,⟨Z1943,Z5681,Z1943,Z1943⟩,⟨Z2825,Z6964,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R Z4306 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5245 u96 96),Z1182,Z1182⟩,⟨Z2147,Z5970,Z2147,Z2147⟩,⟨(R u62 Z3181 62),(R (R Z7358 u28 28) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z583,Z4536,Z583,Z583⟩,⟨Z1485,(R Z5392 u90 90),Z1485,Z1485⟩,⟨(R u62 Z2365 62),(R Z6363 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3754,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z4828 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1791 u43 43),Z5572,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u52 Z2669 52),Z6820,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z296,(R Z4134 u84 84),Z296,Z296⟩,⟨Z1079,(R (R Z5117 u84 84) u96 96),Z1079,Z1079⟩,⟨Z1977,Z5711,Z1977,Z1977⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7059,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u14 Z457 14),Z4382,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨(R u121 Z1274 121),Z5292,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2228 107),Z6034,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3318,Z7454,Z3318,Z3318⟩⟩,⟨⟨Z644,Z4584,Z644,Z644⟩,⟨(R Z1578 u63 63),Z5429,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u107 Z2428 107),Z6446,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z913 u84 84),Z4864,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u52 Z1828 52),(R Z5606 u96 96),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2740,Z6886,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z325 71),(R Z4171 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1113,(R Z5143 u84 84),Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z5766,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2943 57),(R Z7131 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4430 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1363 u28 28),(R Z5329 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,Z6118,Z2261,Z2261⟩,⟨Z3373,(R Z7591 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z4668,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5466,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2477 u64 64),(R Z6638 u108 108),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3595⟩⟩,⟨⟨⟨Z156,Z3863,Z156,Z156⟩,⟨Z971,(R Z5067 u84 84),Z971,Z971⟩,⟨Z1895,(R Z5645 u96 96),Z1895,Z1895⟩,⟨(R u62 Z2780 62),(R Z6922 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4260 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5178 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2078 104),Z5828,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7294,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z550,Z4476,Z550,Z550⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z5352 u90 90),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2332,Z6238,Z2332,Z2332⟩,⟨Z3433,(R (R Z7750 u28 28) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4752 u84 84) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,(R Z5510 u96 96),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6737,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z758,(R Z4758 u84 84),Z758,Z758⟩,⟨Z1735,(R Z5517 u96 96),Z1735,Z1735⟩,⟨Z2560,(R Z6744 u108 108),Z2560,Z2560⟩⟩,⟨⟨Z164,Z3874,Z164,Z164⟩,⟨(R u52 Z980 52),(R (R Z5074 u84 84) u90 90),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1905,Z5657,Z1905,Z1905⟩,⟨(R Z2795 u56 56),Z6933,(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4276 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R Z5188 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5841,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),Z7301,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z559,Z4492,Z559,Z559⟩,⟨Z1447,(R Z5358 u90 90),Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z6298,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3446,(R Z7799 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4803,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1759,Z5545,Z1759,Z1759⟩,⟨(R u52 Z2623 52),Z6795,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4020,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R Z5100 u84 84),Z1056,Z1056⟩,⟨(R u104 Z1951 104),Z5688,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z6994 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z427 65),Z4332,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u56 56),Z5252,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2159,Z5986,Z2159,Z2159⟩,⟨(R u126 Z3205 126),Z7404,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z594 u108 108),Z4562,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1497 u125 125),(R Z5403 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2382 126),(R Z6386 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,Z4842,Z869,Z869⟩,⟨(R u107 Z1799 107),(R Z5588 u96 96),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u52 Z2680 52),(R (R Z6844 u28 28) u108 108),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4144 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1089,(R Z5127 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1996 7),Z5730,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2869 127),Z7069,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z481,Z4402,Z481,Z481⟩,⟨(R Z1282 u90 90),Z5308,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6062 u28 28),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3326,(R Z7502 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z651,Z4632,Z651,Z651⟩,⟨(R u127 Z1594 127),(R Z5437 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2435 127),(R Z6494 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3564⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨Z938,Z4887,Z938,Z938⟩,⟨(R u104 Z1845 104),(R Z5613 u96 96),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2757,(R Z6891 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z330 71),(R Z4184 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,(R Z5151 u84 84),Z1123,Z1123⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5774,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2948 57),Z7181,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4444 u96 96),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1372,(R Z5335 u90 90),Z1372,Z1372⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3385,Z7637,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),Z4686,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5483,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2495 104),(R Z6698 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3668,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u14 Z770 14),(R Z4766 u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1743,Z5524,Z1743,Z1743⟩,⟨Z2579,Z6757,Z2579,Z2579⟩⟩,⟨⟨Z185,Z3878,Z185,Z185⟩,⟨(R u52 Z989 52),(R (R Z5078 u84 84) u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1921,Z5664,Z1921,Z1921⟩,⟨(R u126 Z2807 126),Z6939,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4290 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1165 71),(R Z5202 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5858,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u52 Z3079 52),Z7325,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R Z572 u28 28),Z4508,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1470 u30 30),(R Z5371 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2351 62),Z6318,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3454,(R Z7827 u108 108),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3737,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z823 1),Z4814,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z5559,Z1763,Z1763⟩,⟨Z2655,(R Z6808 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u14 Z265 14),Z4032,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1070,(R Z5107 u84 84),Z1070,Z1070⟩,⟨Z1957,Z5694,Z1957,Z1957⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7018 u108 108),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z436,Z4352,Z436,Z436⟩,⟨(R (R Z1229 u84 84) u96 96),Z5262,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2180,Z6002,Z2180,Z2180⟩,⟨(R u126 Z3209 126),Z7437,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4567,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5410 u90 90),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2396 u78 78),(R Z6409 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,Z4847,Z882,Z882⟩,⟨Z1814,(R Z5593 u96 96),Z1814,Z1814⟩,⟨(R (R u52 Z2689 52) u56 56),Z6850,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4152 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1101 u30 30),(R Z5132 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5739,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7075,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z490 u90 90),Z4408,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5319 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2254,(R Z6086 u108 108),Z2254,Z2254⟩,⟨Z3351,(R Z7548 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z657 14),Z4650,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R Z1600 u96 96),Z5447,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2441 127),(R Z6542 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z958,Z4899,Z958,Z958⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5630 u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2766 u125 125),Z6895,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z334,Z4232,Z334,Z334⟩,⟨Z1127,(R Z5165 u84 84),Z1127,Z1127⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5781,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z2961 121),(R Z7217 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z531,(R Z4452 u96 96),Z531,Z531⟩,⟨Z1381,(R (R Z5341 u90 90) u96 96),Z1381,Z1381⟩,⟨Z2313,Z6166,Z2313,Z2313⟩,⟨Z3418,(R Z7691 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z725 7),Z4696,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5492,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R Z6721 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3706,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z777,Z4782,Z777,Z777⟩,⟨Z1750,Z5528,Z1750,Z1750⟩,⟨(R Z2608 u116 116),Z6770,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R Z191 u84 84),Z3955,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1041,(R (R Z5083 u84 84) u90 90),Z1041,Z1041⟩,⟨Z1930,Z5668,Z1930,Z1930⟩,⟨(R u126 Z2815 126),Z6953,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4296 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1172 71),Z5233,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7353 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z577,Z4532,Z577,Z577⟩,⟨Z1476,(R Z5380 u90 90),Z1476,Z1476⟩,⟨(R u62 Z2360 62),Z6350,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),Z4824,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1788,Z5567,Z1788,Z1788⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6814 u108 108),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z289,(R Z4124 u84 84),Z289,Z289⟩,⟨Z1075,(R Z5111 u84 84),Z1075,Z1075⟩,⟨(R u104 Z1966 104),Z5703,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 Z2857 120),Z7055,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4372 u96 96),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨(R u57 Z1244 57),Z5270,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2187,Z6029,Z2187,Z2187⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7447 u28 28),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,Z4572,Z625,Z625⟩,⟨Z1558,Z5421,Z1558,Z1558⟩,⟨(R Z2425 u63 63),Z6422,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,Z4861,Z909,Z909⟩,⟨Z1822,(R Z5602 u96 96),Z1822,Z1822⟩,⟨Z2726,(R Z6865 u108 108),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z321 71),(R Z4166 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R Z5138 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z5761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2940 57),(R Z7091 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z499,(R Z4424 u96 96),Z499,Z499⟩,⟨Z1358,(R Z5325 u90 90),Z1358,Z1358⟩,⟨Z2258,Z6106,Z2258,Z2258⟩,⟨Z3357,(R Z7588 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4656,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5458,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2454,Z6602,Z2454,Z2454⟩,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z967 u84 84),(R Z5062 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R Z5638 u96 96),Z1885,Z1885⟩,⟨(R Z2771 u125 125),Z6910,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4254 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R Z5172 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2074 104),Z5821,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2965,Z7258,Z2965,Z2965⟩⟩,⟨⟨Z546,Z4472,Z546,Z546⟩,⟨(R Z1391 u123 123),(R (R Z5346 u90 90) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2320,(R Z6194 u28 28),Z2320,Z2320⟩,⟨Z3427,(R (R Z7737 u28 28) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),Z4714,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,Z5501,Z1706,Z1706⟩,⟨(R u121 Z2541 121),Z6732,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z806 u78 78),(R Z4791 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1755,Z5536,Z1755,Z1755⟩,⟨Z2613,Z6785,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4004,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z5090 u84 84),Z1049,Z1049⟩,⟨(R Z1945 u40 40),Z5682,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2837,(R Z6972 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z418 65),(R Z4308 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1193,Z5247,Z1193,Z1193⟩,⟨Z2149,Z5974,Z2149,Z2149⟩,⟨(R u62 Z3182 62),Z7370,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z584,Z4546,Z584,Z584⟩,⟨Z1487,(R Z5395 u90 90),Z1487,Z1487⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6366,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4832 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1793 107),Z5575,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u52 Z2670 52),Z6822,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4136 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1082,(R (R Z5120 u84 84) u96 96),Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z5715,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2862 127),Z7061,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u14 Z458 14),Z4384,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨(R u121 Z1276 121),Z5296,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2230 107),Z6042,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3319,Z7461,Z3319,Z3319⟩⟩,⟨⟨(R Z646 u78 78),Z4624,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1579 u63 63),(R Z5431 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2429,(R Z6454 u28 28),Z2429,Z2429⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4866,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1832 52),(R Z5609 u96 96),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2741,Z6887,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z326 71),(R Z4172 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z5144 u84 84),Z1114,Z1114⟩,⟨(R u104 Z2057 104),Z5768,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u57 Z2944 57),(R (R Z7133 u28 28) u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4431 u96 96),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1364 u28 28),(R Z5330 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,Z6122,Z2262,Z2262⟩,⟨Z3375,(R (R Z7593 u28 28) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4674,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5467,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6650,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨Z158,Z3864,Z158,Z158⟩,⟨Z973,(R Z5068 u84 84),Z973,Z973⟩,⟨Z1897,(R Z5648 u96 96),Z1897,Z1897⟩,⟨(R u62 Z2781 62),Z6923,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4262 u90 90) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5179 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7295,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z551,Z4484,Z551,Z551⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5353 u90 90),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2334,(R Z6254 u28 28),Z2334,Z2334⟩,⟨Z3434,(R Z7753 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z748 71),(R Z4753 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R Z5511 u96 96),Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R Z6738 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u14 Z759 14),(R Z4761 u84 84),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1736,(R Z5519 u96 96),Z1736,Z1736⟩,⟨(R u52 Z2572 52),Z6745,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨Z165,Z3875,Z165,Z165⟩,⟨Z982,(R (R (R Z5075 u84 84) u90 90) u96 96),Z982,Z982⟩,⟨Z1914,Z5658,Z1914,Z1914⟩,⟨(R u126 (R u120 Z2800 120) 126),Z6934,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4282 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1158 71),(R Z5193 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z5845,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R Z7303 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,Z4494,Z561,Z561⟩,⟨Z1461,(R Z5361 u90 90),Z1461,Z1461⟩,⟨(R Z2346 u125 125),Z6302,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3447,(R Z7804 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,Z4806,Z811,Z811⟩,⟨Z1760,Z5546,Z1760,Z1760⟩,⟨Z2632,(R Z6796 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4022,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R (R Z5102 u84 84) u96 96),Z1058,Z1058⟩,⟨(R u104 Z1952 104),Z5689,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z6997 u28 28) u108 108),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4340,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u56 56),Z5253,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2161,(R Z5990 u28 28),Z2161,Z2161⟩,⟨(R u126 Z3206 126),(R Z7413 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4564,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1498 u125 125),(R Z5404 u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2386 126),Z6390,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3764,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z875,Z4843,Z875,Z875⟩,⟨(R u107 Z1802 107),(R Z5590 u96 96),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u52 Z2681 52),(R Z6847 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4146 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1092,(R Z5128 u84 84),Z1092,Z1092⟩,⟨(R u7 Z1997 7),Z5732,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7070,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4403,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5313 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6070,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3327,Z7506,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z653 14),Z4636,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u127 Z1595 127),(R Z5441 u96 96),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u127 Z2437 127),(R Z6518 u108 108),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3825,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z940,Z4889,Z940,Z940⟩,⟨Z1848,(R Z5615 u96 96),Z1848,Z1848⟩,⟨Z2758,Z6892,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z331 71),Z4196,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,(R Z5152 u84 84),Z1124,Z1124⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5775,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2951 121),(R Z7184 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z525,(R Z4448 u96 96),Z525,Z525⟩,⟨Z1373,(R Z5336 u90 90),Z1373,Z1373⟩,⟨Z2304,Z6146,Z2304,Z2304⟩,⟨Z3386,(R Z7645 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),Z4688,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2503 u108 108) u128 128),Z6713,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u14 Z771 14),Z4772,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1744,Z5525,Z1744,Z1744⟩,⟨Z2585,Z6764,Z2585,Z2585⟩⟩,⟨⟨(R Z188 u84 84),Z3879,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1023,(R (R Z5080 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1922,Z5665,Z1922,Z1922⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6940,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z387,(R Z4292 u90 90),Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z5206 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5864,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7326,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z573,Z4516,Z573,Z573⟩,⟨(R Z1471 u30 30),(R Z5374 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2354 62),Z6326,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),Z4816,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z5562,Z1764,Z1764⟩,⟨Z2658,Z6809,Z2658,Z2658⟩⟩,⟨⟨(R u14 Z267 14),Z4036,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1072,(R Z5108 u84 84),Z1072,Z1072⟩,⟨(R u104 Z1962 104),Z5696,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 Z2854 120),Z7038,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z440,Z4356,Z440,Z440⟩,⟨Z1235,Z5263,Z1235,Z1235⟩,⟨(R Z2183 u108 108),Z6006,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7444 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z599,Z4568,Z599,Z599⟩,⟨Z1553,(R Z5413 u90 90),Z1553,Z1553⟩,⟨Z2401,(R Z6410 u28 28),Z2401,Z2401⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z885,Z4849,Z885,Z885⟩,⟨Z1818,(R Z5594 u96 96),Z1818,Z1818⟩,⟨(R (R u52 Z2692 52) u56 56),(R Z6852 u108 108),(R (R u52 Z2692 52) u56 56),(R (R u52 Z2692 52) u56 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4160 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1102 u30 30),(R Z5133 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5741,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2936 57),Z7076,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4414,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1341,(R Z5320 u90 90),Z1341,Z1341⟩,⟨Z2255,Z6090,Z2255,Z2255⟩,⟨Z3352,(R Z7568 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z663 14),Z4652,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1614,Z5448,Z1614,Z1614⟩,⟨(R u127 Z2443 127),(R Z6546 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3837,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z961,(R (R Z5057 u84 84) u90 90),Z961,Z961⟩,⟨Z1871,(R Z5632 u96 96),Z1871,Z1871⟩,⟨(R Z2767 u125 125),(R Z6897 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),Z4235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,(R Z5166 u84 84),Z1128,Z1128⟩,⟨(R u104 Z2071 104),Z5784,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z2962 121),Z7221,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4456 u96 96),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1384,(R (R Z5342 u90 90) u96 96),Z1384,Z1384⟩,⟨Z2316,Z6178,Z2316,Z2316⟩,⟨Z3422,(R Z7714 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),Z4702,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),Z5494,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6722,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z783,(R Z4785 u90 90),Z783,Z783⟩,⟨Z1752,Z5530,Z1752,Z1752⟩,⟨(R Z2610 u116 116),Z6772,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R Z192 u84 84),Z3966,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1044,(R (R Z5084 u84 84) u90 90),Z1044,Z1044⟩,⟨Z1931,Z5670,Z1931,Z1931⟩,⟨(R u126 Z2816 126),(R Z6955 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4298 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R Z5235 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7355 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z578,Z4534,Z578,Z578⟩,⟨Z1481,(R Z5390 u90 90),Z1481,Z1481⟩,⟨(R u62 Z2362 62),Z6354,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3752,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4826 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1789 u43 43),Z5568,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2664 u116 116) u123 123),Z6817,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4126 u84 84) u90 90),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1076,(R Z5113 u84 84),Z1076,Z1076⟩,⟨Z1968,Z5709,Z1968,Z1968⟩,⟨(R u120 Z2858 120),Z7056,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u14 Z453 14),Z4376,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u57 Z1245 57),Z5275,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2188 u108 108),Z6030,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z7449 u28 28) u108 108),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z638,Z4576,Z638,Z638⟩,⟨Z1564,Z5424,Z1564,Z1564⟩,⟨(R (R Z2426 u43 43) u63 63),Z6426,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3808,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4862,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1826 52),(R Z5603 u96 96),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2729,Z6884,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z322 71),(R Z4168 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1107,(R Z5141 u84 84),Z1107,Z1107⟩,⟨(R u71 Z2021 71),Z5762,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2941 57),Z7096,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z514,(R Z4428 u96 96),Z514,Z514⟩,⟨Z1359,(R (R Z5327 u90 90) u96 96),Z1359,Z1359⟩,⟨Z2259,Z6110,Z2259,Z2259⟩,⟨Z3359,(R Z7589 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4660,(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5462,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6614 u108 108),Z2461,Z2461⟩,Z3591⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨(R Z968 u84 84),(R Z5063 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1893,(R Z5639 u96 96),Z1893,Z1893⟩,⟨Z2772,Z6919,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z340 7),(R Z4256 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R Z5173 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5824,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7265,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z547,Z4473,Z547,Z547⟩,⟨(R Z1393 u123 123),(R (R Z5347 u90 90) u96 96),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2323,Z6202,Z2323,Z2323⟩,⟨Z3428,(R Z7742 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z742 71),Z4716,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨(R u121 Z2542 121),Z6733,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4792 u90 90),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1756,Z5540,Z1756,Z1756⟩,⟨(R u52 Z2618 52),Z6786,(R u52 Z2618 52),(R u52 Z2618 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4008,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R Z5091 u84 84),Z1051,Z1051⟩,⟨(R Z1948 u40 40),Z5683,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2838,Z6976,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z421 65),Z4316,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1199,Z5248,Z1199,Z1199⟩,⟨Z2151,Z5977,Z2151,Z2151⟩,⟨(R u62 Z3191 62),Z7377,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z586,Z4548,Z586,Z586⟩,⟨Z1490,(R Z5397 u90 90),Z1490,Z1490⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6370,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4836 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z5579,Z1794,Z1794⟩,⟨(R u52 Z2674 52),(R Z6829 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4138 u84 84) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1083,(R (R Z5121 u84 84) u96 96),Z1083,Z1083⟩,⟨(R u7 Z1992 7),Z5725,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7062,Z2863,Z2863⟩⟩,⟨⟨(R u14 Z459 14),Z4392,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u121 Z1277 121),Z5299,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),Z6046,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3321,(R Z7470 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z647 u78 78),Z4628,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1590,(R Z5432 u96 96),Z1590,Z1590⟩,⟨(R u127 Z2430 127),Z6462,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z915 u90 90),Z4881,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1833,(R Z5610 u96 96),Z1833,Z1833⟩,⟨Z2743,Z6888,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z327 71),(R Z4174 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1116,(R Z5146 u84 84),Z1116,Z1116⟩,⟨(R u104 Z2058 104),Z5769,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u57 Z2945 57),(R Z7154 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4432 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1365 u28 28),(R Z5332 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u43 43),Z6126,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3380,(R Z7594 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z713 7),Z4675,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5469,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6658 u108 108),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3606⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R u52 Z974 52),(R Z5069 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1899,Z5653,Z1899,Z1899⟩,⟨(R u62 Z2789 62),Z6925,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4264 u90 90) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5181 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z5833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7297 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z553,Z4488,Z553,Z553⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5355 u90 90),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2336,Z6262,Z2336,Z2336⟩,⟨Z3437,Z7769,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z749 71),(R Z4754 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z5513 u96 96),Z1726,Z1726⟩,⟨(R u121 Z2550 121),Z6740,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u14 Z761 14),(R Z4762 u84 84),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1740,Z5521,Z1740,Z1740⟩,⟨(R u52 Z2573 52),(R Z6754 u28 28),(R u52 Z2573 52),(R u52 Z2573 52)⟩⟩,⟨⟨Z166,Z3876,Z166,Z166⟩,⟨(R u52 Z983 52),(R (R Z5076 u84 84) u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1919,Z5659,Z1919,Z1919⟩,⟨(R u126 Z2803 126),(R Z6936 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4284 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R Z5196 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5848,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),Z7313,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,Z4496,Z564,Z564⟩,⟨Z1464,(R Z5365 u90 90),Z1464,Z1464⟩,⟨(R Z2347 u125 125),(R Z6310 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3451,(R Z7814 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z814 1),Z4811,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z5547,Z1761,Z1761⟩,⟨Z2651,Z6806,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4024,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z5103 u84 84),Z1060,Z1060⟩,⟨(R u104 Z1953 104),Z5691,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2851 u63 63),Z7002,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4344,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),Z5254,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2162,Z5998,Z2162,Z2162⟩,⟨(R u126 Z3207 126),Z7416,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z596 u108 108),Z4565,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1499 u125 125),(R Z5406 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6398,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3776,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z877,Z4844,Z877,Z877⟩,⟨(R u107 Z1805 107),(R Z5591 u96 96),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u52 Z2682 52),Z6848,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4148 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1095,(R Z5130 u84 84),Z1095,Z1095⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5736,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7072 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R Z488 u78 78),Z4404,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5314 u90 90) u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6074,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3333,(R Z7512 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z654 14),Z4642,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u127 Z1597 127),Z5444,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6534 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z942,Z4892,Z942,Z942⟩,⟨(R u104 Z1851 104),(R Z5625 u96 96),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2761,Z6893,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z332 71),(R Z4204 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,(R Z5153 u84 84),Z1125,Z1125⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5777,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2952 121),(R Z7192 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4450 u96 96),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1375,(R Z5338 u90 90),Z1375,Z1375⟩,⟨Z2306,(R Z6154 u108 108),Z2306,Z2306⟩,⟨Z3388,(R (R Z7648 u28 28) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),Z4694,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5488,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6715,Z2507,Z2507⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u14 Z773 14),Z4774,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1746,Z5526,Z1746,Z1746⟩,⟨Z2596,Z6766,Z2596,Z2596⟩⟩,⟨⟨Z189,Z3881,Z189,Z189⟩,⟨Z1032,(R (R Z5081 u84 84) u90 90),Z1032,Z1032⟩,⟨Z1923,Z5666,Z1923,Z1923⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6942 u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4294 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z5216,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5895,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128),(R Z7333 u28 28),(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u116 116) u123 123) u128 128)⟩⟩,⟨⟨Z574,Z4524,Z574,Z574⟩,⟨(R Z1472 u30 30),(R Z5375 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2356 62),(R Z6334 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),Z4820,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5564,Z1765,Z1765⟩,⟨(R (R Z2660 u116 116) u123 123),Z6811,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z270,Z4042,Z270,Z270⟩,⟨Z1073,(R Z5109 u84 84),Z1073,Z1073⟩,⟨(R u104 Z1963 104),Z5698,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2855 120),(R Z7043 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u14 Z446 14),Z4364,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨(R u57 Z1239 57),Z5264,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2185 u108 108),(R Z6014 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3257 127),(R Z7445 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u14 Z603 14),Z4570,(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1554,(R Z5418 u96 96),Z1554,Z1554⟩,⟨(R Z2423 u43 43),(R Z6411 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z887,Z4857,Z887,Z887⟩,⟨Z1820,(R Z5596 u96 96),Z1820,Z1820⟩,⟨Z2719,Z6856,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z319 71),(R Z4162 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R Z5134 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5745,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2937 57),(R Z7078 u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4416,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1352,(R Z5321 u90 90),Z1352,Z1352⟩,⟨Z2256,Z6098,Z2256,Z2256⟩,⟨Z3353,Z7572,Z3353,Z3353⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4654,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5449,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R (R Z6554 u28 28) u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3841,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z964 u84 84),(R Z5058 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1877,(R Z5633 u96 96),Z1877,Z1877⟩,⟨(R Z2769 u125 125),Z6898,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),Z4236,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5167 u84 84),Z1129,Z1129⟩,⟨(R u120 (R u104 Z2072 104) 120),Z5817,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2963 121),(R Z7251 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4462 u96 96),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1389 u123 123),(R (R Z5344 u90 90) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2318,Z6182,Z2318,Z2318⟩,⟨Z3424,(R Z7734 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),Z4703,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),Z5495,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),Z6724,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z791,(R (R Z4786 u90 90) u96 96),Z791,Z791⟩,⟨Z1753,Z5532,Z1753,Z1753⟩,⟨Z2611,(R Z6775 u108 108),Z2611,Z2611⟩⟩,⟨⟨Z194,(R Z3986 u90 90),Z194,Z194⟩,⟨Z1046,(R (R Z5086 u84 84) u90 90),Z1046,Z1046⟩,⟨Z1934,Z5680,Z1934,Z1934⟩,⟨(R u126 Z2818 126),(R Z6961 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4300 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R Z5241 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,Z5966,Z2140,Z2140⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z580,Z4535,Z580,Z580⟩,⟨Z1484,(R Z5391 u90 90),Z1484,Z1484⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6362 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3753,Z35,Z35⟩,⟨(R u65 Z851 65),(R Z4827 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1790 u43 43),Z5570,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u52 Z2668 52),(R Z6819 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4128 u84 84) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1077,(R (R Z5115 u84 84) u96 96),Z1077,Z1077⟩,⟨Z1975,Z5710,Z1975,Z1975⟩,⟨(R u127 (R u120 Z2859 120) 127),(R Z7058 u28 28),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z456,Z4380,Z456,Z456⟩,⟨(R u57 Z1248 57),Z5290,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2226 107),Z6031,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7450 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z641,Z4582,Z641,Z641⟩,⟨Z1574,Z5425,Z1574,Z1574⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6434 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3809,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4863,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,(R Z5604 u96 96),Z1827,Z1827⟩,⟨Z2735,Z6885,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R Z4170 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R Z5142 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2022 71),Z5763,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2942 57),(R Z7097 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4429 u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1360,(R Z5328 u90 90),Z1360,Z1360⟩,⟨Z2260,Z6114,Z2260,Z2260⟩,⟨Z3372,(R Z7590 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z705,Z4666,Z705,Z705⟩,⟨Z1659,Z5465,Z1659,Z1659⟩,⟨(R (R Z2475 u40 40) u64 64),Z6626,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3593⟩⟩,⟨⟨⟨Z153,Z3861,Z153,Z153⟩,⟨Z969,(R Z5066 u84 84),Z969,Z969⟩,⟨Z1894,(R Z5641 u96 96),Z1894,Z1894⟩,⟨(R u62 Z2777 62),Z6920,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4258 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R Z5176 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5826,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7274 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z548,Z4475,Z548,Z548⟩,⟨Z1430,(R (R Z5350 u90 90) u96 96),Z1430,Z1430⟩,⟨Z2325,(R Z6218 u108 108),Z2325,Z2325⟩,⟨Z3430,(R Z7748 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z745 71),(R Z4751 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1717,(R Z5509 u96 96),Z1717,Z1717⟩,⟨(R u121 Z2544 121),Z6735,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4794 u90 90),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1757,Z5543,Z1757,Z1757⟩,⟨(R u52 Z2619 52),(R Z6789 u108 108),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4010,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R Z5096 u84 84),Z1053,Z1053⟩,⟨Z1949,Z5685,Z1949,Z1949⟩,⟨(R (R Z2847 u56 56) u63 63),Z6985,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4320 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1203,Z5250,Z1203,Z1203⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7379 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z589,Z4558,Z589,Z589⟩,⟨(R Z1495 u125 125),(R Z5398 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2377 126),Z6374,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,Z4838,Z864,Z864⟩,⟨(R u107 Z1796 107),Z5582,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u52 Z2675 52),Z6830,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4140 u84 84) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1086,(R (R Z5122 u84 84) u96 96),Z1086,Z1086⟩,⟨(R u7 Z1993 7),Z5726,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,(R Z7064 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z464,Z4396,Z464,Z464⟩,⟨(R u121 Z1279 121),Z5301,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6050,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3322,Z7490,Z3322,Z3322⟩⟩,⟨⟨(R Z649 u78 78),Z4630,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1591,(R Z5433 u96 96),Z1591,Z1591⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6470,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4883,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u52 Z1834 52),(R Z5611 u96 96),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2744,Z6889,Z2744,Z2744⟩⟩,⟨⟨(R u71 Z328 71),(R Z4176 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1118,(R Z5149 u84 84),Z1118,Z1118⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5770,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z2946 57),(R Z7159 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z520,(R Z4440 u96 96),Z520,Z520⟩,⟨Z1369,(R Z5333 u90 90),Z1369,Z1369⟩,⟨(R Z2266 u43 43),(R Z6130 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),Z4676,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1675 1),Z5471,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u104 Z2482 104),Z6662,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3609⟩⟩,⟨⟨⟨Z162,Z3868,Z162,Z162⟩,⟨Z976,(R Z5071 u84 84),Z976,Z976⟩,⟨Z1902,Z5655,Z1902,Z1902⟩,⟨(R u62 Z2790 62),Z6926,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4272 u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1146 7),(R Z5183 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z5838,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7298,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z555,Z4490,Z555,Z555⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5356 u90 90),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2342 u125 125),(R Z6278 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3443,(R Z7772 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4755 u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R Z5515 u96 96),Z1729,Z1729⟩,⟨(R u121 Z2551 121),Z6741,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35360 ok35360)
