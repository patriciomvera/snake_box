import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s14778 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 720650713075810312) (lf 548875) (lf 548875)) (lf 12282388643) (lf 1040507) (lf 1026930676404617288)) (node (node (lf 1695879) (lf 828753600967917590) (lf 1695879) (lf 1695879)) (lf 1630403) (lf 3424567) (lf 1117018059967332392)) (node (node (lf 6375596055) (lf 828755801064947750) (lf 6375596055) (lf 6375596055)) (lf 12396644407632502259728) (lf 3441023) (lf 8412616117599299239990)) (node (lf 26940786647049) (lf 15235375275) (lf 136348770959418) (lf 1144019866924875840))) (node (node (node (lf 1122437) (lf 7453277314084833198088) (lf 1122437) (lf 1122437)) (lf 9076653869361651925142) (lf 3227907) (lf 94561892663336)) (node (node (lf 10805715085) (lf 6494019610548032061466) (lf 10805715085) (lf 10805715085)) (lf 15503794375) (lf 3457353) (lf 1026915279751823404)) (node (node (lf 106113677910169) (lf 101166881636400) (lf 106113677910169) (lf 106113677910169)) (lf 12913288357932668928030) (lf 9328607272) (lf 1035927976699232310)) (node (lf 59926403964965) (lf 2089199) (lf 6443188235) (lf 8486529204579442917448))) (node (node (node (lf 9740205152083120300038) (lf 7010456379322219577356) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1564735) (lf 3244303) (lf 1116992771199516712)) (node (node (lf 10268893331) (lf 855785095008075808) (lf 10268893331) (lf 10268893331)) (lf 1646729) (lf 3391845) (lf 1116987273641558060)) (node (lf 12013887651) (lf 1892579) (lf 94567328858156) (lf 109957203165242)) (node (lf 3288719399) (lf 974931) (lf 1117019160754192486) (lf 125351037239386))) (node (node (node (lf 42334217707533) (lf 7305649320498383061004) (lf 42334217707533) (lf 42334217707533)) (lf 9371810785588483047582) (lf 3457321) (lf 109957605818408)) (node (node (lf 50031738740763) (lf 7453250307880231714852) (lf 50031738740763) (lf 50031738740763)) (lf 7449731143) (lf 3424633) (lf 900819985864540214)) (node (lf 125355399856260) (lf 15504007335) (lf 1035927976698888203) (lf 1144039658134208570)) (node (lf 35737416622121) (lf 8523800631) (lf 1026915283241828396) (lf 9372063008604333998182)))) (node (node (node (node (lf 1204357) (lf 828752500516749320) (lf 1204357) (lf 1204357)) (lf 1499191) (lf 25502367852) (lf 125354526933068)) (node (node (lf 7600842271574581133446) (lf 828750302701420570) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 15235342531) (lf 3440955) (lf 7379517379178834346028)) (node (node (lf 12819112095) (lf 792724799788285990) (lf 12819112095) (lf 12819112095)) (lf 16577716423) (lf 10200875019) (lf 100061598548022)) (node (lf 1333091880732491784) (lf 15168258218) (lf 1026926274868150283) (lf 9371981922920320254016))) (node (node (node (lf 73735) (lf 936849886690279432) (lf 73735) (lf 73735)) (lf 136901614297241) (lf 3449251) (lf 94564442800168)) (node (node (lf 11879456905) (lf 855785094605422618) (lf 11879456905) (lf 11879456905)) (lf 44535120453641) (lf 3178833) (lf 9150449846254446313516)) (node (node (lf 105563922088088) (lf 936857586492899398) (lf 105563922088088) (lf 105563922088088)) (lf 53332690018385) (lf 125351036780555) (lf 9371972910223507357750)) (node (lf 59926403915789) (lf 17114718415) (lf 136347495645195) (lf 9372062992111659581512))) (node (node (node (lf 900803497552822404) (lf 6051252709085342334988) (lf 900803497552822404) (lf 900803497552822404)) (lf 69823350956063) (lf 3211543) (lf 5100748840)) (node (node (lf 12282159251) (lf 891800693055733792) (lf 12282159251) (lf 12282159251)) (lf 12175202411205714526218) (lf 3408231) (lf 1035922479141044268)) (node (lf 2751766563) (lf 195720318328930) (lf 1035922479140667403) (lf 6040420410)) (node (lf 7449468967) (lf 811059) (lf 10201022504) (lf 1035953265466703962))) (node (node (node (lf 79174300680324) (lf 828753600296828940) (lf 79174300680324) (lf 79174300680324)) (lf 175926223028256) (lf 3457325) (lf 6040420392)) (node (node (lf 270363) (lf 7453277329477995986980) (lf 270363) (lf 270363)) (lf 14966989007) (lf 3539321) (lf 1026920777309962294)) (node (lf 30239724216359) (lf 9076870067985174806694) (lf 109960491499578) (lf 8412616123096857378880)) (node (lf 11215908654132681310224) (lf 16712130743) (lf 109961363914810) (lf 630578720528236552)))) (node (node (node (node (lf 1335435) (lf 738665111585325064) (lf 1335435) (lf 1335435)) (lf 11437512784544503578646) (lf 14093884496544902398014) (lf 136349643374682)) (node (node (lf 5435957261) (lf 720660608680460314) (lf 5435957261) (lf 5435957261)) (lf 1646725) (lf 3375425) (lf 8412535047308448284716)) (node (node (lf 14966579355) (lf 936849888703545382) (lf 14966579355) (lf 14966579355)) (lf 16510599318) (lf 105563317338123) (lf 1116992771199696950)) (node (lf 10994466657705893576714) (lf 7315497005) (lf 1144019866924613643) (lf 1144024264971223112))) (node (node (node (lf 1122439) (lf 7674701293364533772296) (lf 1122439) (lf 1122439)) (lf 136351858475160) (lf 3227913) (lf 100059450884136)) (node (node (lf 14027202705) (lf 6272631663363885400096) (lf 14027202705) (lf 14027202705)) (lf 14027399367) (lf 3391835) (lf 8412616112101741101100)) (node (node (lf 2617548835) (lf 891817185730150462) (lf 2617548835) (lf 2617548835)) (lf 1585320401457315920) (lf 819749693805658123) (lf 900825483422728250)) (node (lf 97318390292645) (lf 140203773452463) (lf 126450683084811) (lf 139646433181772))) (node (node (node (lf 221195) (lf 7010483400919983849484) (lf 221195) (lf 221195)) (lf 140200686117039) (lf 3391773) (lf 139646432919592)) (node (node (lf 101715631349911) (lf 828753601907441700) (lf 101715631349911) (lf 101715631349911)) (lf 1495239061920104460) (lf 3285391) (lf 1035922479141093420)) (node (lf 6778331173) (lf 1876195) (lf 100064886734902) (lf 139646433067066)) (node (lf 12819243183) (lf 2023603) (lf 10201284648) (lf 1144050653250650202))) (node (node (node (lf 1187979) (lf 101164465717260) (lf 1187979) (lf 1187979)) (lf 106115288670369) (lf 3244337) (lf 139646433067048)) (node (node (lf 156132798840844) (lf 909828290805055524) (lf 156132798840844) (lf 156132798840844)) (lf 16040714443) (lf 3391869) (lf 864791189114060854)) (node (lf 819750800901554310) (lf 1892553) (lf 6040272907) (lf 1026926274868248640)) (node (lf 12953460909) (lf 2023655) (lf 125354526933050) (lf 6125039683181291503624)))) (node (node (node (node (lf 1597603) (lf 7674593206973476683784) (lf 1597603) (lf 1597603)) (lf 101717107957911) (lf 140204243271870) (lf 1117018062114979940)) (node (node (lf 3288604689) (lf 828752501724708890) (lf 3288604689) (lf 3288604689)) (lf 12027628456416746422278) (lf 3522881) (lf 900814488306401324)) (node (node (lf 1318945) (lf 7674737338654227218470) (lf 1318945) (lf 1318945)) (lf 12765696389844702937114) (lf 94567328481320) (lf 1035927976699183158)) (node (lf 1417261) (lf 69826438291503) (lf 125353654517836) (lf 1144024264971337800))) (node (node (node (lf 1122313) (lf 6125012663782550487052) (lf 1122313) (lf 1122313)) (lf 11585104751532957909034) (lf 3244301) (lf 100061598367784)) (node (node (lf 97866870866067) (lf 7674584212968361459744) (lf 97866870866067) (lf 97866870866067)) (lf 114912455614601) (lf 3318163) (lf 94564040409132)) (node (lf 15235063971) (lf 6913040483) (lf 864785690750451723) (lf 1026926274868150330)) (node (lf 95119165653132) (lf 1712305) (lf 1117018061242564708) (lf 1035953265466703948))) (node (node (node (lf 1269899) (lf 6125057699778824273932) (lf 1269899) (lf 1269899)) (lf 864796144030826654) (lf 3178789) (lf 1116998268757737512)) (node (node (lf 101165808427158) (lf 747687704002871332) (lf 101165808427158) (lf 101165808427158)) (lf 6376005711) (lf 3391859) (lf 9371972904725949218860)) (node (lf 125905692565637) (lf 13208400242012121219142) (lf 100064886997046) (lf 125351037239354)) (node (lf 16040452267) (lf 8523817079) (lf 136349643374632) (lf 1117019159478976608))) (node (node (node (lf 1302667) (lf 6272586621870053474326) (lf 1302667) (lf 1302667)) (lf 869299194036617376) (lf 3473717) (lf 136347495645224)) (node (node (lf 2080595991) (lf 7674737337554715590692) (lf 2080595991) (lf 2080595991)) (lf 1712209) (lf 3539325) (lf 8486367065097252634678)) (node (lf 8486322024707295297670) (lf 136354878750920) (lf 125353654517818) (lf 1026926274868363328)) (node (lf 1466419) (lf 25233924214) (lf 900825488791502912) (lf 7010483398720960593928))))) (node (node (node (node (node (lf 548899) (lf 8781370829800298774536) (lf 548899) (lf 548899)) (lf 12282388627) (lf 1007707) (lf 1035937875659374664)) (node (node (lf 1433759) (lf 6051252716781923729434) (lf 1433759) (lf 1433759)) (lf 1663171) (lf 3522871) (lf 1144039658134208552)) (node (node (lf 6375858207) (lf 828759099599880230) (lf 6375858207) (lf 6375858207)) (lf 14027448521) (lf 3539327) (lf 8486403093894271664182)) (node (lf 1333091880732508196) (lf 15973761226) (lf 139646432919563) (lf 9150611986836148224064))) (node (node (node (lf 11074117765) (lf 792708307113869320) (lf 11074117765) (lf 11074117765)) (lf 9076626847213796245654) (lf 3252619) (lf 900814488306286632)) (node (node (lf 11879456909) (lf 828755800259641370) (lf 11879456909) (lf 11879456909)) (lf 8486430125394151096454) (lf 3195211) (lf 1116987273641410604)) (node (node (lf 106113677861009) (lf 855780692129726512) (lf 106113677861009) (lf 106113677861009)) (lf 17114587343) (lf 105557411561483) (lf 1116992771199860790)) (node (lf 59926403964941) (lf 1958095) (lf 9328918618) (lf 9150611991234194735176))) (node (node (node (lf 684626317392527492) (lf 7305604284502109274124) (lf 684626317392527492) (lf 684626317392527492)) (lf 35738356244535) (lf 3293455) (lf 1144014369366392872)) (node (node (lf 100615985504407) (lf 891813892027105312) (lf 100615985504407) (lf 100615985504407)) (lf 1663051) (lf 3424613) (lf 1144008871808434220)) (node (lf 15235113123) (lf 1859779) (lf 94564442800139) (lf 1026930672914726970)) (node (lf 7449485359) (lf 974899) (lf 1144040757645852683) (lf 126450683084890))) (node (node (node (lf 5167751181) (lf 7453223273088327909388) (lf 5167751181) (lf 5167751181)) (lf 1144019320927797406) (lf 3244331) (lf 1026930672914726952)) (node (node (lf 10604470410) (lf 828759099465662500) (lf 10604470410) (lf 10604470410)) (lf 7449862223) (lf 3449251) (lf 100060658876470)) (node (lf 1026915284114751620) (lf 16040911047) (lf 1116992772475125814) (lf 1117019159478976570)) (node (lf 35737416605737) (lf 7986798647) (lf 1116987275789402156) (lf 5682227753418909384712)))) (node (node (node (node (lf 1335429) (lf 7305649318299359805448) (lf 1335429) (lf 1335429)) (lf 34638307581975) (lf 2089087) (lf 136349643374668)) (node (node (lf 1187857) (lf 7010483408616565243930) (lf 1187857) (lf 1187857)) (lf 1646787) (lf 3506491) (lf 819749695282135084)) (node (node (lf 14966595743) (lf 855785095410728998) (lf 14966595743) (lf 14966595743)) (lf 14966907031) (lf 94568200896523) (lf 100062001201206)) (node (lf 1400875) (lf 130857051963562) (lf 1026926277485690944) (lf 9372062987713613070400))) (node (node (node (lf 188423) (lf 101164197281800) (lf 188423) (lf 188423)) (lf 136902151184537) (lf 3547567) (lf 1026915279751708712)) (node (node (lf 14026940553) (lf 101165405241370) (lf 14026940553) (lf 14026940553)) (lf 48933166964745) (lf 3244369) (lf 900814488574951468)) (node (node (lf 105563922088080) (lf 108863999901766) (lf 105563922088080) (lf 105563922088080)) (lf 53332690018337) (lf 125353654517800) (lf 9150620988537844842550)) (node (lf 11068262641749675245580) (lf 17114718383) (lf 136348770959450) (lf 6443188300))) (node (node (node (lf 900803498022609030) (lf 6125039685380314759180) (lf 900803498022609030) (lf 900803498022609030)) (lf 69823216705591) (lf 3227927) (lf 6442926120)) (node (node (lf 12282224791) (lf 936836689329520672) (lf 12282224791) (lf 12282224791)) (lf 113263322349706) (lf 3424615) (lf 1116987273641672748)) (node (lf 6778298403) (lf 1603340847750594596) (lf 1035922481624170540) (lf 6443073594)) (node (lf 7449600047) (lf 679987) (lf 105563317338152) (lf 1117018059967332442))) (node (node (node (lf 94567664820362) (lf 747674509863337996) (lf 94567664820362) (lf 94567664820362)) (lf 175926222913568) (lf 3506477) (lf 6443073576)) (node (node (lf 2214813709) (lf 7674638258362913259556) (lf 2214813709) (lf 2214813709)) (lf 16040730831) (lf 3187075) (lf 1035927976698921014)) (node (lf 56628540153895) (lf 1892581) (lf 5100748807) (lf 8486403099391829803072)) (node (lf 106114751783085) (lf 17114783975) (lf 10201169978) (lf 5903651732698609958920)))) (node (node (node (node (lf 1597579) (lf 6272640657369000624136) (lf 1597579) (lf 1597579)) (lf 11437512780695877238806) (lf 140204310388927) (lf 139648178307162)) (node (node (lf 2214731785) (lf 6125057707475405668378) (lf 2214731785) (lf 2214731785)) (lf 1876101) (lf 3408193) (lf 9150404810258172526636)) (node (node (lf 12819095703) (lf 101166210547750) (lf 12819095703) (lf 12819095703)) (lf 16510402710) (lf 10201333771) (lf 1144014369366573110)) (node (lf 11745468587) (lf 1639370194458083372) (lf 1144019867797536832) (lf 1026930672914874440))) (node (node (node (lf 1237127) (lf 855758701897170952) (lf 1237127) (lf 1237127)) (lf 1116998273120780440) (lf 3293449) (lf 864791188308672552)) (node (node (lf 10403111059) (lf 6493992592248802672672) (lf 10403111059) (lf 10403111059)) (lf 1646791) (lf 3490139) (lf 8486403088396713525292)) (node (node (lf 2885984291) (lf 936853182003937342) (lf 2885984291) (lf 2885984291)) (lf 1585320401457315872) (lf 819749699509993516) (lf 105558217064506)) (node (lf 95119232770189) (lf 1958097) (lf 136347495694347) (lf 125351037239372))) (node (node (node (lf 352267) (lf 7305631306099873546252) (lf 352267) (lf 352267)) (lf 140200686117023) (lf 3440925) (lf 900825483422728232)) (node (node (lf 101715094462601) (lf 7305658340891777351716) (lf 101715094462601) (lf 101715094462601)) (lf 1495254455284244492) (lf 3309935) (lf 1116987273641721900)) (node (lf 6778363941) (lf 1876133) (lf 864791188308672523) (lf 125351037190202)) (node (lf 16040468655) (lf 1859763) (lf 10201333800) (lf 1035953265466703968))) (node (node (node (lf 1302673) (lf 891789697939456012) (lf 1302673) (lf 1302673)) (lf 106115624272048) (lf 3375413) (lf 6443188264)) (node (node (lf 1302559) (lf 936849888569327652) (lf 1302559) (lf 1302559)) (lf 14966972615) (lf 3416479) (lf 864791190053584950)) (node (lf 1035923583015338118) (lf 2040037) (lf 9328869434) (lf 1035933474257207360)) (node (lf 11879686289) (lf 2023607) (lf 126454038577210) (lf 6272613635771236352008)))) (node (node (node (node (lf 7158066364012550996100) (lf 747672310840082440) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105015777091735) (lf 140204243140798) (lf 1144039659879252068)) (node (node (lf 5436088337) (lf 7010501423015074758682) (lf 5436088337) (lf 5436088337)) (lf 12027736546106405347334) (lf 3547567) (lf 94563100737580)) (node (node (lf 6509830175) (lf 891803991590617126) (lf 6509830175) (lf 6509830175)) (lf 12765696388194831515674) (lf 100059182333963) (lf 1116992771199811638)) (node (lf 26941055131685) (lf 1648378493358686254) (lf 126450682920971) (lf 1026930672914923592))) (node (node (node (lf 40134926016521) (lf 6272586616372495335436) (lf 40134926016521) (lf 40134926016521)) (lf 11585104751532957909018) (lf 3326221) (lf 100062001020968)) (node (node (lf 1237015) (lf 6272640670563140157472) (lf 1237015) (lf 1237015)) (lf 13490512009) (lf 3440993) (lf 94564443062316)) (node (lf 11476983971) (lf 1876195) (lf 900814488306286603) (lf 1035933474257109050)) (node (lf 96768634421388) (lf 15973613744) (lf 1144039658134208523) (lf 1117018059967332428))) (node (node (node (lf 1400971) (lf 6272631652368769122316) (lf 1400971) (lf 1400971)) (lf 1144019871287656622) (lf 3309861) (lf 1144019866924613672)) (node (node (lf 101165338640520) (lf 6494019616045590200356) (lf 101165338640520) (lf 101165338640520)) (lf 7449747535) (lf 3252619) (lf 9150620983040286703660)) (node (lf 94569074278532) (lf 13208400238163494748198) (lf 100062001020939) (lf 136347495694394)) (node (lf 12819226791) (lf 8121147495) (lf 94568201011244) (lf 9150621013826612281444))) (node (node (node (lf 1433739) (lf 828747003898052630) (lf 1433739) (lf 1433739)) (lf 106115221553312) (lf 3522869) (lf 139646433181736)) (node (node (lf 4228112411) (lf 891802892078989348) (lf 4228112411) (lf 4228112411)) (lf 53331750395977) (lf 3359103) (lf 9150449851752004452406)) (node (lf 26940786663461) (lf 16040878283) (lf 126450682773515) (lf 1035933474257322048)) (node (lf 450611) (lf 206716307161176) (lf 1026926278358106176) (lf 7305631303900850290696))))) (node (node (node (node (node (lf 1161964990027087878) (lf 6272631650169745866760) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 100067571941522) (lf 1007675) (lf 1117002668952191048)) (node (node (lf 1695903) (lf 6125039693076896153626) (lf 1695903) (lf 1695903)) (lf 1859779) (lf 3359035) (lf 1117019159478976552)) (node (node (lf 10805829787) (lf 7305703377987562766374) (lf 10805829787) (lf 10805829787)) (lf 14027399313) (lf 9328607239) (lf 9150485880549023481910)) (node (lf 1333088032240467976) (lf 15973761194) (lf 105559156588555) (lf 9371972915721065496640))) (node (node (node (lf 1155205) (lf 855785093397463048) (lf 1155205) (lf 1155205)) (lf 106115288719513) (lf 3260675) (lf 94563100622888)) (node (node (lf 14026940557) (lf 7010528444612839030810) (lf 14026940557) (lf 14026940557)) (lf 1646665) (lf 3391821) (lf 1144008871808286764)) (node (node (lf 864779649745617040) (lf 936853188446388286) (lf 864779649745617040) (lf 864779649745617040)) (lf 17114587295) (lf 9328869416) (lf 1144014369366736950)) (node (lf 26941055082509) (lf 1958063) (lf 125353654517850) (lf 9371972920119112007752))) (node (node (node (lf 7379382255801213173892) (lf 7674539165976971395084) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 69823350956091) (lf 3326223) (lf 105557411708968)) (node (node (lf 10671562903) (lf 936849888300892192) (lf 10671562903) (lf 10671562903)) (lf 50033081294923) (lf 3457381) (lf 94564443177004)) (node (lf 8338730055520019054755) (lf 1859747) (lf 1026915279751708683) (lf 1117002666804314170)) (node (lf 7449468971) (lf 1007715) (lf 1144050653250650123) (lf 136347495694426))) (node (node (node (lf 9887797121270329483274) (lf 8781388846397831544844) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1581121) (lf 3326251) (lf 1117002666804314152)) (node (node (lf 10403070090) (lf 7010555471708161441828) (lf 10403070090) (lf 10403070090)) (lf 14027448523) (lf 3473785) (lf 100061598400566)) (node (lf 125355869642884) (lf 16040911015) (lf 1144014370239397942) (lf 1144040757645852730)) (node (lf 35737416572945) (lf 17114800375) (lf 100065759150134) (lf 5903588682303826657288)))) (node (node (node (node (lf 1597573) (lf 7453223270889304653832) (lf 1597573) (lf 1597573)) (lf 11437260579116744491030) (lf 14093884496544902529118) (lf 139648178307148)) (node (node (lf 1140957193) (lf 7305631313796454940698) (lf 1140957193) (lf 1140957193)) (lf 1876163) (lf 3522875) (lf 819749696221659180)) (node (node (lf 10671579287) (lf 891813892429758502) (lf 10671579287) (lf 10671579287)) (lf 16510599366) (lf 100065759813686) (lf 1026920777310109750)) (node (lf 32438747504683) (lf 7315693645) (lf 1035933474257109003) (lf 109957605851208))) (node (node (node (lf 319495) (lf 1071957875511640072) (lf 319495) (lf 319495)) (lf 105565532897432) (lf 3383707) (lf 1116987273641295912)) (node (node (lf 11879587985) (lf 999900282681540634) (lf 11879587985) (lf 11879587985)) (lf 48933703852041) (lf 3342673) (lf 900814489514475564)) (node (node (lf 105563922038928) (lf 114361558040656) (lf 105563922038928) (lf 105563922038928)) (lf 53332689952801) (lf 136348770959400) (lf 9371981917422762115126)) (node (lf 11068532857727317475340) (lf 17114718439) (lf 139646433181707) (lf 125351037190220))) (node (node (node (lf 1138699) (lf 6272613637970259607564) (lf 1138699) (lf 1138699)) (lf 106115691372703) (lf 3277079) (lf 125351036928040)) (node (node (lf 6715326495144419672198) (lf 6272640672762163413028) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 44535388921869) (lf 3457383) (lf 1144008871808548908)) (node (lf 3020234789) (lf 1603340847750594596) (lf 1116987274916986924) (lf 125351037075514)) (node (lf 11879702699) (lf 13651140118577370775602) (lf 109961363914792) (lf 1144039658134208602))) (node (node (node (lf 94567463469188) (lf 7010555458514021908492) (lf 94567463469188) (lf 94567463469188)) (lf 106115691389089) (lf 3522861) (lf 125351037075496)) (node (node (lf 221197) (lf 792723700276658212) (lf 221197) (lf 221197)) (lf 13893198023) (lf 3219847) (lf 1116992771199549494)) (node (lf 88858040197222780681601030) (lf 15504023753) (lf 5100748811) (lf 9371846814931498893376)) (node (lf 11879702701) (lf 2089207) (lf 10201284666) (lf 6272586614173472079880)))) (node (node (node (node (lf 1335443) (lf 828753600028393480) (lf 1335443) (lf 1335443)) (lf 11437512784544503480342) (lf 140203773386943) (lf 125354526933088)) (node (node (lf 3288473609) (lf 6272631660065350516762) (lf 3288473609) (lf 3288473609)) (lf 125357748928644) (lf 3440961) (lf 9371765739143089799212)) (node (node (lf 14966579351) (lf 999900283486847014) (lf 14966579351) (lf 14966579351)) (lf 66526963769417) (lf 126454038577163) (lf 100062001315894)) (node (lf 11611234467) (lf 1957999) (lf 109960491647048) (lf 1035937872303833160))) (node (node (node (lf 1368199) (lf 5682272791614206427148) (lf 1368199) (lf 1368199)) (lf 136352328261784) (lf 3326217) (lf 900819985864507432)) (node (node (lf 12013723795) (lf 7010501426313609642016) (lf 12013723795) (lf 12013723795)) (lf 13490512009) (lf 3539291) (lf 9150485875051465343020)) (node (lf 11476967587) (lf 1585320401457250336) (lf 94561892663307) (lf 105559156588602)) (node (lf 96768634470564) (lf 1958065) (lf 139646433230859) (lf 126450683084876))) (node (node (node (lf 614411) (lf 7674566187574735667212) (lf 614411) (lf 614411)) (lf 140200551833775) (lf 3490077) (lf 105558217064488)) (node (node (lf 101715631349897) (lf 7453232293481722200100) (lf 101715631349897) (lf 101715631349897)) (lf 5436465227) (lf 3342703) (lf 1144008871808598060)) (node (lf 10773348923201055662114) (lf 1892455) (lf 864791193341919286) (lf 136347495645242)) (node (lf 11745452199) (lf 16510632114) (lf 125354526933032) (lf 1117018059967332448))) (node (node (node (lf 1433745) (lf 936825694213242892) (lf 1433745) (lf 1433745)) (lf 106115624272032) (lf 3391797) (lf 125351037190184)) (node (node (lf 2214846487) (lf 101166076330020) (lf 2214846487) (lf 2214846487)) (lf 16040714439) (lf 3441021) (lf 864791190456238134)) (node (lf 1035927981061849222) (lf 1876169) (lf 9328918586) (lf 1144019866924712000)) (node (lf 12953460881) (lf 2039929) (lf 136349643374650) (lf 6493974564656153624584)))) (node (node (node (node (lf 9463472261) (lf 6494019600652427411464) (lf 9463472261) (lf 9463472261)) (lf 101717107859607) (lf 140203706269886) (lf 1117019161626607718)) (node (node (lf 5436219409) (lf 6272640667264605274138) (lf 5436219409) (lf 5436219409)) (lf 13490512067) (lf 3162439) (lf 94564040261676)) (node (node (lf 6509830161) (lf 936839987864404006) (lf 6509830161) (lf 6509830161)) (lf 1826911) (lf 100064886702120) (lf 1144014369366687798)) (node (lf 26941055131661) (lf 13503584176538181550126) (lf 136348770959436) (lf 1035937872303882312))) (node (node (node (lf 1188972292932182022) (lf 6493947545257412608012) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 11585104751532957843482) (lf 3162383) (lf 1026920777309929512)) (node (node (lf 152834129715206) (lf 6494001599448057430048) (lf 152834129715206) (lf 152834129715206)) (lf 1712329) (lf 3490145) (lf 1026915279751970860)) (node (lf 12013854883) (lf 15369789635) (lf 94563100622859) (lf 1116998268757737530)) (node (lf 1433647) (lf 1007735) (lf 1144039659006836836) (lf 1144039658134208588))) (node (node (node (lf 1663115) (lf 828752500785184780) (lf 1663115) (lf 1663115)) (lf 1144019871287656606) (lf 3309863) (lf 109956263641128)) (node (node (lf 1269787) (lf 828755800930730020) (lf 1269787) (lf 1269787)) (lf 5302214727) (lf 3375481) (lf 9371981911925203976236)) (node (lf 125355869642914) (lf 13208400242012120989734) (lf 1026920777309929483) (lf 139646433230906)) (node (lf 16040452263) (lf 8121147447) (lf 94568201158700) (lf 9371981942711529554020))) (node (node (node (lf 1695883) (lf 6272631657866327261206) (lf 1695883) (lf 1695883)) (lf 5033746499) (lf 3359031) (lf 125351037239336)) (node (node (lf 6375596059) (lf 936838888352776228) (lf 6375596059) (lf 6375596059)) (lf 101553310987325458780586000) (lf 3383707) (lf 900819986133090358)) (node (lf 22542605918217) (lf 16040878251) (lf 126453166161978) (lf 1116998268757950528)) (node (lf 483379) (lf 25233924184) (lf 1116998270905679936) (lf 7453205256490795139080))))) (node (node (node (node (node (lf 1138821) (lf 6493992579054663139336) (lf 1138821) (lf 1138821)) (lf 20669939748) (lf 1007725) (lf 1144024266716463176)) (node (node (lf 1695919) (lf 6272613645666841002010) (lf 1695919) (lf 1695919)) (lf 13624729795) (lf 3391803) (lf 1144050653250650152)) (node (node (lf 10805829783) (lf 7674638259462424887334) (lf 10805829783) (lf 10805829783)) (lf 114912791167120) (lf 136348770959367) (lf 9371846809433940754486)) (node (lf 1333091880732508168) (lf 15973564586) (lf 105559559241739) (lf 9150620994035402981440))) (node (node (node (lf 1351813) (lf 891813890416492552) (lf 1351813) (lf 1351813)) (lf 136902151184567) (lf 3318163) (lf 94564040146984)) (node (node (lf 10805715081) (lf 765696604954247194) (lf 10805715081) (lf 10805715081)) (lf 48933703852103) (lf 3457357) (lf 864785692495446060)) (node (node (lf 88521290481808) (lf 104465953390654) (lf 88521290481808) (lf 88521290481808)) (lf 139652943691934) (lf 6442778635) (lf 9150611981338590085174)) (node (lf 59926672416781) (lf 17114718439) (lf 126450683035659) (lf 9371981927318366765128))) (node (node (node (lf 900799099506311300) (lf 693631314334793740) (lf 900799099506311300) (lf 900799099506311300)) (lf 69823350956087) (lf 3162391) (lf 109955995090984)) (node (node (lf 12282175639) (lf 7674737335355692335136) (lf 12282175639) (lf 12282175639)) (lf 50032947060803) (lf 3539301) (lf 1026915279752085548)) (node (lf 1351717) (lf 1876069) (lf 1026915282369413164) (lf 1144024264971190330)) (node (lf 4228243495) (lf 1007667) (lf 94568200896552) (lf 139646433230938))) (node (node (node (lf 774698310208405636) (lf 6272640659568023879692) (lf 774698310208405636) (lf 774698310208405636)) (lf 175926223028272) (lf 3391789) (lf 1144024264971190312)) (node (node (lf 86871821664394) (lf 7305703376888051138596) (lf 86871821664394) (lf 86871821664394)) (lf 14027448519) (lf 3506553) (lf 100062001053750)) (node (lf 30239321546787) (lf 16577781959) (lf 105557411708939) (lf 1144050653250650170)) (node (lf 11215841098488869093392) (lf 2040055) (lf 900819991233364022) (lf 6272523563778688778248)))) (node (node (node (node (lf 1204363) (lf 7674584199774221926408) (lf 1204363) (lf 1204363)) (lf 11437512784544503578662) (lf 14093884496544902529086) (lf 125354526933082)) (node (node (lf 3288473613) (lf 7674566195271317061658) (lf 3288473613) (lf 3288473613)) (lf 1876169) (lf 3350935) (lf 819749696624312364)) (node (node (lf 12819095707) (lf 909828290939273254) (lf 12819095707) (lf 12819095707)) (lf 14899789974) (lf 10201686074) (lf 1035927976699068470)) (node (lf 32438613270563) (lf 7315693613) (lf 1116998268757737483) (lf 1035937872303718472))) (node (node (node (lf 581639) (lf 7305766411889671651336) (lf 581639) (lf 581639)) (lf 136352328261814) (lf 3178761) (lf 1144008871808172072)) (node (node (lf 14027071633) (lf 6125057710773940551712) (lf 14027071633) (lf 14027071633)) (lf 1477229061658451976) (lf 3359067) (lf 900814489917128748)) (node (node (lf 1335331) (lf 7674737351848366751806) (lf 1335331) (lf 1335331)) (lf 53332287299617) (lf 139646432772107) (lf 9372062982216054931510)) (node (lf 11068532859376786243596) (lf 17114718415) (lf 139647305891930) (lf 136347495645260))) (node (node (node (lf 106507) (lf 828750301761896460) (lf 106507) (lf 106507)) (lf 140200686117047) (lf 3375389) (lf 136347495383080)) (node (node (lf 88520954929289) (lf 6494001601647080685604) (lf 88520954929289) (lf 88520954929289)) (lf 59928820162573) (lf 3244397) (lf 1026915279752134700)) (node (lf 55528357437477) (lf 195720318328868) (lf 100059450884107) (lf 126450682921018)) (node (lf 11879702695) (lf 2023651) (lf 10201169960) (lf 1117019159478976602))) (node (node (node (lf 81605370723245044590002182) (lf 855785093665898508) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 106115691323553) (lf 3178801) (lf 136347495530536)) (node (node (lf 270349) (lf 855785095276511268) (lf 270349) (lf 270349)) (lf 14966972619) (lf 3375485) (lf 7379562420672666271798)) (node (lf 88859811084653856798556166) (lf 2040039) (lf 9328754746) (lf 105559156686912)) (node (lf 106114751766673) (lf 17114783927) (lf 10201333818) (lf 6051252706886319079432)))) (node (node (node (node (lf 1597587) (lf 7305658325498614562824) (lf 1597587) (lf 1597587)) (lf 105015777091763) (lf 140204243271902) (lf 136349643374688)) (node (node (lf 5435957257) (lf 6493992588950267789338) (lf 5435957257) (lf 5435957257)) (lf 56629748359235) (lf 3506497) (lf 864785690750566444)) (node (node (lf 14966841503) (lf 1071957877524906022) (lf 14966841503) (lf 14966841503)) (lf 12765696389844703002650) (lf 94560953106443) (lf 1026920777310224438)) (node (lf 783720904639398026) (lf 69826438291535) (lf 109957605818375) (lf 1117002666804461640))) (node (node (node (lf 1630343) (lf 6051225687487578062860) (lf 1630343) (lf 1630343)) (lf 34638576050203) (lf 3178765) (lf 100060658843688)) (node (node (lf 12013756563) (lf 7453223284083444187168) (lf 12013756563) (lf 12013756563)) (lf 14027399367) (lf 3162463) (lf 9371846803936382615596)) (node (lf 12013838499) (lf 1585320401054597152) (lf 94567328596012) (lf 105559559241786)) (node (lf 96768634470540) (lf 16040730801) (lf 1035953267949748324) (lf 139646433230924))) (node (node (node (lf 1155211) (lf 720652912099065868) (lf 1155211) (lf 1155211)) (lf 140200551833759) (lf 3522845) (lf 105559156588584)) (node (node (lf 87971199107208) (lf 7674593222366639472676) (lf 87971199107208) (lf 87971199107208)) (lf 5436465223) (lf 3482023) (lf 9150611975841031946284)) (node (lf 125905692565667) (lf 61029808136231) (lf 100064886882358) (lf 139646433181754)) (node (lf 12819226795) (lf 2023543) (lf 126454038577192) (lf 1144039658134208608))) (node (node (node (lf 1695889) (lf 6051225692985136201750) (lf 1695889) (lf 1695889)) (lf 106115624206496) (lf 3424565) (lf 126450683035688)) (node (node (lf 6375612447) (lf 1071957877390688292) (lf 6375612447) (lf 6375612447)) (lf 16040845519) (lf 3473789) (lf 8412580088802280210486)) (node (lf 1035927981531652230) (lf 2040009) (lf 125351036928011) (lf 105559559454784)) (node (lf 864788446912544912) (lf 206716307161176) (lf 139648178307130) (lf 828750301493461000)))) (node (node (node (node (lf 11074084997) (lf 828759097586614280) (lf 11074084997) (lf 11074084997)) (lf 105015642841255) (lf 3195139) (lf 819749693805658152)) (node (node (lf 9731940489) (lf 828753601236353050) (lf 9731940489) (lf 9731940489)) (lf 13893181639) (lf 3227975) (lf 94564442914860)) (node (node (lf 6510092321) (lf 855785096081817648) (lf 6510092321) (lf 6510092321)) (lf 69825498701915) (lf 3892641803) (lf 1026920777310273590)) (node (lf 24741897609229) (lf 1958119) (lf 139646433067019) (lf 1117002666804510792))) (node (node (node (lf 1188989885118226438) (lf 828747003226963980) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 11585104749883086422042) (lf 3211535) (lf 1035927976698888232)) (node (node (lf 100615582834835) (lf 828753601639006240) (lf 100615582834835) (lf 100615582834835)) (lf 14027399305) (lf 3514795) (lf 1035922479140929580)) (node (lf 15235080355) (lf 15369789603) (lf 94567328743468) (lf 109956263641146)) (node (lf 3288719403) (lf 974947) (lf 1117019159478976523) (lf 1117019159478976588))) (node (node (node (lf 1155085) (lf 7010501415318493364236) (lf 1155085) (lf 1155085)) (lf 1144019871287591070) (lf 3408169) (lf 109957203165224)) (node (node (lf 6107389979) (lf 7010528450110397169700) (lf 6107389979) (lf 6107389979)) (lf 7449731147) (lf 3408249) (lf 9372062976718496792620)) (node (lf 1026915284114751620) (lf 15504007367) (lf 1026920779927552054) (lf 1117018059967332410)) (node (lf 1450033) (lf 8523800679) (lf 94568201273388) (lf 9372063007504822370404))) (node (node (node (lf 1302663) (lf 828752501456273430) (lf 1302663) (lf 1302663)) (lf 5570617411) (lf 3408183) (lf 136347495694376)) (node (node (lf 4228112407) (lf 6494019617145101828134) (lf 4228112407) (lf 4228112407)) (lf 12396576851988690042896) (lf 3408255) (lf 900819987072614454)) (node (lf 26940786663433) (lf 16040681643) (lf 136347495383051) (lf 1026926274868412480)) (node (lf 3959873587) (lf 16712122552) (lf 109961363947592) (lf 7674566185375712411656))))))
set_option maxRecDepth 524288 in
private def p14778 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x274a2cdc9d907da014402a89d508360c742cd844f095e0c642d3459b80a2013c078811904ee166c1c881f10a9127764ec83910b35276e20483bd07ed276602880530af6275e20284ef03fa25f411f49d580a2014c120823d0af5274e1d0841893a315ec4e7c1fd047d25c64b883f6939b014402789cb823e03c24e4c02500d113b608580af09d9271e1a08382938b007403440e7821a039a4e1c3ed083125360548021129905b6028802d038e03ec0b64431868a10c24e0c3ef082d26fe14483d485cf0b9c15149bd85b205ba4ddc2ad007e10d425683009373045406649b7875e105a4dac3a1070d268601989a09367045c12c49b183a2045c05849af874602224d6c33b071126ae0fe82389353081c4bd849304cd0d9e05e800586ce00124d3c2e7060d26964be84ee930b006414a4125824a058a4a5c987008124f617a84fd85020a8a27cc3ed082d13de0ad813907110d364a9834c89eb03e405e44f385660d7a278c409093209a2275c28507a9138e07e816e89b7111c05e44d788fa11ca21bc04f086d05960168164885b0f74216435f806e0d7a21fc2d9087d1356200893c806300c44a544d3880a2612265c40509f90fee20083fa88231004208403f805200fa020c02900810c66201831880cb013c032419180a60642164c05505910a660178298853700bc14d440d8802103211cc40504710c6e201831a862f100c18b423f880a08fa11ec405047908ee202823a881f100420744c389c6132a240c4e3090112fe27184c2894b13cc278449b89e61292233c4f308cd114627984508843136c210416f89d605ba24cc49b0931123624d848c88f7126c23d446d893611b222bc49b08ad12f625f84bc896712fc2594455897e1152266c4d70999129e26b84a68943135c25044c589ae1312247c48f09a912b624784ac897312e4269445b8972116a204c4f9081113c62788408899f13dc204442589ea10221c9c4cf07250016212800488431084002495987ce0ffa165c05b12b105c602e82ca80db015c0364035806a05c20bcc03502f105d601a817482e700d40b94177806a05da0cbc05b032d0a8e01b82a2819b00cc066404580620112025c031009501a602b806880d7015c03540478062011a072c05901c924d601a893488e300cc08380d1019910c61a1801a83d310c426d847103d1268e23c846989ae11a201ec095007926860838088817f02fc05c494b86e2011a058c0b109db0ba40444437886e019221ec44b085d01be037894b0879128e27684a2839b016c0e6808883e707cc044444389520c021cec06f088612e4269839c929713ac25482fe82db05b40374445888a01ba26cc32d129505be21e806e82cb05940b743cd89e613641e64631848a18c221fc32d0601107e002806f087e107a4cfc135036d10de21b806e929701bc180894b087926760f881b69337037c3074439930e10e24ccc1d104bd11be279846e932f078c135499589fe121e2798486887712b4247843a9327138424a499189be09724c7c3f912e3102426f84f309e1118626b8460896313cc258448592e21212270c4e309c12636221806e8923099c2488484931707f410344fd83fe092c11d44fb89fa13ec4bf442d83fa10b24c4c2f7064d019e04f8066822700cc089821b019926160fe8984930f136c218403d805a05fc01e40bd805602f24c2c20712ca08ea4bec4fd0909127e0428262893b081c23ac97d07f111be23a820683cf11bc0f34437887a13ac21b406780ae019a220c44100dd117626d849e888f13ac2234067803a019a211c02b0845112e275849c887f13b421f416d82da110a213c07303ed108e03784410846112c05e416d82da109c22e416588ba01bc213844282bb0574005816481c7016407140e780b202cc073446f80de11bc275843c930701cc03a8262809300c402443fb87b20fec20740ab804202aa277c4ef0811260602c80e6927b0f6449e425d87b20fe212dc25d0106096a241c3a7083110ae2158482885b08ec242842d09ba0fe24b2c965090904f609e813f07a90fee1fd84fa92ff0f644b5495d92ba12124bec4df12f713cc23a442989c210a424a826687f710b426e83fa92f3077c1334977815e04aa1f4c3e9044e0ffa4bac3d907f51246216849092e704d4011815e88230f842084971885a1244134496f892211f627e847c92db047c134496b880210424b4c3dd07f111de23b8269085212524b3c4fb12cb13f42394137881204dc23b496383f605ac107496187ca10624afc4b3097e122a257c4fd095d257627e84dc92b7138c23b495983ae065a25dc33109c2138c25d495787c2091c1074949850e2522268c9570625113601b83f105450d9e268844c86bf0a8c1af836707a9255e08583ed064d25561a789538812130c09bc4e309e9049609b813907a9033e0538107019e049225bc3cf06210cd618f833481ab029c08380cf024d010e053803101aa010a096c4eb096d04a60968073025125461f283fe929f020c095494d80620b04023494b89d612a24a4c05d05da0b2a4a2c05d050625124a3c2e7006e0ac414082a2815700c405582bf008d251617282ca9287102413384f109e6124a4a0c3f90696137c260c4f3098124fe204846909ae13da49ec3f9081e137449dc4fd09f524e61ee83fa926f10140ff8243047124d609d81d502f1) (q (ReplayFast.packedGroup 6 0xdac2bc815f029e202442e808d10fe016444c805d11e215f4282855100f601e4026820b11de098c07c840b074e056c47b40618a6e015c003805b00222404434819f11a20d4c0af4043808605e4007859d0b561534283805d00ae0134003805b002201644d685b902c6054c44c885d11e223740708061031a063c07541a387d6120a0bcc00f12b1010e007804302f2156406f805d00ae001c02d8059114620fc0cf84f7113105e62aa800f008605e42d1807b00ae016c008805901be07fc20288a3107e21ec0d18409091a08ec1058035113d115e1c8856282f3010c202800f0aaa05e4425840908ae156406f850d0aae018c078811901b105e62aa800f00861014269838f09de24ec204848d03fe0f7403d807900ba016c0bc823b01be13cc13183ed062210541c344f380fa01e402e805b13aa0c9c2d784b7081e0e541c54179848205e406f89d513e905e600784d30482155403e807900ba016c0bc8327096e0e220bcc04303fe0e3c44383470aaa01ec02b8007002201641f68419075a05e40af852c89a7017402d89ad00fa01e402c88ab0b4a0c9c2de80df063e22b211bc4a509be0ff2021c00f00f600442a080350a3214cc2aa807b00f2017402d805901be21ec44f816b0416152c4548263074e0e1a007c00f09a6010c11b899d09e614ca28ec3dd131d13ce1ee84050a7e263c1cec05d00b60e7220fc47b09d20fda1cec38d135a151a163c057000e016c008816103710b161a5826d898a11e211bc043133a14da021c00f09a6010c2a8823712d2137c25284030ae508de02e805b071e26b42bc415b85be0e72075c2c5058e107a021c555046e13cc0758565000e09c4136804310f2037c29240eb80220664003815b01d601ec0088035033201c4003805b119a14ac46d817f0a3a2012295c05900b6225403d89eb0b0103ae03d8011006a066402b805b0a56157c2c9881310ce060447f89eb01d622ea2c9c07b00ae016c0be881d0fce27ac07587f28abf001c02185648a5701c4003805b00b222740be87ed0a3b0dd402344f389e6016c02e838689e70664008800702be08dc2aa800f09a601ec03c805b072a13cc28e852b09aa098c2de814f11bd14ae0cc8011000e057c02d80590a56053c44a88df04da1602295c55f07ba07fc11c84890902083c0b583a70b6d14760cc8011000e057c120884d000e016c02c8895076a1604021889689e70664008800702be01ec01a840500b6147429581ff071e269411c8241109a13ca11bc05d00b6164c11b452d8a5a067c43b889a8a5b20d441c820b108108de03d8079046e27c413b42378332015c003801104da14b411b886d02b6217a296c199000e0044296487980f6004401a805b00b221e444e88a1114a1fb4105888a903b05f40bd881c912f01ec008803500b6233446d84f3100a222e0bf851c90db067c0cd886c90fb04dc4c5483d9116137a296c83d02b614b241ec05700b2067c0cd883c90bf217c0ce88e4909b05340a9852a8acb1594076856500ae016c074884c8b03015c02d885b01d622c22b1c05d00b60e3c4f944f391be21f410588cc801f004400782050aaa01f400983e709e60c4a269c5550b02134c06f85aa8a5b015c02d8059106e22540ce889689a7158c4fb852d029a134a2b1c9f70ac601ec008805913f600d4296814d10ed27ee0cc89f9800e00440ad49f7933a1532449c05700b606e243bc893041621da108c0bb0421221e20289a5047d215e11589589077133c26283488aab01e400788570482033402e805b0aaa15a42c9c3b5070d15a613980d104ed159602b805b00b220ec07788868aab15a442b88ab0b26159412285548b27090c125859293eb16bc1258558933b015c02d899c93e726b42cc485780f601e442b89f184c622ae02e805b1369215e007885708e2015c02c88aa911725ec4c5485780ae0164428c85110ad22161ee888490a303a4076885090af215c445488584220fdc438c42b09d1212e02e805b071e212a21cc03f08720192425c9ad0abd211607780e91089169e0f8827a8aeb0e841dd45698b4e25642c0855107ba015c02c85750ad221c22d3c00f00f2033406980d100f6001c00880590a4200d44f8884b01da1fac442817d0b4e220a425c52100ae001c00887e5109605f42d3884893e303a42908057000e004402c80ef10721f8c0be85a7106d215e07788408adf03b442b4569862a15a42b9828f0ade100c2bc838d131d27be42580ed110922ae45480ed10dd21c645580ed10e127b60ea813b02e505060a0814307a927ae056827103ed27a6087898093cf0f7c20749e5815a042c04449e3826a065a2e1c10903a209bc12c44fb89f6137210ac2f5082d083610683c3042916c602d81d70111169e1a98160826706fc099819b03210a1e17682868a930ce41a5442d8a9216c402884b3085a170c02a857b0b4d15262458548850f0a1c15149dd863e0cca4ecc245047927460fd8247042116fe1f980c70441166e19d83828b1b0fcc06383108af70c7c18c4561879608fa19fc33f067a006a2a4c05100a62742216c42d0b6107ce0f681f28a2b0eac0444497932609a2216c9d9092e122c027845500a203c428a8119139a163420389d50482093c2bd856113ba15240f8827b045610b42df44978b3616344e68455092e278608f89df93aa090413449d587da) (ReplayFast.packedGroup 6 0x87c01a42f782a2129a0e9c2f703a527d61f68325083521c612583dd115221c412e49b185ee0bbc4e348a982d627d213cc3d9071e22a2127c24d049e063413c8123075126a61f980c70625239643f89b112c1146618f85189113092c0ff8238907f0d044d447898f12222441f4839873e271a3c4c0ef107d1cee07780e910711be63c4873b04961be2427c31f127612bc472840c87170e2c021483f909e03a441f488981da2222509c151029a1a42009c013052928460a08196941b0bbc0c742cb82820b2a0eac1ff047504ee09d81d500690cc617182db0661221e015802d042500161098a0d005600120eec1dd02ed129e44383bf094d221e44383f8941f262c34d42ff85aa0bfa506c20f042603fc05e4a0b87da105c425c2ef02e10e8e42583a3070528261d18384849b04841268278940f07c413b4a05804e247a40fc3e1103d0a6616e827d0531050e0cb81430705280e05282e500d200340b84a0186760e124fdc9fb092527fe1d0838493fb090c4fb49fb890e27de0fe823a93eb07fc10749f3902a0d5c4134515880227020f5c1ef03d602221d8c3eb0762106224bc49707f10ea61d4851483a7074c4f249f184a609440444333823e0cca4f5c31f0821276e010804893a30f4405c478b85ca0c1a082c10513011d9e3b3878a938b0f6c23a49c1880610143ab49a9873e0e1248fc05d13511496122823a83ef1494157407b80e201ec0fb48c3810e2702437c0731185109e48f886f034a23ba041c083084d270603b81f6821b043405980cc937301d40438307077526a6141801a934b0a0c4258170932b07c40dd480d81ae00ce019880c8cd70e44335447788ee081a4c8c2f30545241e1f089d08ecf1d9c121872e8fef091413441358676166c1c48135129514ce29987f6903f21e426b89d090130e44338473d8cca19fc17d866e8df7241c37d4633848a1b820d7c391035d18c639e86310c650dee40f880906f623424c6c14d0305259e0a6898a92cb0864189494b87120e940cb49438402250a494c0850545207e494881e9287080c00d493f85d20c1a39ec2470496191237dc73d04961bea49cc2fb066d08f6122896b132a08f2494c18102f62052061c0c301ad207e481837b103d241e12382450dd92416240850091ff20f412e48df91be208a47bc67f02d61f62479c31313720c32454c153115111b623681ae91e30e2c20744a7894e0d2a474c3cb062d04960138124913b054444e48e587820c5a471c39d11bf259c43c446d88da131a46ec2c5040d236e0a68662845b08b44ac48d386220c4c17983269187021418344bb89760fda1e1c8c308f6081c1e383c312e123360fd83dd041d23161ec83dd07b61cb2461c4e913b522ee0a682069163051c24e48ad829a21e2454c88704b9129e1e184a6914b054c0a886289147054c0a8862c91430bec198489d82a6189a33ec14d0cf9226e08f8042912f091c4a1442988520fe2282c2470a0922561c784a4912300d41b4488d897e1252445c479098a1522443c4df12f6081c1e4894088df11bc49c487f87ca105a43dc15310f307ec1034877927e06b2436c02300d1219e08f84f090bf077c0da485387860fe2426c3db07f1212e17282f10775211e0a8854888df07ec23743f187e20f52421c11f0c290986042826090830fb41ea483581be273a411c3e1048e103a410c3f1061920761f3830c9027091412e895d13552036060801a900b0f3c18647f388de0ff22d1c4010b451fb6013816080df0274037426b823e09ac4c983f88fcf00340b047e3939e25944c545b7932625b22d8c105011116be0f883ba8b57009c0dd45a3894a26422cec40107b225c217ac09705e910fe04d843e87ff08ac1ff439d848e10420b4c3910739007600e81688b27014402989ce8b031604406817f11d116060bd817d104115f620284ce8af3054c0d6457389c20fe22b7c24f031915960a7838f0a91158e0e781768abf005400481608ab3002400b82948003000414c441585ee045c20a832680ff01fc2b788908aaf027c4e2454d832a06e20afc353026a057a27bc3630415128e27b817f0a99097e12f89c104b1120e22e829882cb04c40b2408181ea128a03fc0ef01d2211a01bc08100fe00dc019830f09060c9a251c09908450b2625182c88aa3040405e454d82fa239a2a5c2a912591506156892884db09b41a74537831624da27dc4fb04b905960bd81648a67231415488c28a5b05f4479452b879e0c4a292c52502fa060448e83b91211149646c88fd02fe0ee447645218a42223407688528a4303bc07488428a330f64206450d848a25fa241c3ed090511be23784de8a0f05444c5444b88961f9407687ea889703bc07487e2885f10bc22582988a0b07ec4d444f791a6060448244f38302241a269c17b02fa208a253c26d040d120e01b803306251196123841104ce0e2e24c850286f705fc0be88e282cb07040b242f585fa252c2554045803a027c022420b85ea0a8a0cfc3410715063e1418170831b0fbc20c4179805604044c64169813e011a0b1c19108ca123c1cd415b86f60f5207cc3a707d6105a075c3f307a903861c6834880db04242d840618722018c26784a705a501361f9830c8087091c1344031804a01b2007c99d001e010c29b85510aaa01ec0388057000e004401a852100c205a40b5857d0062))) (q (q (ReplayFast.packedGroup 6 0x1dc042812a870f0e34252414382860e1a182c07300ee0c9a12bc25704aa0c0e18183050111132e0e581c3124512ee02380d685430f6418f84ba85130a844d4423b83f622c210dc11704361ea438287450f3e1e5c111c24b13d60c7c06f823a8437088c26584ef0a560a241258a5311d2086c1c6878c8a57092c3cd88e90f2513be3a1864705ee0e3439f44cb84460f7408b8a530f4a263c1ffc38d0f210d7e1c686fc851323e432f4223822e1c1c38082230dc1086e06f821a844723e431a421b89de25f42654217842e1bbc10b876d0e61085e52582430c661c1a08bc1a3022e0fa452c811703460dbc0f883e507fe0e8443f85af0512088c2af88f2822f068c08b83e512b224dc4e982170436210452a835f0a55045e08b81a28bff294c2ff8a430b99045e1f283a113a621fc08b8259074f075c1d34a5b831627dc51981b7048221b40508a0694b30e841f68a5793aa105c16583a6929f01d44a741d384de074a478c1530c4501ae49b88f080b3028c0354037806e0162523c037148d074e01b81d284eb00dc13a43a5806e0e92478c03711e1281601b8a04867f00dc19f424f806e093a472c03711c907ae01b81ea875300dc1d4491f806e247a4a1c037128501b601b806c839b00dc0e649e5806e27920f9c03703e513b601b84ec816300dc0584089806e022200dc037003529561a18840936320e41bc43a7936a29544ff41a386f200d60d183a707d60d0441c8949006922461a08839136225240b88019112110c61ea8037086129561a1884a88b7062c22d4a53880610143a049f1880610920c0c181103518fe1ed83dd0c7d07661c1838903b2284226bc4d70425275e1f68a4f062525fe12b89f491e325fc4f889c2906f03b407488548b63037c4eb405980b216c221dc8f101de03a441b406585aa0b3417e843b00c928fe16d830089c701442714a1b947e212c06383431435290652084b683a710640e9841a8883014c0df844088db0e3c0f1814f08d91eee52987bb07221b5a529c38f071a1b02283c1511116141a528c1471315038619c80e0817f080c05f496f92de09a21f8c34107e11216121848513f9293e1f68281042a0a8a526c2811321292e31987468b7f0eb44e340e581ca038c08785be948f250c00d834501d5004e0038012932709144c94437812210da4fdc9fb04d123a618f88e883ab090c4c2824303aa291a524c22f01b1075624380e903a9291e26f896885e30bc40b84a4588f613a44b441c181be07024c9c26913260972521c38d144929064c8852a91d3037c4744a3f92920c4a21bc2cd086d280e5018382886f0b5421b4a3d880a090c2784a3b85ee194251cc11f0fed28de1fa83788ecf121c24c852583fa149239bc7370ecd0c8e159830e842b0c8c10a40e5816e03924b9c1b312e528d6046803e946707c40da424d844a093249bc3ed126d28c605289c88af30e3c2bc4a2f81422722516c02505060a52515c1db02ed22a61f188a8942f0e9c2b7499f83e2267c4ca418782d6061a4cbc11f033d22362b2888d132d254e19c838d12a60382111ca17037508861c884a480df0b6c037413d8442088c0ed813c9453096c46043ff87ca0ffa13ac275083525be4b7820e944f117c0c24a2582a22552511c38f02a613044bd89b7936e0d2a292c7f701d2149241ec83d12e9287e18a8974935f08a44ac499f82ba267c0b0497f93e227d41d4436586ca077224ec3db093909d613a827303a61062474c97f047713fc24384b111d208ea4b8c3a10add1db6121824b0ed90f161728170856f0adc4d34349884a0f141a448bd87220e3436348b38f5e0e4436547f585e2063a024c04911661fd40be88bc916706040bd87f0809322cc3f7817f115d007e00f804888db11b41a54941880a25c21d2c3a5135d1f0e1e289408f5719cc1ed87c31446287c1c687aa94470f6c3e182f7143f0dac3e049bd83e209ca43bc39100c621da4d1c1ab1346081a22dc395140110ce09b88ac82070b64081816e865b026c4de4321865a0c82020c2a900810b9e0be81310082055422d8432827b04f40b94289856e0a1c1738289070513de14084f68827104c1be83d4937f0ca450f42e181ee0b82049c093007d268605689a089b326fc15142e185b21362020c09700810a6e04e8300838b0b8414d4163838a058a510c2b5008d13de15984f68ecb1784396c3910c111b0e1c7838d0d8517761c685dc8df31be43b282430e591d9e394878504861d8239bc7370dee092c39c4737848e091437446eb8df2091c12286ea8df71bec3b346f58dea092c39b4a1f85b226ea21cc08d087128764c3803e9377025c4dd4a1b82e208141ea4a198222038a50bc0a5127d285612282470dcd172e2e9811f0b95257e05b89808c67091c31941ad872206b21c5c0a9008f0084023404b8152012a0cfc38b073901764af831a80b7017402d819e85a7018c16948f1909203b444148a580ba016c1c442058032005c10244a780b601744d640698372028c03441e9848a23c43fb41c1848a27ec3fb4095871a129a01ec09502fe00f40e081e888eb0f7423a88788cfb229433e86ce936f0f24103443d887a0a621b4c38f06d126161ee8496926f0c8c4db48f982a223fa407c243126e099c0c5885e86d3054c253403587aa0da409e8034843f203c15588f88017002c4c2403583b6) (ReplayFast.packedGroup 6 0x25ec43c836b00b2101c0d4822106761c944a683b9035d00f601e836b015605f40d3c42103020ef41ed825483030fe426f897b11760f1c4c7417d815606041e8817d046e100c35c417d815606040d382fb07fa1394250803d015605f41e141a786d6047434f41818156103401e411d87b60f7439040ab86d600f4055811d03021abc359833b109a0a3426e893b0d5a269410b83830e0e1ada0c0c36b062a1a3c2a186d106760f740fd884d09be25ec4d28879070605241ca8004823b0e440a6811d062a15041b28031119e069c42c411d8e161ed44e288ac81570dac01e83fd09be25ec22b811d0d561bf41b28031030221ac05582cf123904761fe84df12f6115c27384bd09ba11f427284a106d60abc0fb853d0d7e1a2c1ed816b03f621e446682130292090407f8005072a132c19883bb05f20cdc08e8422800b05ac26e847d09ca13341ae8297000907de1fe84e509420bec1b281f6855f1a3c35d86d106ca00c40b5818110d600e416782ae82fb0d941d982af02fa13ca22bc391115a109e4b386e28843108418a8a530a3a1a22210c68f0a3a100c362440d829a0f0a01ec36b0c7e00f42d1898f080619ec1fdc3b30ae900f61b5863f07f2137c06c84070442103c18a833b06ca1c9401e83b307f2137449d83bb0aea0e54370840d07f60c741208569061d00f613283f50462276c4158921007a244a207c66b0c51088631182210cb90e4e11b851d0c760c5431a42e7848226aa12ac51d0e420c5438142178676095442040d981b20b9c1d3819907ea0a3c117836506d623141fc83930b360cec1b5872506ca096c1a3818f076601dc023849f042e196a1c9c4dd12760e541da81bb003a0dec207865085cf036419d83a70a2a0fd4173825b03320d1c117836507fa137c252836b07661c9449388f5122624b4495821708ae1bac016813105f60a5c1c9853f0b3e1082173c199068e0a9415e82c1045e0d9447a8913125a0b9c41543d194a608da06cc36b01b105160a6847481b3036427d88c50a2a263a06cc293051a00c41b283f5045e0dd425386a109f623141fc84df09d2121c24c814506f6276c02380a700e60f4400d80c101b10f4600a819793021e220a2c4fb094e0cec14683d1006208bc37081450676209c0cb837f0f1d05161b2833b028a096c318818b1356109a27dc3a109f51a861da84fa87a30f440ec8171010e01dc0428a1107491a4602380a701b119b614683a11416166a12ac3d10676076412a8171010e28422b9c3bd0ae5196e412890b124a23bc24f82e68ca313a424c84df090e190c328880f0cb513ee2cd83b30776230c0c744d593da0dea1d9c3b3128a166a0ffc38d071e1a2a0b3c38d071e18920b1c3d90802263c32281630d220e4438641638496097426e847d09be121c26a84fb05c60f6443881ff1112083c0c58167107e058c1c887b88c8b1d341c886a08c570f64200825d131e137c3108895071a1892213c631084e25e432246218c560e4433644278c62109c31041979402166c0cb8087031d0ec60f983b084bf0d0c1d0825f13691b0e0b5881687630e841dd830306f10e9e1d083ed13aa1b0c1d3841683db09441d841d780ea07b40eb83aa829f053c1a6487587a60f44361819313fd21ce08f8484909727541d0825384a2094c18185ae90231f5408f87828d3f250434f47e987d60d041ea47ad880610142f6478f9022209a361c3a10d86274a3c0c403080a1cd23aec3a114060eea087c0e3021e044420d46c39366105a1d2c3a507091076361875c84bf212c0b8841d010a097a37ac3a114ad115e22b8a150de91d763de83910db114de45e87ac83d31fdc0f48493072a121c29b8a008e4b0a1c49e8382835f06bc3f4453f8a7e092c12387328a7f1b8c12286f084c3021c13044578eba1e041218724836b294c3c788770d6501a603481b482d3115c0b4853e8e5b0e3c39646178c2e047c2fe4833926620cc154893084170a8c1058287010e050a413c94b0705206e20184050ea9197e32386350cc2199c111865e835f206c43a418389be1394233846103061bf42a08063035d1bf6359816b0d1110ee21d844a889b0a0422645418a821bf239dc10b1311174e2ec83150ba510ee21d817d0e75206e15682a910e5152e24f854a902328240b8436582760d9450044d389a620522a5c92b0a9620aa269c90d055224420c0c18109a620440bf88ec830324240c088d89033204447e82a911f5205e40d8819054e205a40dc2ab055a24622a0c16b0f1d13be40d891b0552247224fc49f10520a9c413449f8556150222fc087093d062622f8188867f0cfc277492387de106a474c98b0dc90d261fc84df09c213041a448b1828e11d243ec2430e9921be12189fd01d22612436c97b1087054443c41778ac605dc0ee89b883b705dc0ee81db1385202642185fa849f0894127409d813a28fa37cc3bd0df10c8616c83208f87043c071421587da08523d2c1170f4901be0e1806e8df3101c3e1432d81ee0cb2190c0f7064113e6202887c864b0c9427c46eb8dd61be239dc73b13dd1e3651881ba8edb02840db4707872a14622afc0df0fc5103e318840e875f098c13b43ab8abe06d212aca01135a0ebc0b8417393da05ca0e7c255075606320b9c173039e06d2370c8090c5d18ce43789768abf21b40db452b852613be4a180ea8257)) (q (ReplayFast.packedGroup 6 0x26a42c68a19050208540a480bf05460a44523411d80be0014037803b0ee21ecc386811f10fa261206ec03b000a01bc02f8771000a09743a680c389be1d9c274405f823a01bc002805f027a168c06180dd13c21f0430a84031352263c4a483db0b7e1f4a09ec11d00de001401d813d030201bc002811f0e3e147420187c08303030c4ef413d827a1ca428e817d88061f3209ec4010812126424685250e6e219c3ac405f823a00141fa818307e6017c37a88ab0279017e08e800500de060c0d3805f01bb16f40c0861a80bf01bc00283d904ba0b1c26f84e908a2121c24c85250eb209ac0ef81bb00be272c2f880dd02f9069e1c886cf083a047c4c98644830700ec1d3806f007600140c187290fae047c39b8984830701bc01d800504ba137c2748487093214943ac873712d904f60e7893712fe00d41d8411d80760014037877f023a162c09e81818b1a28640bec58d135202fc1408a0d148e20e41488990827b1ce437b8779074e088c3c2411d800a00ec03785fa8187124c24a8573094901be037803b02c6047406183ef027a05f41f781cf006a274c0b48241031626ac244848709c2124c426896d0f6905f63a5803513a61d3c12085b7109904f6399876f006a274c06f8773048227dc4ae884c818718344d4858d00b2252408580c3050220e415a899080df058c01d825d09be137427384e9090e24ec25e849900de149447c865480df0f64399856b0ada1d2c3a4811f04d625b428c89dd066a092418a806e823b06040be8183023a00ec0a882f7027a061e43a86e30fd207f424e870e830706040be8183023a1c4a0c1c17d0302097426f897b108605f447c86e283030e3417b817d82c618dc1ee803b0caa0fe426f848710de19220b1c38d02c505a612f89fe82c70d241df83bd10750556389877503aa1d420a4c3eb075a03e44e382ef143505161cf88908137026c170411d82a211d201dc03b023a0e844ca899d0b5e0294035413d829229140ff411d94b200ea036c231007b048c13b403b807601b408e8a33031604f41c68a3b05ee00f209ec6710ea21ec40a8855e80db00ec08e80050fae28cc4ca818b00be1d843e680df139e122424584e108aa12cc1fe83f901e20f0419583168077097426f8487023a0014519818b007601b42d1838d027a23e42f5406d84ba137c24385f11336273a01dc5a3007604744ca85571466062c12e84df090e25ec1c6806d027b192441a866880db0e3408e88f900da210c11286e28077097426f8487000a04744ca8557027a089401d413d9466062c4de806d048226ac326406d932a28cc0f889bd0b4e0dec050806d13da0d841d1411d800a047409e841d06d20bdc317413d823a001413c862b11f21a6c1c682f6823b001408e86d9028a1a0c0a6841d027a1f5c1e183150f4a0a2430d413d800a047436c8683083a1f741ed8180823b0514002813d023a097427384bd06e2055435e413d828a001409e811d84ba137c4bd83d90802263c08e89670c8904f60b185e10a8e08941f980c713520a4409e829d1285058e35e825d09ce12f40aac6b10d9e0c54450831d0b1a17820a2c005028a055408e816904f2100428e861e828b05143158168828b058c0a2415582aa05f4002836902a21be420e851d0d2905f60aa8005028b1ca40a286d882d318bc1b4868282cf0c54450415582aa097426f897b02920bda0aac00502c504fe09f83848293210c0ff411d82ce188208dc7650e5a177208cc0c9027901960488064800b0014023c33b094e011a07fc33b07121fd450040d987de274a055c293051a0cfa02cc3f3018e234a023c28d0a5500f62d8867a807707c44ca8a33032627245188a2f00e615d41d7400586ea001406c83f5007626544ce8a3303e2007409d837b04620654149828d145e203201dc00501b200ec4ca81f1008e0c5401e86370c720bec15083fb0c8500f61b5863f000a03644ca803b007a19a402c8a310b5d01661fc84dd12760e5428c83a10ce100f606c8005132a07c401d803d008f0cec3ae865e807b0dac31f83f909be25ec43c81fb09ce12f426e847d03320d1c49c81190236281c12088cd110a04c40aa84db08b100ee31d83dd03f60fe426f8487052601a4325818b047e037c33940058076001401e81df01b20dac0fa8047062a069c0b483b51402062c02c814d0d121acc03586b710e21a6202cc183109a06d2023c03d06d6158c06c81f50076001408e83f909be25ec0d3833b0e4a011c1dc80590d1e0e443854059915a1abc36186d0807700141b5863f07f2137c01d831514a6088201dc40f01561292002c05902fa0014347868903ee1a2a002c3dd07ee137423e81fb02fa016401e836b0ac606bc00286fd06761c9410983b50176166c506830e800b0dac1ee83f709be25ec43c814903f6137423e84e7097a139423081df03ee14f435f816b030e2334109803b000a072c07f8331084506be1b583dd07ee139423081df0d5e1b440b5818706761c9401c83b909dd05f602c817d07fa103426f839112f6109a0bec3dd083e22b202cc03d06d618fc1fb84df09ce126c25e80590c46189431482fb066e03bc1da82d10586166a02cc36b0c7e0fdc26f849b00b218ec31b8635072205f20d4c3a11401016601e836b0c7e0fdc26f805909360e4c1e88405015619240bec2fb05a502ae202864a80b3) (ReplayFast.packedGroup 6 0xb7404580370592112201bc881017a13d407980368117024c488890d0002022c434809d102a0afc49f830e813b000c487802f1225022e04580938006243c02088bf011f0b34517886880830104146408b94622442001c003008221a2001c1410586000c0458915021603b401bc0e3113d000e04780370572000c04e8104806f023c176891101da227c06a88810126024416c8036813b0a1c05b83f081370004510408f922624344a28911054e2434489891101220354440809b122a0ca4047409b85de1342049ca191229023e16b82130885022e489890f102a022c4df89108117000417282bd060d019621e803e808300044e44037809e00040808423037a00dc0a0402b86f20ee4015402f855609f416e842f1469000e076889e8003000444f800301da21a2001c001113e028407488be80030004039895e800302bc488800100060b6c16b82d5122e2434487830902b5000e001886912260b0440a80a1117e02bc488832f1375000e017807100ee000403a80ef117e279448182c1102a0b3c0018438805f00040578911059a2834487402b86a60dea000c0af1222245400083291225000e0cc81a5033a2344480802702bd000648a802b121a0004434808b117e029c056800300ca243a001c041015a240c0538815015e244416c82cf06fe24040018463130e28d2001c19d037e00bc0c88133025e000c4688a050906023c07e8101113e02cc440408b809e00bc0578911059e026c02080af12220b64167808b102a02a448181bf1202066c255845d06fe0a64487408b815e244416c82cf011601dc04984ab05fa0b340c7890e81270b3c4c380928083245c0208903015a22fc01782cf015e244404e843f095612a404f812d07320c8204fc2cf08ba071204ec8bf009e02bc48882cf01350106027802f015e244416c82cf0116070c04e84a902de040c2718101121608e444f40018056243448a8001122a243c13e80a1117e03dc0518903005e02bc48882d9059e022c020890109061102020c025121e028c04f80af1222093402081b302bd010640a837b0081093613e80af12220b64167842e800302bc48882d9059e022c18080a1117e00bc057891105b20b3c25584a908ba0934000832c849b028c126402b922a093c015424d9206070c0df824d122d093e12780af12220b64167829b0956261c15d8903015a02a445f809310290aee0e182d285370b3c057891101160bf4166886901460a6c481402b815e244448a82d9005621a404f819b102a0b3c0458a1d0955066e16780af1222022c180402b815e244448a82d9059e022c027819b110200ac08082d08337013c0578911122a0b64045807700ea01c415d88bf014e268440a890300520b842718103113e066c48542e1859e02bc48884a9013a0b4e27b891680cb205448180af12220b641678075059a019417a8199033a0dec4f189008577245407b804f015e244416c82cf01160aec168c16f09520bf4166824e85770b3c01488150576165a167c0af1222244c15688150583029c45f809f051b03bc434424f9292243a126c37f120108e6440819b816627a2057c0a510d202bc0a0c0ef117d04de0ef8491047103fe17b864a80671d8c019878701fe1cac3ec813710e503fe07f824100661e1c3ec811f13f604de06f87ce81ff03fc06c87e081ff03fc4c5897b026d03fe0198787048a03fc4d58487026f124c09b87d881ff051c07f818b0336050436d40ff80661e1c1228267093203fa0a0c0330f0e092442f80ff80661e1c122840504ce124c24389ab031610243df838d01fe1f6a09bc03314721e1a019c7630f9e093439580330fc2088c3ec4033826e093c2e087cf01be0abc244895b131618740a3837514660fb4149828d13ae050401942af83e2296c4e7424f8f9e1f6c3df838d049a1cac4f8895b10861a1209bc7bf026e10143b141378db60e4409b86db049a093c39542a987221092127c8ad0d0909363b187bf049a1b6c1c88405026e093436d876303fa0aa2126c5c103e218741278059849a0162154c8bb0d090a8e2008896852f0dcc08b41f78df620cc14b81f681730f4c05c429d853a0a8c3ff82a710010a8e15482ab11950a7646387fb055a232214bc2ad055624ba13cc8a304df1a040a686d684d70f8410789050821097e0fd816b09ae22b211fc23f1379092e12588a8843f206410f82ad054e202a12cc80704ab239c15588ec849312642468524830f262c3a3408782e2021c03b8186847f08c41178123140d061e04281868477194c4cb8666834f069c50342378582276a110c15111e1085e3e7871b02d619e2047c08f0881084e223855083ff064c0dc41f7905e0a9c41841d7945607744b041d5889606d4154852083970edc47241b5906e21144474119867a04620d7c26f034d04661f989430232006a0d3c76d0755061e4f183a482fb10040be418388021014352418182a605442e34155868629020a7c69101b5052600c87e68077057401d413d871e053a06ec3a113aa0c940eb8258801b0d1c0b1800d00be051c23a805f028e0da4378868b01ba1c3c41f818b030e1b8c4098154801b003408ec3dd0476017a006c16300be047441f8839073e05744b985af133e00341e2411d828e1c3c06ec49d03fa1b8a05fc84b02b901be120892280bf017c002806f01ba1ef408e85990c12)))) (q (q (q (ReplayFast.packedGroup 6 0x4a440480dd0e6e28a2001c04500f201a401482330252185c06e825b000501e6014800c808b01a401480090459006600c807080230044253804480d300a4034807900fa22944558327079e1554188406986ee0a2c0388069052200a400d80c114920a2c14880710036030403480290256063c06e808907061cec1914089896e286405c4071868a01c2034c08905160a3c148802900d201ce008804480d301a408481af0246064c035826280d3023403481950f86006c06080d713a201ca044ca0702460484517828b051e0a440468893011102360b0813900e30654038408983fe153404480e300360a7c06089d1062501360f881a6808b05844494029809a00a402283d312920a4441c8724809b01140138045004a0132038c38505e20e22026c045005207fc0dd89a9000e0fcc1488021003e013418980cb043202c42a540458052080410180711126006c14080ab13520f4c48f83830516017c0468129003e185c02240ab87e625944ac408d8052080410180711126006c48f828b008e0fa44d84045808a0edc3c64045876a06ec022829c80e300a41e988a50052080410180ab02c100a606380fb01d60d0c19d834507e208240cc812900e2032406580e70fda224c00d8291004a00840dd81b906fa0e040f98173126e26641dc80290876172a014c08d005206d421d804302260ab403f407181d60cec1f9813300e20a441638430818f03ac19d834507e6031c099807105220584449843081f703ac19d83450fda0fcc44980fb00e20a4421840fb87d20fc4075833b06f100a644188b510921fbc45b88af117203ec0e3802882271fc440187fd0fd61fe409882df02d901d632c811f0cfd01ce15a831280e303241f982b30625008e19c813c802f01cc03a807103ea0c0c2ba40098012256411580e080130dbc1bb8009002e0d4c013899f02b9005e004802306a6052414a4009802e0f9c4ac822b07d206244e48073019a02d4004404b87c6097a00bc3e702ea256400b82710456012c09f83e9021a10ea00bc3e712b208ac1f4818902fe005c238811304ed005e1f38009802e00240bd417f816a08140bf88f283130f9c0bac313149a0c4209fc3e903ba24d409f817482ff24a4066417b87aa0d4414a416f811628ac2b1827282cf0ea4044841903a20eea04bc52d1051024610a84d8811b023404b80910fc902363ff808d10a9057e0fd88e3048e11940bd826a82b30d3c263847b040e0f241e3834c826b262c05340e981d227da08cc0950bd60dbc1b985f30be21eb44a94095812a007c09a84e7097a17ac08c85f70bea029c0b3831f0bd9025604a83750be104d608c85f704ba17d204ac0950be904662fa81190be2025609a80950bd504662fa8119000a051c0abc4e112b6214c10341198232179401f85f4823317b42fa850f06d617cc1ed83f909be25ec20185eb000a051c15485db12e2055c0ac8235023204b610381f901d5010619c884302a20b1200fc16f025a18142ff80ff000a04b43028147003e057c0c4812d046a181407085f90bfe03fc1d081a906d606342cd89ed0c060904143800100820f6c0bf8428831305bc09686050bfe03fc4b886070bd204ec47f416f81c204b42ff80ff0bce08c41b583650116180a096c5ff0259057e30388ff0bd104d60a880e181c2176409a85d502c6173a0adc38f12a905560a9838f09f105064b8800c826b0dcc09a85d3051e010a09ac5d907fa137c4bd81348277051c0024135826a0012070c5cf06e617541b785d7071a038425f89f10ba104d652885c882670d040aa412f87c207a2021c0430c6a049c4d785cc808704cc3298661023e04bc333812707ce08ec021831d092a0c4424080bb120d04ce09388570b9904be14b8126825b0dcc07f41278cca024c332865d012a03fc323898b11fe11cc333810592fa036a081c0ff06e602dc38240ff8e86040c30089af0e0203fc3b48105090a037c3c94105823e1e6a07fc10301fe262c239847d07d2040c3d287010cc6092c1b787a081ff03fc082814703e226545198663003a04ec1bd822b0c0104160a382270cc60dbc0a686b103e22654519801d09a9040e3d287a3012623fa07fc8db0d6103f647b872281e70d4c076c9c91329017606f805d13b1021e19d81350506021a06dc1a903160b9c4ea40d587da0c4205ec20514a900a60148436814f02f43ad8373014d02f605380b786a60012059c15103c6288c0c440af869e131420084ce814f1d643a580a70dce192c056c38d02a209b442140a7814e1d6c4d785ee814f1d2c3ac838d01fd02863e581510cf1027e30c809d82a2176204dc6fb10a1024e0a3805e811f284c30f81530c79022e0b5800080cb230c04181cc808327cc416403f9162001201bca07137a08c4091806a805f0ab44a388ea80071bec4604001808222fc01b802f00020ac44888003011e243a01bc037102a0004152802f0562244404b803f086a12b400182ff121d000603289110006243c01784f7122e0b7c01b881512260ab400089150652022a000c037005e010445f800102160c2c06d812680cb00bc00089a6806f026c017c037121a010445f8003121e00bc48880d5102a134c04b8064805f010445f80370006243c48680d5102a244c0178a3110d1022e02088bf0006243c04b803f086a12b404782fc806f2434001890f04fa) (ReplayFast.packedGroup 6 0x1524263847b040e07e401b898b068e057400487350ba2078c12a80b2804f009c00889510452177a013c40b0022189c44e834702ba00bc19c801906de075c346886d07c6009c0b584c906b60aac46c403787ca0242017c36f001200442058019068e1dec364815302ba19dc05981e3007223b401782588033008400c8036802f22ac00b806a806f00dc08b83770f960ddc33c881b14861eba01bc375052e1e5a00cc3f50032013c028859506d61e541ed8053024e213426e847d12e21bfc0fd816b041e090401b4053809e0dac3ca83db07ea1ab41fc812709be05344bd898b0e81014600c8375009f045c0a085a5017e017a00cc04f022e1d0400281fd028e0064103404f809e01441ba875280a3024c4c5847b09d211cc4be804f006a036c42687c8809f013c3b7838d0f020dc44c783db0ef5013e02781630e91013e0fe800d07de073c45589d302d2090412b818b026e15d2022c15d00bd009643c88e88043009401087d0804b0114366802506d21f32012c025051e1e62022c02500061e62012c0250cf600843e883fd09be25ec02787cd02a20112027c0210fa2001401087d1004a0ff426f897b028e01164c58756804f05ac4368151144d009601087d1062a1f1a010c6130cf626bc38e83730f9a02b43d8401b8042006c2fe8027008a07c40db8119031600943f140458c16178c1c884f90129009e010801b0bfa00c408c898b08e625f4157802581be1842010c01b0bfa051c04f836b01c208dc0a685e303e228cc4f6837b005208c200dc0950c16006c30c838d013a13e200dc33b04ca0a3c00f836b076604a430b823513b61c942994019820a11ca009c0130036137c1fc83db085a0dac01080130036137c00c83f9077e097402780270b7611b429740218026006c26f802107f20f6c21683fd004a150c18a850b051214ea013c0130036137c1fc83db085a0dc408b40258052008600d84df0026008400d84df002625a4009805100a61f8c0a3800d000a1572010c9690a9d006e243859312f615b400d8535004221e4014854e8043121c2c98013028e001401381510a3d006e24384670026013c0298579003604ec013401b809e014c0d640198042006400d801300a2014c012800d04ba25c40224025804a008402880530fc615da010c0250026015402b80130036097401280190b76285c010405782a2004c00d825d003225c42974025803600940094055801a006c2ae83dd07f2004a022c7e30b0500961b58021909a10b200dc0190036137c2588025028e25ec02880550042004c00688790ab9009e2c98576804b017c009401b89be12c402880550036008601080a712e2160c2bd85708043137c24385928037121c2c9897b0026153c09d88788033004c02f814700a2014c3f185668027004c01085110042004c29180210026015c2a980190a72006c0278053115a11e423480248043008400c850b0032008428b80190042006c01389af0a61009e00c80210a862734229895b0036210c1b9854480430084013811f0a4d009e028804f01e2114c4ad8021004e146c00d887b06e614a2010c14d03c6009c0278053035611ac22a89cd0042156a013c01b06e6009c0a9814d0a51009e00d804506de00640ae801b00aa013c029842d004e216c43189ed10b20dfc432835710c20ddc14340278032057402b801300aa014c033805d145a23844f688d50a12009c2c0405d86ee006a02bc9af003500860fd804f00a6078c0a689a28033006c00a80190b6a00642d080130b0e006c028805500a6029c12289d900ba12241e083cb090208f41f38029063a0c44108855a8033004c01080190b21008600980210033273400c844e8043004c02880550b0a15ec25a848d004101161b9801b8026163c2d9801b1399009e0518064804b15e41b985888043164c2b3401980a2014c4be80190b0a16b44ec8570803325f4257805100aa014c2bd831b0ac2160a009c00900a2013c009801b01e1004e00980090b5200842e2805100aa014c00c8319063a0cac1f680070836043c16588a68033002400c4021802600242d4805100aa15ec00cc4b5091a006200dc44f12fa00662c9857e802716cc42b85128017002c00880030052156400d80251302004c18780190041004e00185590052002c00d8025130200440668013025600644028045043604ac03b80d303aa1e2c1758382803309840958281052a009c02f809a802700a411780030052002c00d802500260114319894f019e26842d58019052901160018559032d00960428021018a043408382330f110086187844d0621006e0058011000600a4182801b022a042c0888789097608ca00dc011064e0bcc014826113120c14001893f141a006c14a80270042017c0fb821a80370a141c140198502152c10d400b80ae004400189c90ab2002c012830500360a044108378802300a406e8007805202f400a8003126e05c42df800705260de2003c029017a24dc0b889b50022001c0358019126e05c400d8045082a104c05a80d4808b07bc2cd8161037602942ba4011800e01ac49b801507da00a44fa81eb00da09d2003c00700210056014800901b9000e03982910516000c00a80710035000e0148045000601a40f881bb145e01e200ac015051e0a440b0407385220a3c0394079846209ea001c04500d200a4119828f0006)) (q (ReplayFast.packedGroup 6 0x3c0118783044a0fcc3af800501ca037c014812504de2262007c00f0e4e00bc00240238ebe003c00282650fbe20440e0400f801e1f543c1801113aa1eec12080050806219a007ca590b720e840078a0704a6068a010c4df12f601aa00cc3f312ca0f52009c0130032047437b4019823a1ba400b8019023a004438f81fd062a023c3f9401d8742105a00cc017023a1ca437480c3143e1c7a009c00d002e017c0a38013062a11d438f401380be051c028800d002611bc394401380be051c006897509be25ec43c871f0e1a0bec1508005803a008420080050032004c1b9860f00ce00a42ef401d800a004c1b980270c1d00660168013045a0012009c019000a0dcc00987c1023e26bc38b81fb06e619d41b787c907c605ac4b782430085004e00289af000a009c0108401004611ec204802312f6124c239847d127600140138021080200641c7802503f6091c1f0839d1046241c4ab826904ce221c17181010392026400e803900260e6a012c02100321c5451c86e48047008c015802502a218e2015c38d108619a2011c0050032009c01084010812109424c84bf00461c5403880568047009c010889b0c720dbc42387188033001401683730ef20dbc3bd80190de6195c020838d0edd0066016800506de1dec1b98779004e00842008657004600aa002c02d00321ddc3be80050ef200fc1b4802a800b00b433683750042001400b8147062a20f439a402b80521a9a00cc0190f8a1eac01b80210cda0e8401f805d031a029c26f8241090e00aa01bc0190f8a1eac1fc80190186029a00cc0190eaa006401b803f0ea60da4014869c806f0064336833b00420dd40028017028e0c5450f846f09be1b944bd812c803307f400c8147131625ec2498037131625ec249847b09d211cc49d805d007e19b4010883d0fee0cac28640198032262c23d84e9009e0174002803e809f00644c5897b092607f401bc11f147211dc0108241048600dc4e94019803202841b58033009e19b4010404f823e092412283df0a0625ac00d831d0b1a04bc38d4019800a00fc02e80c3009e0c5400c404f80ba13a424c84e7097a030c199896d00420c74037403f823a003438b403787de1c6a016c04f006e002401f805100be27e403280870059013e014803680870dcc3a9403f806e25c400d803f006e07c402c403f8eaa1b2c33c814d116613e201bc037007e003438b8051004211d412e804f028e137c51984870316010a027c6c700a200841ec817d08ea09744c784df0342121c021c8890ea500fe01b80090f96002438d8679015a1eba01bc037001201a4365871b1166206c2198678806f0144010805f028e01a423a87150d1a1c2401b831506ea005a01bc3910b3900b629b88bd071e1ae2015c0e9092d007624784b9009e014c016820c802f015401b836f003a1c0c01f876b00da03fc00b87a70f3a00ac0214057894a102427f8056805707ec12381510055007e1aa816e803b010c00e80170e8e01b407f83ff0a0d0076021801d007e1cc401b837301fe00740a8803f131611cc23e824b00aa1bba00ec043006e0dcc07f8151003e26bc02d850511be057c40f81e103ca0e5c00e405b94a60d7c512405580b600da009c15107be05ac0fd82470026207c282805512dd004e12381fb07be0ce44f388df09fe1404281814b079a1204261849906b2241c134827f01ea004a038c4a509fe11fc4118247120e13c4151805587320e5c02a406d86e600da02dc9af003d00fe0048037807e03fc02d800d0052016c01f811701fe01b402e84df12f6088401b406d86d203fa01fc05b14a600fc02e84df09c225ec036804312ce0aa439f406d8cda016c01f805d09be25ec0008005028e00da01fc34700b600fc081405b80b61ad40368001043501b602d80290d69016e3a2879700b619b43cf87a9008605344b380df08e6213c22d87e280b7055407f40178cda045a007c00f07d60eb402d81d301f207b4036400f801e19b400b8378801f0e842b7896110fe003c12885c300db13b42ba40518cda005c028406b8cfa04d2028ca3700a203e40f683eb0289014650b8a368057047c23b401d82020142000c35300520dcc034822f06d60dd40bb8001071600740dd400186ea00141b9836b000203f4015801100d500ae000803302d600ac382871105f6025a035c00506e60dac07e80690c82196403a8687033e0c7c10b4069805200441b980f3130608fa02bc823073a0b8c12381fb093211ec215826704d221e44ab809901ee015a033c15302b5019602e84df094a168c4e0405d87fa0fe41de825d00ba00a40328005028e019c18a86d50f6e055c154406780ba01941fc83db04ba019c02e8065000a051c01483f9077a09741b6879102ae0aa435b406786ea1e9a032c02907fa0fe41ed825d00ca0c5403383710dba0da43ee406781fe0da435b40658fae0da436a405d805219b41fc83d7024a017a009c01306cd015e009816480ab004c0404053802605e2028c0130845013e00984448073004c0f34037830e23fc34c402f8fbe1f54111875e804f0d1c008815d06de2274013840b0012004403d80831186006401781cb07ca059c054821e805f102c00c82a5149d009e01783390012004444e8027071e00dc46e81fb0de618e423680ef111900de4a8822908160064152836f002222740178027071e) (ReplayFast.packedGroup 4 0x1e003800a803b009c0308024802f0aac00b4015855a005a009c3e312c500460098011039e0fbc1d0801d141a050a009c01307ca005437a402181a205d2009c0350066004c01380530042022c117800700a222b423c84c50aca19b40064021806a076a009c66d001a0e34010805902a2001c01580130046016c51e4021801a0e3401a8033111600340178843004100be006838d006a00cc19c834b098a15f40154021931600ba007c2fb002d001e014800303e201a4007800707760de41b184151041001e001800f000e117c4c18306801f26f450380030462048c034804d06f203b4034839f004220e2006c00d001d006e006801a80b7003403a4033801a00ca02cc00d04f1015e006873c80ab00343dd4053801a1c42028c00d0d81013e0068686808b00343694043801a1aa201fc00d0dbd00ee0068722807300343974037801a1a8a017c00d0dd900b60068692805700343274027801a19ba012c00d0c59008e006865880271904006c0b7001a008c0128003002500960148023816e0112010c14903620f141dd400d801a00a41a3803b001a017426f8021080a008a010c00d00ba13a424c802106d21a5c4b6824101b2003402e836909be060c011c387001a017c0a3805d09be25ec26089b7071e283a010c347001a008402e400f8036))) (q (q (ReplayFast.packedGroup 3 0x11200dc0090035007602b801c80070dd41b88009002200cc00c800300aa003402c80af004500261bb800907ce0dbc0ba8011018a008427e8327103900861b9895900120dbc1f38175018a009c2ac898101a6008403b89c90049009e00483e706de05d40628011128e207417483268013002400c822c804b01fc2258015036900660238029000a100c01289af0032060408d8954803300944d783f306ee08dc1b78011005204944ac800900320f54275813301960874013820b11860c9c186401987e60f4c00c894903b1009e094880900921752012c02900b200a402a81590019008e01c8041009d002e016806300a5) (ReplayFast.packedGroup 2 0x100c009803b00a6003c030401388060074019816b029a22b423c847308c211f44c681850026077c120803d11b2005400b88d7056e128a00fc223006d002e00d800508060004001800900620d4c1b58033002200640a780bb003a0084005803f005a0c7c0af801f0085002e025814d00162172010c03b0096)) (q (ReplayFast.packedGroup 1 0x4006800302b10016004800100b1000e0008009000e0152000c01900060dac00d817700160014000800906a60044117800f007e00b400f8044801f) (ReplayFast.packedGroup 0 0x480030002001a001c0050012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14778 : (runProg 6 (evenMask 217) (s14778,get4 s14778 0) p14778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  intro h10 h14 h26 h28 h30 h64 h78 h84 h90 h93 h106 h107 h108 h116 h117 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R (R u106 (R (R Z2185 u74 74) u105 105) 106) u108 108) u122 122)
  have u98 := (R (R (R u106 (R (R Z2186 u74 74) u105 105) 106) u108 108) u122 122)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s14778 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z6789 u108 108),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u121 Z1276 121),(R u62 (R u57 Z3125 57) 62),(R Z4843 u12 12)⟩,⟨⟨(R u71 Z329 71),(R Z7217 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u98 (R u65 Z1689 65) 98),Z3575,(R Z5181 u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z7568 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z2055 u56 56),Z3883,Z5448⟩,⟨Z982,(R u117 Z2764 117),(R Z4416 u93 93),(R Z5637 u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6833,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,Z1390,Z3321,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R u71 Z362 71),Z7332,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u107 Z1799 107),Z3656,(R Z5229 u93 93)⟩,⟨⟨Z790,(R (R Z7693 u28 28) u108 108),Z790,Z790⟩,(R Z2426 u43 43),(R (R Z4136 u84 84) u93 93),(R Z5489 u112 112)⟩,⟨Z1083,(R u120 (R u117 Z2853 117) 120),(R (R Z4623 u109 109) u112 112),Z5693⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6923,(R Z166 u12 12),(R Z166 u12 12)⟩,Z1553,Z3385,(R Z5100 u84 84)⟩,⟨⟨(R u107 Z523 107),(R Z7444 u28 28),(R u107 Z523 107),(R u107 Z523 107)⟩,(R u116 (R u98 Z1860 98) 116),Z3776,(R Z5266 u102 102)⟩,⟨(R u65 Z854 65),(R u121 (R u117 Z2544 117) 121),(R Z4224 u109 109),(R (R Z5524 u93 93) u109 109)⟩,⟨(R u7 Z1135 7),(R u57 Z2940 57),Z4704,(R (R Z5817 u109 109) u112 112)⟩⟩,⟨⟨⟨Z263,Z6952,Z263,Z263⟩,Z1604,Z3512,(R (R Z5131 u84 84) u112 112)⟩,⟨⟨Z615,Z7506,Z615,Z615⟩,(R u7 Z1996 7),Z3860,(R Z5419 u93 93)⟩,⟨(R (R Z914 u84 84) u90 90),(R u116 Z2643 116),Z4351,(R Z5576 u93 93)⟩,⟨Z1187,(R u57 Z3031 57),(R Z4778 u12 12),Z5868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6796 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1341,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z4853 u12 12) u102 102)⟩,⟨⟨(R u71 Z333 71),(R Z7297 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,(R u65 Z1701 65),Z3593,Z5210⟩,⟨⟨(R u71 Z739 71),(R Z7584 u108 108),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u107 Z2232 107),(R (R Z3979 u12 12) u84 84),(R (R Z5456 u102 102) u109 109)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R u117 Z2770 117) u118 118) u125 125),Z4447,Z5646⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6843 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1430,Z3333,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u71 Z366 71),(R Z7353 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1825,Z3689,Z5245⟩,⟨⟨(R (R Z807 u78 78) u112 112),(R Z7749 u28 28),(R (R Z807 u78 78) u112 112),(R (R Z807 u78 78) u112 112)⟩,Z2459,(R Z4167 u84 84),Z5498⟩,⟨Z1095,(R u120 Z2859 120),(R Z4643 u109 109),Z5707⟩⟩,⟨⟨⟨(R Z191 u84 84),Z6932,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1563,Z3424,(R (R (R Z5104 u84 84) u93 93) u102 102)⟩,⟨⟨(R u107 Z535 107),(R Z7470 u108 108),(R u107 Z535 107),(R u107 Z535 107)⟩,(R Z1894 u53 53),Z3786,(R Z5287 u109 109)⟩,⟨(R u26 Z866 26),(R (R (R Z2581 u34 34) u52 52) u58 58),Z4235,(R (R (R Z5534 u93 93) u102 102) u109 109)⟩,⟨(R u7 Z1148 7),(R u57 Z2946 57),(R (R (R Z4754 u12 12) u84 84) u93 93),(R Z5823 u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z6961 u28 28),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3531,(R (R (R Z5140 u84 84) u102 102) u109 109)⟩,⟨⟨(R u14 (R u10 Z653 10) 14),Z7516,(R u14 (R u10 Z653 10) 14),(R u14 (R u10 Z653 10) 14)⟩,(R u71 Z2012 71),Z3864,(R Z5425 u93 93)⟩,⟨Z922,Z2665,(R Z4376 u93 93),Z5592⟩,⟨(R Z1207 u56 56),(R u121 Z3048 121),(R (R Z4814 u12 12) u93 93),(R Z6727 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6802 u108 108),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1364 u28 28),(R Z3234 u64 64),(R (R Z4881 u12 12) u109 109)⟩,⟨⟨(R u7 Z338 7),(R Z7303 u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u106 (R u98 Z1753 98) 106),Z3614,Z5216⟩,⟨⟨(R u71 Z746 71),(R Z7592 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z3999 u12 12),(R Z5462 u102 102)⟩,⟨(R Z1046 u53 53),(R u62 Z2792 62),Z4467,(R Z5662 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6851,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1444 u84 84) u90 90),Z3353,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨(R u71 Z370 71),Z7399,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u98 Z1845 98),Z3735,Z5252⟩,⟨⟨(R u1 Z814 1),(R Z7778 u108 108),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2475 u46 46) u64 64),Z4195,(R Z5509 u93 93)⟩,⟨Z1103,Z2869,(R Z4655 u112 112),(R (R Z5731 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6937,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1588,Z3452,(R (R Z5114 u84 84) u93 93)⟩,⟨⟨Z578,(R Z7491 u28 28),Z578,Z578⟩,(R (R Z1946 u34 34) u46 46),Z3823,(R Z5293 u112 112)⟩,⟨(R u26 Z879 26),(R u116 (R u98 Z2589 98) 116),(R Z4316 u93 93),(R (R Z5541 u93 93) u102 102)⟩,⟨(R u71 Z1163 71),(R u121 Z2957 121),(R (R (R Z4760 u12 12) u84 84) u109 109),(R Z5837 u109 109)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z6997 u28 28) u108 108),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1649,Z3547,(R (R Z5147 u84 84) u102 102)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z7525 u28 28),(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,(R u71 Z2019 71),Z3874,(R Z5432 u102 102)⟩,⟨(R Z964 u84 84),(R u120 (R u116 Z2698 116) 120),(R (R Z4391 u93 93) u109 109),(R Z5602 u102 102)⟩,⟨(R u120 Z1223 120),(R u121 (R u107 Z3058 107) 121),(R (R Z4820 u12 12) u93 93),Z6780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6813,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1370,(R (R Z3259 u125 125) u128 128),(R Z4892 u12 12)⟩,⟨⟨(R u7 Z342 7),(R Z7310 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1787 u43 43),Z3619,(R Z5223 u93 93)⟩,⟨⟨Z758,Z7613,Z758,Z758⟩,(R Z2319 u46 46),(R Z4124 u84 84),(R Z5483 u109 109)⟩,⟨Z1076,Z2843,(R Z4532 u102 102),(R Z5686 u109 109)⟩⟩,⟨⟨⟨Z141,Z6919,Z141,Z141⟩,(R Z1469 u30 30),Z3375,(R (R Z5094 u84 84) u109 109)⟩,⟨⟨(R (R Z436 u74 74) u105 105),Z7406,(R (R Z436 u74 74) u105 105),(R (R Z436 u74 74) u105 105)⟩,Z1851,Z3756,(R (R Z5260 u102 102) u109 109)⟩,⟨(R u65 Z847 65),(R u57 Z2509 57),Z4203,(R Z5515 u93 93)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u120 (R u116 Z2923 116) 120),Z4688,(R Z5738 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6946,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R Z1600 u93 93),Z3488,(R Z5125 u84 84)⟩,⟨⟨(R (R Z595 u74 74) u108 108),(R Z7497 u108 108),(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,(R u7 Z1986 7),Z3835,Z5302⟩,⟨Z909,(R Z2634 u52 52),(R Z4340 u109 109),(R (R Z5566 u93 93) u112 112)⟩,⟨(R u71 Z1171 71),(R u57 Z3019 57),(R (R Z4766 u12 12) u84 84),(R Z5845 u112 112)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z7176,(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1657 u128 128),Z3568,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨(R u7 Z716 7),Z7547,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2030,Z3879,Z5438⟩,⟨Z969,(R u116 (R Z2716 u84 84) 116),(R Z4400 u93 93),(R Z5626 u109 109)⟩,⟨Z1235,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4826 u12 12),Z6784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6792,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u121 Z1277 121),(R u62 (R u57 Z3130 57) 62),(R Z4844 u12 12)⟩,⟨⟨(R u71 Z330 71),Z7293,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u98 (R u65 Z1692 65) 98),Z3579,(R Z5182 u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z7578 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u120 Z2062 120),Z3886,Z5449⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z4419 u93 93),Z5641⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6835 u108 108),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1391,Z3322,(R Z5061 u84 84)⟩,⟨⟨(R u71 Z363 71),(R Z7333 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1814,Z3663,(R Z5233 u93 93)⟩,⟨⟨Z801,(R Z7701 u108 108),Z801,Z801⟩,(R u107 Z2444 107),(R Z4139 u84 84),(R Z5492 u112 112)⟩,⟨Z1086,(R u120 (R u117 Z2854 117) 120),(R (R Z4624 u109 109) u112 112),Z5696⟩⟩,⟨⟨⟨(R Z188 u84 84),Z6925,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1554,Z3388,(R Z5101 u84 84)⟩,⟨⟨Z525,(R Z7446 u28 28),Z525,Z525⟩,Z1871,Z3778,(R Z5267 u102 102)⟩,⟨(R u65 Z856 65),(R u121 (R u117 Z2550 117) 121),(R Z4227 u112 112),(R Z5526 u93 93)⟩,⟨(R u7 Z1139 7),(R u57 Z2941 57),Z4707,(R (R Z5818 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z6953,(R u14 Z267 14),(R u14 Z267 14)⟩,(R Z1605 u93 93),Z3521,(R Z5132 u84 84)⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R Z7512 u28 28),(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,(R u7 Z1997 7),Z3861,(R (R Z5420 u93 93) u102 102)⟩,⟨(R Z915 u90 90),(R u116 Z2645 116),Z4364,(R Z5579 u93 93)⟩,⟨Z1193,(R u57 Z3033 57),(R Z4782 u12 12),Z6715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6799,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1358,Z3211,(R (R Z4857 u12 12) u102 102)⟩,⟨⟨Z334,Z7298,Z334,Z334⟩,(R u106 (R u98 Z1740 98) 106),Z3595,(R Z5211 u102 102)⟩,⟨⟨(R u71 Z740 71),(R Z7588 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u107 Z2233 107),(R Z3983 u12 12),(R (R Z5457 u102 102) u112 112)⟩,⟨Z1023,(R (R u117 Z2771 117) u125 125),Z4448,Z5652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6844 u28 28) u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1439,Z3339,(R Z5067 u84 84)⟩,⟨⟨(R u71 Z367 71),(R (R Z7358 u28 28) u108 108),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1827,Z3691,(R Z5247 u102 102)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z7750 u28 28) u108 108),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,Z2461,(R Z4168 u84 84),Z5501⟩,⟨(R Z1097 u30 30),(R u120 Z2860 120),(R Z4644 u109 109),(R (R (R Z5725 u102 102) u109 109) u112 112)⟩⟩,⟨⟨⟨(R Z192 u84 84),Z6933,(R Z192 u84 84),(R Z192 u84 84)⟩,Z1566,Z3425,(R (R (R Z5108 u84 84) u93 93) u112 112)⟩,⟨⟨(R u107 Z538 107),(R Z7479 u108 108),(R u107 Z538 107),(R u107 Z538 107)⟩,(R (R Z1919 u102 102) u109 109),Z3787,(R Z5290 u109 109)⟩,⟨(R u26 Z873 26),(R (R Z2582 u52 52) u58 58),Z4236,(R (R (R Z5535 u93 93) u102 102) u112 112)⟩,⟨(R u7 Z1149 7),(R u57 Z2947 57),(R (R Z4755 u12 12) u84 84),(R Z5826 u109 109)⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),(R Z6967 u108 108),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3533,(R (R (R Z5141 u84 84) u102 102) u112 112)⟩,⟨⟨(R u14 Z654 14),Z7517,(R u14 Z654 14),(R u14 Z654 14)⟩,(R u71 Z2013 71),Z3866,(R Z5426 u93 93)⟩,⟨Z926,(R u120 (R u116 Z2693 116) 120),(R (R Z4377 u93 93) u102 102),Z5593⟩,⟨Z1210,(R u121 Z3055 121),(R (R (R Z4815 u12 12) u93 93) u102 102),Z6764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6806,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1365 u28 28),Z3255,(R (R Z4882 u12 12) u109 109)⟩,⟨⟨(R u7 Z339 7),Z7307,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u106 (R u98 Z1758 98) 106),Z3615,Z5220⟩,⟨⟨(R u71 Z748 71),(R (R Z7593 u28 28) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R Z4023 u12 12) u112 112),(R Z5463 u102 102)⟩,⟨(R u117 Z1053 117),(R (R Z2795 u53 53) u56 56),Z4468,(R Z5681 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6852 u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1445 u84 84),Z3357,(R Z5089 u84 84)⟩,⟨⟨(R u65 Z424 65),Z7400,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u116 (R u98 Z1847 98) 116),Z3739,Z5253⟩,⟨⟨(R u1 Z817 1),(R Z7787 u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z2477 u46 46) u64 64),Z4196,(R (R Z5510 u93 93) u102 102)⟩,⟨Z1108,(R u120 (R u116 Z2910 116) 120),(R Z4667 u112 112),(R (R Z5732 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6939,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1589,Z3454,(R Z5115 u84 84)⟩,⟨⟨Z580,Z7494,Z580,Z580⟩,(R (R Z1950 u34 34) u46 46),Z3824,(R Z5296 u112 112)⟩,⟨(R u26 Z882 26),(R u116 (R u98 Z2602 98) 116),Z4319,(R (R Z5560 u93 93) u109 109)⟩,⟨(R u71 Z1165 71),(R u121 Z2962 121),(R (R (R Z4761 u12 12) u84 84) u112 112),(R Z5838 u112 112)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7018 u108 108),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1654 u94 94) u128 128),Z3563,(R (R (R Z5165 u84 84) u109 109) u112 112)⟩,⟨⟨Z705,(R Z7526 u28 28),Z705,Z705⟩,(R u71 Z2021 71),Z3875,(R Z5435 u109 109)⟩,⟨(R Z966 u84 84),(R u120 (R u116 Z2703 116) 120),(R (R Z4392 u93 93) u109 109),(R Z5603 u102 102)⟩,⟨(R u120 Z1224 120),(R u121 (R u107 Z3060 107) 121),(R (R Z4821 u12 12) u93 93),Z6781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z6814 u108 108),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1373,(R (R Z3260 u125 125) u128 128),(R Z4893 u12 12)⟩,⟨⟨(R u7 Z343 7),Z7311,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1790 u43 43),Z3620,(R (R Z5224 u93 93) u102 102)⟩,⟨⟨(R u14 Z762 14),(R Z7614 u108 108),(R u14 Z762 14),(R u14 Z762 14)⟩,(R Z2320 u46 46),(R Z4131 u84 84),(R Z5486 u109 109)⟩,⟨Z1077,(R (R Z2848 u53 53) u56 56),(R Z4535 u102 102),(R Z5687 u112 112)⟩⟩,⟨⟨⟨Z160,Z6920,Z160,Z160⟩,(R Z1470 u30 30),Z3380,(R (R Z5095 u84 84) u112 112)⟩,⟨⟨Z493,Z7411,Z493,Z493⟩,(R u116 Z1854 116),Z3760,(R (R Z5261 u102 102) u112 112)⟩,⟨(R u65 Z849 65),(R u121 (R u117 Z2538 117) 121),Z4207,(R Z5516 u93 93)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4691,(R Z5741 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6947,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R Z1601 u93 93),Z3495,(R Z5126 u84 84)⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z7501,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,(R u7 Z1987 7),Z3854,Z5305⟩,⟨(R (R Z911 u84 84) u90 90),(R Z2637 u52 52),(R Z4343 u112 112),(R (R Z5570 u93 93) u112 112)⟩,⟨(R u71 Z1172 71),(R u57 Z3020 57),(R (R Z4770 u12 12) u93 93),Z5855⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z7178 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1658 u94 94) u128 128),Z3570,(R (R Z5171 u84 84) u109 109)⟩,⟨⟨(R u7 Z719 7),(R Z7548 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2041,Z3880,Z5441⟩,⟨Z971,(R u117 Z2757 117),(R Z4403 u93 93),(R Z5627 u109 109)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4832 u12 12),Z6786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z6794,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z1282 u90 90) u93 93),(R u62 (R u57 Z3131 57) 62),(R Z4847 u12 12)⟩,⟨⟨(R u71 Z331 71),Z7294,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u98 (R u65 Z1695 65) 98),Z3589,(R Z5185 u84 84)⟩,⟨⟨(R u71 Z733 71),Z7581,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u120 Z2075 120),(R Z3918 u93 93),Z5452⟩,⟨(R (R Z994 u28 28) u52 52),(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z4439 u109 109),Z5642⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z6839 u28 28),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,Z1426,Z3323,(R (R Z5062 u84 84) u102 102)⟩,⟨⟨(R u71 Z364 71),Z7334,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1818,Z3672,(R Z5234 u93 93)⟩,⟨⟨(R Z805 u78 78),(R Z7736 u28 28),(R Z805 u78 78),(R Z805 u78 78)⟩,(R u107 Z2446 107),(R (R Z4160 u84 84) u109 109),(R Z5493 u112 112)⟩,⟨Z1088,(R u120 (R u117 Z2855 117) 120),(R Z4628 u109 109),Z5697⟩⟩,⟨⟨⟨Z189,Z6927,Z189,Z189⟩,Z1557,Z3390,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨(R u107 Z526 107),(R Z7448 u28 28),(R u107 Z526 107),(R u107 Z526 107)⟩,Z1873,Z3780,(R (R Z5285 u109 109) u112 112)⟩,⟨Z859,(R u121 (R u117 Z2551 117) 121),Z4231,(R Z5530 u93 93)⟩,⟨(R u7 Z1145 7),(R u57 Z2942 57),Z4731,(R (R Z5821 u109 109) u112 112)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z6958,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1606,Z3525,(R Z5136 u84 84)⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z7513,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,(R u71 Z2007 71),Z3862,(R (R Z5423 u93 93) u109 109)⟩,⟨(R (R Z916 u84 84) u90 90),(R u116 Z2646 116),Z4368,(R Z5580 u93 93)⟩,⟨Z1199,(R u121 Z3045 121),(R (R Z4799 u12 12) u93 93),Z6716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6800,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1362 u28 28),(R Z3232 u64 64),(R (R Z4858 u12 12) u102 102)⟩,⟨⟨(R u7 Z335 7),Z7300,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u106 (R u98 Z1746 98) 106),Z3596,(R Z5214 u109 109)⟩,⟨⟨(R u71 Z742 71),(R Z7590 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z3992 u12 12),(R Z5458 u102 102)⟩,⟨Z1025,(R u62 Z2789 62),Z4451,(R (R Z5656 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6847 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1441 u84 84) u90 90),Z3341,(R Z5071 u84 84)⟩,⟨⟨(R u71 Z368 71),(R Z7359 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1836,Z3696,(R Z5250 u109 109)⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R (R Z7759 u28 28) u108 108),(R (R Z810 u78 78) u112 112),(R (R Z810 u78 78) u112 112)⟩,Z2463,(R Z4184 u84 84),Z5502⟩,⟨(R Z1101 u30 30),(R u117 Z2862 117),(R Z4647 u109 109),(R (R Z5726 u102 102) u109 109)⟩⟩,⟨⟨⟨Z194,Z6934,Z194,Z194⟩,Z1585,Z3427,(R (R Z5109 u84 84) u93 93)⟩,⟨⟨Z540,Z7489,Z540,Z540⟩,Z1928,Z3789,(R Z5291 u109 109)⟩,⟨(R u26 Z875 26),(R (R Z2585 u34 34) u58 58),Z4248,(R (R Z5536 u93 93) u102 102)⟩,⟨(R u71 Z1158 71),(R (R u57 Z2948 57) u58 58),(R (R Z4756 u12 12) u84 84),(R Z5827 u109 109)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),Z6983,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1638,Z3534,(R (R Z5142 u84 84) u102 102)⟩,⟨⟨(R u14 (R u10 Z657 10) 14),(R Z7518 u108 108),(R u14 (R u10 Z657 10) 14),(R u14 (R u10 Z657 10) 14)⟩,(R u71 Z2016 71),Z3868,(R Z5429 u93 93)⟩,⟨Z938,(R u116 Z2695 116),(R (R Z4379 u93 93) u102 102),Z5597⟩,⟨(R u120 Z1212 120),(R u121 (R u107 Z3056 107) 121),(R (R (R Z4818 u12 12) u93 93) u109 109),Z6767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6808 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1366 u28 28),Z3257,(R (R Z4883 u12 12) u112 112)⟩,⟨⟨(R u7 Z340 7),Z7308,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u98 Z1761 98) u102 102),Z3616,Z5221⟩,⟨⟨(R u71 Z749 71),(R Z7594 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2259,(R Z4031 u12 12),(R (R Z5481 u109 109) u112 112)⟩,⟨(R u117 Z1056 117),Z2825,(R Z4484 u109 109),(R Z5682 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1446 u84 84) u90 90),Z3359,(R Z5090 u84 84)⟩,⟨⟨(R u65 Z427 65),Z7402,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u98 Z1848 98),Z3741,Z5256⟩,⟨(R u65 Z843 65),(R (R Z2478 u46 46) u64 64),(R Z4199 u93 93),(R (R Z5513 u93 93) u109 109)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u120 (R u116 Z2911 116) 120),(R Z4671 u112 112),(R (R Z5733 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6941,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1597,Z3456,(R (R Z5116 u84 84) u102 102)⟩,⟨⟨Z589,Z7495,Z589,Z589⟩,(R u7 Z1981 7),Z3825,(R Z5297 u112 112)⟩,⟨(R Z887 u2 2),Z2613,Z4320,(R (R Z5564 u93 93) u109 109)⟩,⟨(R u71 Z1167 71),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R Z4762 u12 12) u84 84),(R Z5841 u112 112)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7027 u108 108),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1655 u94 94) u128 128),Z3564,(R (R Z5166 u84 84) u109 109)⟩,⟨⟨(R u7 Z710 7),(R (R Z7527 u28 28) u108 108),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u71 Z2022 71),Z3876,(R Z5436 u112 112)⟩,⟨(R Z967 u84 84),(R u120 (R u116 Z2704 116) 120),(R (R Z4396 u93 93) u112 112),(R Z5607 u102 102)⟩,⟨(R u120 Z1228 120),Z3071,(R (R Z4824 u12 12) u93 93),Z6782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6818,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1375,(R (R Z3261 u125 125) u128 128),(R Z4896 u12 12)⟩,⟨⟨(R u7 Z344 7),Z7320,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u107 Z1793 107),Z3642,(R (R Z5227 u93 93) u109 109)⟩,⟨⟨(R u14 Z773 14),(R Z7623 u108 108),(R u14 Z773 14),(R u14 Z773 14)⟩,Z2401,(R Z4132 u84 84),(R Z5487 u109 109)⟩,⟨Z1079,(R Z2850 u56 56),(R Z4548 u102 102),(R Z5688 u112 112)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z6921,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,(R Z1471 u30 30),Z3382,(R Z5096 u84 84)⟩,⟨⟨(R (R (R Z515 u9 9) u12 12) u43 43),Z7412,(R (R (R Z515 u9 9) u12 12) u43 43),(R (R (R Z515 u9 9) u12 12) u43 43)⟩,(R u116 (R u98 Z1856 98) 116),Z3762,(R Z5262 u102 102)⟩,⟨(R u65 Z851 65),(R u121 Z2541 121),(R Z4211 u102 102),(R Z5519 u93 93)⟩,⟨Z1129,(R u57 Z2938 57),Z4692,(R Z5742 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6949 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1602 u93 93),Z3505,(R (R Z5127 u84 84) u102 102)⟩,⟨⟨Z599,(R Z7502 u28 28),Z599,Z599⟩,(R u7 Z1990 7),Z3858,Z5306⟩,⟨(R (R Z912 u84 84) u90 90),(R Z2638 u52 52),Z4347,(R (R Z5571 u93 93) u112 112)⟩,⟨(R u71 Z1174 71),(R u57 Z3022 57),(R (R Z4773 u12 12) u102 102),Z5856⟩⟩,⟨⟨⟨(R u71 Z326 71),Z7203,(R u71 Z326 71),(R u71 Z326 71)⟩,(R u1 Z1672 1),Z3572,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R u7 Z720 7),(R Z7557 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2052,Z3881,(R Z5443 u102 102)⟩,⟨Z973,(R u117 Z2758 117),(R Z4404 u93 93),(R Z5630 u109 109)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4836 u12 12),Z6787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6795,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u62 Z3181 62),(R Z4848 u12 12)⟩,⟨⟨(R u71 Z332 71),Z7295,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u65 Z1698 65),Z3591,(R Z5192 u84 84)⟩,⟨⟨(R u71 Z736 71),Z7583,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z2078 u102 102) u112 112),Z3966,Z5453⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4443 u112 112),Z5645⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z6841 u28 28),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,Z1427,Z3326,(R (R Z5065 u84 84) u109 109)⟩,⟨⟨(R u71 Z365 71),(R Z7339 u108 108),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1823,Z3675,(R Z5239 u109 109)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R Z7737 u28 28) u108 108),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R (R Z2451 u109 109) u112 112),(R (R Z4163 u84 84) u112 112),Z5497⟩,⟨Z1092,(R u120 Z2856 120),(R Z4631 u109 109),Z5701⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z6928 u108 108),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1560,Z3422,(R (R Z5103 u84 84) u93 93)⟩,⟨⟨(R u107 Z529 107),Z7469,(R u107 Z529 107),(R u107 Z529 107)⟩,Z1876,Z3783,(R Z5286 u109 109)⟩,⟨Z864,Z2560,Z4232,(R Z5531 u93 93)⟩,⟨(R u7 Z1146 7),(R u57 Z2944 57),(R (R Z4751 u12 12) u84 84),(R (R Z5822 u109 109) u112 112)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z6959,(R Z294 u78 78),(R Z294 u78 78)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3528,(R Z5137 u84 84)⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z7515,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,(R u71 Z2010 71),Z3863,(R (R Z5424 u93 93) u112 112)⟩,⟨Z919,(R u116 Z2647 116),(R Z4371 u93 93),(R Z5586 u93 93)⟩,⟨(R Z1205 u56 56),(R u121 (R u107 Z3047 107) 121),(R Z4801 u12 12),Z6719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6801,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1363 u28 28),(R Z3233 u64 64),(R (R Z4877 u12 12) u109 109)⟩,⟨⟨(R u7 Z337 7),Z7302,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u106 (R u98 Z1752 98) 106),Z3613,(R Z5215 u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z7591 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R Z3996 u12 12) u93 93),(R Z5459 u102 102)⟩,⟨Z1028,(R u62 Z2790 62),Z4463,(R Z5658 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6849,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1442 u84 84) u90 90),Z3351,(R Z5072 u84 84)⟩,⟨⟨(R u71 Z369 71),Z7398,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1844 u34 34) u52 52),Z3733,(R Z5251 u112 112)⟩,⟨⟨Z811,Z7777,Z811,Z811⟩,Z2472,(R Z4187 u84 84),Z5508⟩,⟨(R Z1102 u30 30),(R u117 Z2865 117),(R Z4648 u109 109),(R (R Z5730 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6936 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1586,Z3451,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨Z577,Z7490,Z577,Z577⟩,Z1940,Z3813,(R Z5292 u112 112)⟩,⟨Z877,(R (R (R Z2586 u34 34) u52 52) u58 58),(R Z4315 u93 93),(R (R Z5537 u93 93) u102 102)⟩,⟨(R u71 Z1161 71),(R u121 Z2955 121),(R (R (R Z4757 u12 12) u84 84) u102 102),(R Z5830 u109 109)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z6992 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1640,Z3545,(R (R Z5146 u84 84) u102 102)⟩,⟨⟨(R u14 (R u10 Z663 10) 14),(R Z7522 u28 28),(R u14 (R u10 Z663 10) 14),(R u14 (R u10 Z663 10) 14)⟩,(R u71 Z2018 71),Z3873,Z5431⟩,⟨Z940,(R u120 (R u116 Z2697 116) 120),(R (R Z4380 u93 93) u102 102),(R (R Z5600 u102 102) u109 109)⟩,⟨Z1222,(R u121 Z3057 121),(R (R (R Z4819 u12 12) u93 93) u112 112),Z6779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6811,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1368,(R (R Z3258 u125 125) u128 128),(R (R Z4887 u12 12) u112 112)⟩,⟨⟨(R u7 Z341 7),Z7309,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1768,Z3618,(R Z5222 u93 93)⟩,⟨⟨(R u71 Z751 71),(R Z7596 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z2318 u46 46),(R Z4123 u84 84),(R Z5482 u109 109)⟩,⟨(R Z1070 u93 93),Z2842,(R Z4485 u112 112),(R Z5685 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6918,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1461,Z3372,(R (R Z5091 u84 84) u102 102)⟩,⟨⟨(R u65 Z430 65),Z7405,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u116 Z1850 116),Z3750,Z5257⟩,⟨(R u65 Z845 65),(R (R Z2480 u46 46) u64 64),(R Z4200 u93 93),(R (R Z5514 u93 93) u112 112)⟩,⟨(R (R Z1126 u94 94) u118 118),(R u120 Z2914 120),Z4676,(R (R Z5737 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6942 u108 108),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1598,Z3458,(R (R Z5119 u84 84) u109 109)⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z7496,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,(R u7 Z1984 7),Z3830,Z5301⟩,⟨Z897,Z2632,(R Z4328 u102 102),(R (R Z5565 u93 93) u109 109)⟩,⟨(R u71 Z1169 71),Z3018,(R (R Z4763 u12 12) u84 84),(R Z5842 u112 112)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z7174,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1656 u94 94) u128 128),Z3566,(R (R Z5167 u84 84) u109 109)⟩,⟨⟨(R u7 Z714 7),(R Z7530 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2023 71),Z3877,Z5437⟩,⟨(R Z968 u84 84),(R u120 (R u116 Z2709 116) 120),(R Z4399 u93 93),(R (R Z5625 u109 109) u112 112)⟩,⟨(R Z1229 u84 84),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4825 u12 12) u93 93),(R Z6783 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z6829 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1378,Z3319,(R Z5058 u84 84)⟩,⟨⟨(R u71 Z361 71),(R Z7322 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u107 Z1796 107),Z3645,(R (R Z5228 u93 93) u112 112)⟩,⟨⟨(R u14 Z774 14),(R Z7688 u28 28),(R u14 Z774 14),(R u14 Z774 14)⟩,Z2404,(R (R Z4135 u84 84) u93 93),(R Z5488 u112 112)⟩,⟨Z1082,(R u120 (R u117 Z2852 117) 120),(R Z4551 u102 102),(R Z5691 u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),(R Z6922 u28 28),(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,(R Z1472 u30 30),Z3384,(R Z5097 u84 84)⟩,⟨⟨Z522,(R Z7413 u28 28),Z522,Z522⟩,(R u98 Z1857 98),Z3763,(R Z5263 u102 102)⟩,⟨(R u65 Z853 65),(R u121 Z2542 121),(R Z4212 u102 102),(R (R Z5521 u93 93) u102 102)⟩,⟨(R u7 Z1132 7),(R u57 Z2939 57),Z4703,(R Z5745 u102 102)⟩⟩,⟨⟨⟨Z247,Z6950,Z247,Z247⟩,(R Z1603 u93 93),Z3509,(R (R Z5130 u84 84) u109 109)⟩,⟨⟨(R u14 Z609 14),Z7503,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u7 Z1993 7),Z3859,Z5312⟩,⟨(R Z913 u84 84),(R u116 Z2642 116),Z4348,(R Z5575 u93 93)⟩,⟨Z1182,(R u57 Z3029 57),(R (R Z4776 u12 12) u109 109),Z5862⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z7205 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u1 Z1674 1),Z3574,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨(R u7 Z722 7),Z7567,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z2053 u56 56),Z3882,(R Z5446 u109 109)⟩,⟨Z976,(R u117 Z2761 117),(R Z4415 u93 93),(R Z5632 u112 112)⟩,⟨(R u57 Z1248 57),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R Z4838 u12 12) u102 102),Z6788⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14778 ok14778)
