import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s34220 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117657073008692) (lf 7231844337501482516506) (lf 90117)) (node (lf 55528894341157) (lf 85769021243420) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388872717) (lf 918834385582129206) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 134700107169812) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 954848888546885656) (lf 972888582535184458) (lf 1155085)) (node (lf 3154468903) (lf 112156226453544) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 9150503900445091135552) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 137999850012710) (lf 3326221) (lf 3326221))) (node (node (lf 46732801187861) (lf 1080969471201902616) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 8486340038001930223660) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 117661971955796) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227975) (lf 630578719991365640) (lf 3227975) (lf 3227975))) (node (node (lf 121506572181645) (lf 9150359765465805717532) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530505150531) (lf 918839882200645684) (lf 55530505150531) (lf 55530505150531)) (node (lf 16577847527) (lf 1130491476527284232) (lf 16577847527) (lf 16577847527)) (node (lf 3342703) (lf 828750301761896460) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335435) (lf 102263910383674) (lf 7231862355198526914592) (lf 1335435)) (node (lf 56628540153895) (lf 10469851164) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062970472097415308) (lf 8412724203990356328502) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147447) (lf 1130525562596212762) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 327704) (lf 647185) (lf 647185)) (node (lf 12953444525) (lf 1026938369496236072) (lf 12953444525) (lf 12953444525)) (node (lf 16577667287) (lf 1026926274868363328) (lf 16577667287) (lf 16577667287)) (node (lf 3277083) (lf 138001461477438) (lf 3277083) (lf 3277083))) (node (node (lf 12215107730) (lf 116555346771992) (lf 12215107730) (lf 12215107730)) (node (lf 532533) (lf 8412670155297269645356) (lf 532533) (lf 532533)) (node (lf 53332690018337) (lf 131955623329876) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293521) (lf 7305631303900850290696) (lf 3293521) (lf 3293521))) (node (node (lf 14966595743) (lf 6863008536317934354460) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1080976068271767604) (lf 125908377247941) (lf 125908377247941)) (node (lf 2040049) (lf 1103500665089097736) (lf 2040049) (lf 2040049)) (node (lf 3539321) (lf 101164465651724) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630814725) (lf 13691347020) (lf 7969903254934091546656) (lf 4630814725)) (node (lf 162730472685604) (lf 112155286732840) (lf 162730472685604) (lf 162730472685604)) (node (lf 16040714439) (lf 8412580091001303466042) (lf 16040714439) (lf 16040714439)) (node (lf 16712130777) (lf 134700912476192) (lf 16712130777) (lf 16712130777))) (node (node (lf 927837191354318986) (lf 116553870114840) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959873587) (lf 15435874344) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987498068) (lf 126456722931776) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3457321) (lf 1103490773108179006) (lf 3457321) (lf 3457321))) (node (node (lf 50031738724379) (lf 1080987063388209176) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 1026915280154820652) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 15301640282) (lf 7181475939) (lf 7181475939)) (node (lf 3359067) (lf 7453367386077380771848) (lf 3359067) (lf 3359067))) (node (node (lf 87046201075363972919787536) (lf 9150422815860589019164) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15503909063) (lf 1117010363385823284) (lf 15503909063) (lf 15503909063)) (node (lf 62129856929839) (lf 134702523580428) (lf 62129856929839) (lf 62129856929839)) (node (lf 196619) (lf 720657309608706068) (lf 196619) (lf 196619)))) (node (node (node (lf 22541129293829) (lf 125351439925259) (lf 999900283486847014) (lf 22541129293829)) (node (lf 1417261) (lf 918836583665713192) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 963872581952913466) (lf 14430150867) (lf 14430150867)) (node (lf 3260675) (lf 137999715794980) (lf 3260675) (lf 3260675))) (node (node (lf 1220755) (lf 1026920777309929496) (lf 1220755) (lf 1220755)) (node (lf 1396180759362289702) (lf 1080958476085526572) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52232909840411) (lf 8412724216084984234060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277117) (lf 1130534361642156102) (lf 3277117) (lf 3277117))) (node (node (lf 18143888236557) (lf 963856087935942684) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 1035927976698888244) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542244) (lf 136354475212896) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424613) (lf 7305577262904345001996) (lf 3424613) (lf 3424613))) (node (node (lf 11208532131) (lf 7896161312436369653788) (lf 11208532131) (lf 11208532131)) (node (lf 58829979607107) (lf 131948912394292) (lf 58829979607107) (lf 58829979607107)) (node (lf 24696987728) (lf 1130534357749841932) (lf 24696987728) (lf 24696987728)) (node (lf 125351036780555) (lf 8191102047635353419796) (lf 125351036780555) (lf 125351036780555))))) (node (node (node (node (lf 155655) (lf 425991) (lf 7231862351899992031258) (lf 155655)) (node (lf 88255274414894044026257412) (lf 8486511165991677591580) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1495239061920055308) (lf 918834386655871030) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056403) (lf 1130534358286712852) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 1026906483658555416) (lf 1071978769453793374) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 112157300195368) (lf 7449468967) (lf 7449468967)) (node (lf 9002984002601856041108) (lf 8412670166292385923136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 1130534359494672422) (lf 3260687) (lf 3260687))) (node (node (lf 117108525670547) (lf 963882476215304216) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 102266124582956) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 8486511196778003169364) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162443) (lf 6051198663690790535176) (lf 3162443) (lf 3162443))) (node (node (lf 990878240020267148) (lf 864776894657495068) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 1008911876090232884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16577781927) (lf 1130494775062216712) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 720652911562194956) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 105559156588555) (lf 828753601639006240) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 837764092583575592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6376005711) (lf 9150593966940080570422) (lf 6376005711) (lf 6376005711)) (node (lf 16712130791) (lf 1103473178908606496) (lf 16712130791) (lf 16712130791))) (node (node (lf 647215) (lf 954857684640038936) (lf 647215) (lf 647215)) (node (lf 16174817453) (lf 14362001448) (lf 16174817453) (lf 16174817453)) (node (lf 9076798002144061571270) (lf 12885639232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211553) (lf 134703731900490) (lf 3211553) (lf 3211553))) (node (node (lf 117659959279762) (lf 117653784674328) (lf 117659959279762) (lf 117659959279762)) (node (lf 434205) (lf 116559775957036) (lf 434205) (lf 434205)) (node (lf 1585320401457315872) (lf 1008923971389489238) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424597) (lf 7305649318299359805448) (lf 3424597) (lf 3424597))) (node (node (lf 1564831) (lf 819740900128636956) (lf 1564831) (lf 1564831)) (node (lf 8412670172895966150788) (lf 116554273030196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098538) (lf 1130534357481406472) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3383707) (lf 6051225691885624573972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 116555346771979) (lf 999900283352629284) (lf 13221568645)) (node (lf 58827831877675) (lf 125351036878888) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192721) (lf 9150449853951027707962) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056379) (lf 1130525562998865952) (lf 2056379) (lf 2056379))) (node (node (lf 5435957261) (lf 125351036878872) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 16643981352) (lf 12282388627) (lf 12282388627)) (node (lf 12691900407449987481624) (lf 131954281152576) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 3244331) (lf 138001460625470) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 15301640216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299262110) (lf 126455380754476) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024067) (lf 16107044954) (lf 6913024067) (lf 6913024067)) (node (lf 3490139) (lf 7969903241739952013320) (lf 3490139) (lf 3490139))) (node (node (lf 106113677893777) (lf 8265006121918684200988) (lf 106113677893777) (lf 106113677893777)) (node (lf 13356277897) (lf 737332) (lf 13356277897) (lf 13356277897)) (node (lf 110620845065368920025317422) (lf 1103489670241091596) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 954848892238331932) (lf 7231862348601457147924) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 9740061023700435124228) (lf 15435874315) (lf 7969885243834116915238) (lf 9740061023700435124228)) (node (lf 11611234469) (lf 918839882200645672) (lf 11611234469) (lf 11611234469)) (node (lf 14430134419) (lf 12482986042) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 1103512761596231716) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 12214255640) (lf 1269907) (lf 1269907)) (node (lf 12416639143) (lf 7527091331768779194412) (lf 12416639143) (lf 12416639143)) (node (lf 1558297154224209946) (lf 125358016593996) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277119) (lf 138003608223824) (lf 3277119) (lf 3277119))) (node (node (lf 2214830101) (lf 1080949679992406044) (lf 2214830101) (lf 2214830101)) (node (lf 13356277955) (lf 864793387331960884) (lf 13356277955) (lf 13356277955)) (node (lf 15906676901) (lf 131956697071716) (lf 15906676901) (lf 15906676901)) (node (lf 3359079) (lf 8191020978444014092300) (lf 3359079) (lf 3359079))) (node (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 16107044916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 1103472078591655956) (lf 974931) (lf 974931)) (node (lf 94567328546860) (lf 972878684514615316) (lf 94567328546860) (lf 94567328546860))))) (node (node (node (node (lf 548883) (lf 12214255627) (lf 828753601236353050) (lf 548883)) (node (lf 125355869642914) (lf 123155772080156) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871693) (lf 8412670160794827784246) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 1130496975293464602) (lf 1728691) (lf 1728691))) (node (node (lf 112710479093893) (lf 1116978477548142616) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564847) (lf 116554273030184) (lf 1564847) (lf 1564847)) (node (lf 52232775721031) (lf 9150539929242110165056) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 1130511270018580522) (lf 3227925) (lf 3227925))) (node (node (lf 116558702747794) (lf 112157300195352) (lf 116558702747794) (lf 116558702747794)) (node (lf 1126004372998078618) (lf 8265006130714777223212) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162911) (lf 8855464092651374805076) (lf 123710025162911) (lf 123710025162911)) (node (lf 3342667) (lf 8191020976244990836744) (lf 3342667) (lf 3342667))) (node (node (lf 4228128799) (lf 85767947190300) (lf 4228128799) (lf 4228128799)) (node (lf 15369543875) (lf 1080969471201902644) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 1103486371437723656) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506547) (lf 7453223273088327909388) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 105560230330379) (lf 8191102054232423186464) (lf 1409359877)) (node (lf 127005338427555) (lf 1026915279751708712) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731147) (lf 8855473083357955145782) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 138001058627616) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 1035922479140667416) (lf 1433745) (lf 1433745)) (node (lf 131954281660588) (lf 1035951066443415592) (lf 131954281660588) (lf 131954281660588)) (node (lf 48934106603545) (lf 9150593972437638709312) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178789) (lf 134704671424600) (lf 3178789) (lf 3178789))) (node (node (lf 48930482233353) (lf 117654858416152) (lf 48930482233353) (lf 48930482233353)) (node (lf 35738356244535) (lf 9150548925446248644652) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890961569) (lf 1035945569153761366) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359063) (lf 828753600028393480) (lf 3359063) (lf 3359063))) (node (node (lf 53328528793625) (lf 819740901202378780) (lf 53328528793625) (lf 53328528793625)) (node (lf 12027664488512300269574) (lf 116555346772020) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177901) (lf 1103469879031496716) (lf 16175177901) (lf 16175177901)) (node (lf 9328558104) (lf 7305604288900155785236) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 11074183301) (lf 125351037190155) (lf 8781623046772594769956) (lf 11074183301)) (node (lf 90068884532267569981440010) (lf 426024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 918836585679126586) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 134702523777060) (lf 2007261) (lf 2007261))) (node (node (lf 9731940489) (lf 136347495333912) (lf 9731940489) (lf 9731940489)) (node (lf 3557187605) (lf 918828887084269612) (lf 3557187605) (lf 3557187605)) (node (lf 15101272279) (lf 8486457149184428113996) (lf 15101272279) (lf 15101272279)) (node (lf 3391797) (lf 1130534361105285182) (lf 3391797) (lf 3391797))) (node (node (lf 102814874558611) (lf 868376) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362592289) (lf 136350985551916) (lf 4362592289) (lf 4362592289)) (node (lf 15504023779) (lf 9150612004428334268512) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 5682263784414951669772) (lf 3318163) (lf 3318163))) (node (node (lf 1008894837821505680) (lf 8855301932278463594524) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1777861) (lf 1117015860944044084) (lf 1777861) (lf 1777861)) (node (lf 131957436235950) (lf 1103492968776024076) (lf 131957436235950) (lf 131957436235950)) (node (lf 85769020735499) (lf 8191093040436098662420) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 106507) (lf 16107044875) (lf 8781623047872106397734) (lf 106507)) (node (lf 130303739125925) (lf 1008911876090232872) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933972254741) (lf 8855473085556978401338) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 138001058676774) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 12482723864) (lf 1220629) (lf 1220629)) (node (lf 16577388711) (lf 8412535047308448284716) (lf 16577388711) (lf 16577388711)) (node (lf 15101304989) (lf 13691076684) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 1130534363252768862) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 7084324429206577840156) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 102260621656116) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 16107044970) (lf 56631493189671) (lf 56631493189671)) (node (lf 3359083) (lf 828747003226963980) (lf 3359083) (lf 3359083))) (node (node (lf 15235113123) (lf 116558702215196) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 7896071254737473241142) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 134702523645972) (lf 679987) (lf 679987)) (node (lf 94565113888779) (lf 7969885233938512265236) (lf 94565113888779) (lf 94565113888779))))) (node (node (node (node (lf 1204357) (lf 102263910252602) (lf 8191210137324945391642) (lf 1204357)) (node (lf 125355869642884) (lf 1035913683316555804) (lf 125355869642884) (lf 125355869642884)) (node (lf 990904631520952460) (lf 116560447045686) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 1130511268944838682) (lf 2007253) (lf 2007253))) (node (node (lf 7526974222789667537028) (lf 105557411561496) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 116555346772008) (lf 16040452267) (lf 16040452267)) (node (lf 14564384979) (lf 8486466149786613104704) (lf 14564384979) (lf 14564384979)) (node (lf 3522841) (lf 1130522265135022122) (lf 3522841) (lf 3522841))) (node (node (lf 12282224787) (lf 116554273030168) (lf 12282224787) (lf 12282224787)) (node (lf 532539) (lf 9150449846254446313516) (lf 532539) (lf 532539)) (node (lf 123160269275294) (lf 126458065109076) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490125) (lf 6051252706886319079432) (lf 3490125) (lf 3490125))) (node (node (lf 6375858207) (lf 85769020932124) (lf 6375858207) (lf 6375858207)) (node (lf 15369609413) (lf 963882476215304244) (lf 15369609413) (lf 15369609413)) (node (lf 1974503) (lf 1130512367248523272) (lf 1974503) (lf 1974503)) (node (lf 3424633) (lf 7969741114352389636108) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 112156226453515) (lf 101165807829024) (lf 2483134469)) (node (lf 126456052375714) (lf 1116987273641295912) (lf 126456052375714) (lf 126456052375714)) (node (lf 13893198023) (lf 131953610063926) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 1130511269347491872) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695883) (lf 100059182432280) (lf 1695883) (lf 1695883)) (node (lf 131954281644176) (lf 1035953265466703912) (lf 131954281644176) (lf 131954281644176)) (node (lf 66526963769429) (lf 8855464081656258527296) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211559) (lf 134706147819630) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 737304) (lf 1269787) (lf 1269787)) (node (lf 11732417495893667069982) (lf 8412724198492798189612) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709958062240) (lf 136353804124246) (lf 123709958062240) (lf 123709958062240)) (node (lf 3178841) (lf 7969741112153366380552) (lf 3178841) (lf 3178841))) (node (node (lf 53328528744465) (lf 837755298638151708) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217821735768159698950) (lf 1008923970718318644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080994217999302828) (lf 1103473177566429196) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 116557561364504) (lf 6125039689778361270292) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 73735) (lf 1138778) (lf 891813892429758502) (lf 73735)) (node (lf 783720904639398026) (lf 1008906378532012072) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 116560715481146) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 1103490771363348516) (lf 3187075) (lf 3187075))) (node (node (lf 1187977) (lf 954863182198259736) (lf 1187977) (lf 1187977)) (node (lf 34638307680295) (lf 1008900880973856812) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 117661435084876) (lf 136904298930389) (lf 136904298930389)) (node (lf 3359031) (lf 1130534361507938372) (lf 3359031) (lf 3359031))) (node (node (lf 837755303000948874) (lf 85765396955164) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12953575585) (lf 954863182198259764) (lf 12953575585) (lf 12953575585)) (node (lf 15504007331) (lf 126458870415456) (lf 15504007331) (lf 15504007331)) (node (lf 3490145) (lf 6272559594774731063308) (lf 3490145) (lf 3490145))) (node (node (lf 1335331) (lf 8412634117704157593628) (lf 1335331) (lf 1335331)) (node (lf 118760544960648) (lf 1117018059967332404) (lf 118760544960648) (lf 118760544960648)) (node (lf 131407076245678) (lf 1103500665357533196) (lf 131407076245678) (lf 131407076245678)) (node (lf 105557411561479) (lf 7231871355800711905300) (lf 105557411561479) (lf 105557411561479)))) (node (node (node (lf 1155211) (lf 85765396856856) (lf 1071964475802632260) (lf 1155211)) (node (lf 15906218125) (lf 1080969471201902632) (lf 15906218125) (lf 15906218125)) (node (lf 1531272257522401300) (lf 131953878499386) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3178765) (lf 1103490771497566246) (lf 3178765) (lf 3178765))) (node (node (lf 29139004497941) (lf 1008911876090232856) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261814) (lf 7084387488397454164012) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 8265105231896812109908) (lf 1826911) (lf 1826911)) (node (lf 3260741) (lf 6051162634893771505672) (lf 3260741) (lf 3260741))) (node (node (lf 121506572230797) (lf 8412490002516081475612) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 102261695397940) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 1103463281693196296) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506539) (lf 693631313797922828) (lf 3506539) (lf 3506539))) (node (node (lf 55528894275619) (lf 963856089278496796) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 864791191127326774) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 1103489670777962516) (lf 2007267) (lf 2007267)) (node (lf 102263909990452) (lf 8191327227616722354196) (lf 102263909990452) (lf 102263909990452)))))) (node (node (node (node (node (lf 155653) (lf 6040223755) (lf 7305631313796454940698) (lf 155653)) (node (lf 55528894275589) (lf 1080949679992815644) (lf 55528894275589) (lf 55528894275589)) (node (lf 1495239061920104516) (lf 8265060179407863906358) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2023635) (lf 137998642053140) (lf 2023635) (lf 2023635))) (node (node (lf 42334217805837) (lf 963856087935844376) (lf 1071967774337515594) (lf 42334217805837)) (node (lf 4228243499) (lf 1008918473160097832) (lf 4228243499) (lf 4228243499)) (node (lf 121510330671253) (lf 112163071557696) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 1103500667102363686) (lf 3162383) (lf 3162383))) (node (node (lf 46732801122309) (lf 1116998268757737496) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228341803) (lf 837764095804915756) (lf 4228341803) (lf 4228341803)) (node (lf 52232909938767) (lf 1117009263874228308) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260743) (lf 7969624018563054534664) (lf 3260743) (lf 3260743))) (node (node (lf 720662262378037388) (lf 94568469331996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021443) (lf 954868679756480564) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911047) (lf 1103472077786349576) (lf 16040911047) (lf 16040911047)) (node (lf 3408241) (lf 7231844329804901122060) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597579) (lf 12482723851) (lf 7453223284083444187168) (lf 1597579)) (node (lf 56628540203047) (lf 131951865233436) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 8486511180285328752694) (lf 1695823) (lf 1695823)) (node (lf 7986798679) (lf 1130534358689366042) (lf 7986798679) (lf 7986798679))) (node (node (lf 385035) (lf 94561490010136) (lf 385035) (lf 385035)) (node (lf 16174669997) (lf 1035945568885194792) (lf 16174669997) (lf 16174669997)) (node (lf 122609976631495) (lf 105560230543424) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293467) (lf 134703329247300) (lf 3293467) (lf 3293467))) (node (node (lf 14362591378) (lf 1080980466318344216) (lf 14362591378) (lf 14362591378)) (node (lf 532525) (lf 954857686116761644) (lf 532525) (lf 532525)) (node (lf 53332689952801) (lf 136353669906516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3342673) (lf 7453205256490795139080) (lf 3342673) (lf 3342673))) (node (node (lf 1302683) (lf 7527091322972686172188) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 1117004865827602484) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355549855972) (lf 1130522262853320712) (lf 136355549855972) (lf 136355549855972)) (node (lf 3187075) (lf 972878683977744396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 963886874261880843) (lf 972865486348484640) (lf 9463472261)) (node (lf 162730472685576) (lf 116553870114856) (lf 162730472685576) (lf 162730472685576)) (node (lf 16040845519) (lf 8486367067296275890234) (lf 16040845519) (lf 16040845519)) (node (lf 16712130745) (lf 137999447359520) (lf 16712130745) (lf 16712130745))) (node (node (lf 1187857) (lf 117653515960344) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 136347495776296) (lf 3691405347) (lf 3691405347)) (node (lf 12691792317210438565912) (lf 1116998268758081600) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3522857) (lf 1130512370872401982) (lf 3522857) (lf 3522857))) (node (node (lf 50031738740763) (lf 1117015860944044056) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309471) (lf 8855464070661142249516) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 126450951569498) (lf 6778806339) (lf 6778806339)) (node (lf 3391835) (lf 882780299124572168) (lf 3391835) (lf 3391835))) (node (node (lf 106113677910173) (lf 102265050841116) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035945575865442498) (lf 14362001460) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129856897071) (lf 138001058463756) (lf 62129856897071) (lf 62129856897071)) (node (lf 774704907143184412) (lf 7969714097152671875092) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 22541666230281) (lf 1080989262411497483) (lf 1071957877524906022) (lf 22541666230281)) (node (lf 3020251173) (lf 954865381221548072) (lf 3020251173) (lf 3020251173)) (node (lf 14295916739) (lf 117660227125306) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 1103500666968145956) (lf 3318163) (lf 3318163))) (node (node (lf 10403094675) (lf 1035927976698888216) (lf 10403094675) (lf 10403094675)) (node (lf 12416639155) (lf 1116987273641361452) (lf 12416639155) (lf 12416639155)) (node (lf 50033349713947) (lf 8486511192379956658252) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309885) (lf 138002265931850) (lf 3309885) (lf 3309885))) (node (node (lf 15944730714125) (lf 1008892084880736284) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033730115) (lf 100062672109620) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 8855473108646722584676) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 7453151215494289850380) (lf 3457381) (lf 3457381))) (node (node (lf 11476967587) (lf 954848888949997596) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 136347495776308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974511) (lf 1130488178797658132) (lf 1974511) (lf 1974511)) (node (lf 126453166161960) (lf 882806691967041556) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 155659) (lf 425995) (lf 7453223280784909303834) (lf 155659)) (node (lf 125905692565667) (lf 1008892085552283676) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793849541) (lf 8855355989767643299894) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056371) (lf 1130491477735243802) (lf 2056371) (lf 2056371))) (node (node (lf 95118293082253) (lf 1035913683047514136) (lf 972885277557784644) (lf 95118293082253)) (node (lf 7449600047) (lf 1117004865827602472) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 8486457142587358347328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 134702523826218) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670533) (lf 1008918473160097816) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015911276699) (lf 7822284272944942678060) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393488019486) (lf 8855446078252865290324) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195211) (lf 6124985639985762959368) (lf 3195211) (lf 3195211))) (node (node (lf 990879889489035404) (lf 918820090991247388) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11953940561512599404548) (lf 1026926274868150324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 1130496974085505032) (lf 15503777959) (lf 15503777959)) (node (lf 3359091) (lf 7969714092754625363980) (lf 3359091) (lf 3359091)))) (node (node (node (lf 873787397950750852) (lf 1008911876090232843) (lf 7231871362397781671968) (lf 873787397950750852)) (node (lf 88859811120685952419553286) (lf 864785690750451752) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449747535) (lf 123157516910646) (lf 7449747535) (lf 7449747535)) (node (lf 16712130775) (lf 1130494776672829472) (lf 16712130775) (lf 16712130775))) (node (node (lf 81605370723245044590002182) (lf 963864884028997656) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174653585) (lf 123151745499176) (lf 16174653585) (lf 16174653585)) (node (lf 1777753) (lf 8412724209487914467392) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 138002266783818) (lf 3244321) (lf 3244321))) (node (node (lf 18143619751945) (lf 1008923970718318616) (lf 18143619751945) (lf 18143619751945)) (node (lf 368669) (lf 8265105209906579554348) (lf 368669) (lf 368669)) (node (lf 1585320401054597152) (lf 9150593984532266614870) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473749) (lf 7453223270889304653832) (lf 3473749) (lf 3473749))) (node (node (lf 1826975) (lf 8264961085922410414108) (lf 1826975) (lf 1826975)) (node (lf 1630279) (lf 1008922871206674484) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 1103463281961631756) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 85763786211339) (lf 6125012668180596998164) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 10000375941) (lf 14227767303) (lf 7969876235535350530084) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 126450682724392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502292496) (lf 105565599039546) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056429) (lf 1130534359092019232) (lf 2056429) (lf 2056429))) (node (node (lf 2214731785) (lf 126450682724376) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 819749693805723692) (lf 12550824099) (lf 12550824099)) (node (lf 123709622509781) (lf 136352327729216) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309867) (lf 1103500668712976446) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897477251082) (lf 126450951569432) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144030826654) (lf 1116987273641803820) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024035) (lf 16643981402) (lf 6913024035) (lf 6913024035)) (node (lf 3162463) (lf 972852292208951304) (lf 3162463) (lf 3162463))) (node (node (lf 123705863938193) (lf 8412580074508629049372) (lf 123705863938193) (lf 123705863938193)) (node (lf 1777863) (lf 1026943867054456884) (lf 1777863) (lf 1777863)) (node (lf 13503521126143398363182) (lf 1130511268005314572) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 85767946993675) (lf 7305649324896429572116) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 9740061028098951421958) (lf 131948912394251) (lf 7969903258232626429990) (lf 9740061028098951421958)) (node (lf 11611234445) (lf 954868679756480552) (lf 11611234445) (lf 11611234445)) (node (lf 963886882651390098) (lf 123157785346106) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3547567) (lf 1130534359360454692) (lf 3547567) (lf 3547567))) (node (node (lf 1466515) (lf 954865381221548056) (lf 1466515) (lf 1466515)) (node (lf 12819292339) (lf 7822239236948668891180) (lf 12819292339) (lf 12819292339)) (node (lf 1558295504352788506) (lf 1035940071595622476) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309887) (lf 138004682096720) (lf 3309887) (lf 3309887))) (node (node (lf 2214830093) (lf 10469310492) (lf 2214830093) (lf 2214830093)) (node (lf 13624713411) (lf 918836583665713204) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 136354743648356) (lf 15369543845) (lf 15369543845)) (node (lf 3408231) (lf 8781316788803793485836) (lf 3408231) (lf 3408231))) (node (node (lf 12013854883) (lf 954848890023739420) (lf 12013854883) (lf 12013854883)) (node (lf 113813212455107) (lf 16643981364) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 1130493676355878932) (lf 974899) (lf 974899)) (node (lf 837764098019508268) (lf 999900282278887444) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 548899) (lf 918836587893719098) (lf 7231871359099246788634) (lf 548899)) (node (lf 1026915284114751620) (lf 8486529180390187106332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793800333) (lf 8486457137089800208438) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 134702523695130) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552835717) (lf 10469212184) (lf 112711552835717) (lf 112711552835717)) (node (lf 1958063) (lf 1008922871206674472) (lf 1958063) (lf 1958063)) (node (lf 103367511432038939215151174) (lf 116561118134336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 1130512369530224682) (lf 3277077) (lf 3277077))) (node (node (lf 116558232961156) (lf 1117004865827602456) (lf 116558232961156) (lf 116558232961156)) (node (lf 1126004372998013082) (lf 8412580083304722071596) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160269340878) (lf 9150611997831264501844) (lf 123160269340878) (lf 123160269340878)) (node (lf 3391821) (lf 5903651732698609958920) (lf 3391821) (lf 3391821))) (node (node (lf 6375612447) (lf 1008892084880834588) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289283) (lf 1116998268757737524) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 1130507969201946632) (lf 131407143297191) (lf 131407143297191)) (node (lf 3252619) (lf 738667310071709708) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 882806692772347936) (lf 2483101701)) (node (lf 127005875298467) (lf 1035922479140667432) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 126456051843126) (lf 6375989319) (lf 6375989319)) (node (lf 16577650871) (lf 1103486373048336416) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695889) (lf 1080958476085461016) (lf 1695889) (lf 1695889)) (node (lf 131953073684624) (lf 123152416636968) (lf 131953073684624) (lf 131953073684624)) (node (lf 66526963769431) (lf 123158187999296) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260709) (lf 138003206307928) (lf 3260709) (lf 3260709))) (node (node (lf 1261056276323049492) (lf 1080981565829988376) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 35738356211743) (lf 117659287601196) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709958095064) (lf 126458199326806) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408215) (lf 7305658325498614562824) (lf 3408215) (lf 3408215))) (node (node (lf 35736342732825) (lf 8855256896282189807644) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027736546106338197510) (lf 1080980466318344244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676941) (lf 1130491476795719692) (lf 15906676941) (lf 15906676941)) (node (lf 102258473893899) (lf 693635711844433940) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 13221666949) (lf 7114276875) (lf 828755801064947750) (lf 13221666949)) (node (lf 102815948431523) (lf 864791188308672552) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839167571) (lf 112162668904506) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 138001058660388) (lf 1941725) (lf 1941725))) (node (node (lf 10805715085) (lf 426008) (lf 10805715085) (lf 10805715085)) (node (lf 3557072917) (lf 954857684640104492) (lf 3557072917) (lf 3557072917)) (node (lf 136904298930391) (lf 954875278302806092) (lf 136904298930391) (lf 136904298930391)) (node (lf 3473717) (lf 1130512371275055172) (lf 3473717) (lf 3473717))) (node (node (lf 6862900449933387776138) (lf 16107044888) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 837769590141796404) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789635) (lf 125359358771296) (lf 15369789635) (lf 15369789635)) (node (lf 3375457) (lf 5903624713299868942348) (lf 3375457) (lf 3375457))) (node (node (lf 1008911880453079196) (lf 9150449837458353291292) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 14564237449) (lf 15033172020) (lf 14564237449) (lf 14564237449)) (node (lf 1080995317645164718) (lf 1130514566540247052) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 85771235967004) (lf 8781388850795878055956) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 221195) (lf 16643981323) (lf 909834889216999492) (lf 221195)) (node (lf 130303739125901) (lf 1026926274868150312) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522516036) (lf 126456320278586) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260681) (lf 1103486373450989606) (lf 3260681) (lf 3260681))) (node (node (lf 29138736029715) (lf 954868679756480536) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 8486322023603420708908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 131955086458956) (lf 14832804045) (lf 14832804045)) (node (lf 3178821) (lf 5460866824533992112136) (lf 3178821) (lf 3178821))) (node (node (lf 121506840682651) (lf 7822194192156302082076) (lf 121506840682651) (lf 121506840682651)) (node (lf 14161600707) (lf 1008908577555300404) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780423) (lf 16643981418) (lf 65428391780423) (lf 65428391780423)) (node (lf 3391851) (lf 7231817308207136849932) (lf 3391851) (lf 3391851))) (node (node (lf 8338730055520019054755) (lf 963856088204754972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532298) (lf 8265006136212335362102) (lf 113263389532298) (lf 113263389532298)) (node (lf 1666396739890462770) (lf 138001058529300) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1080958476085461003) (lf 909808493958610964) (lf 1080958476085461003) (lf 1080958476085461003))))) (node (node (node (node (lf 1335429) (lf 1026922976333217803) (lf 6125057710773940551712) (lf 1335429)) (node (lf 1368103) (lf 8855473069064303984668) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 117659958689846) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 1130512368456482842) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 116553870016536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 1117009263874179112) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 963875880487796800) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 1130525563669954602) (lf 3162395) (lf 3162395))) (node (node (lf 14429708435) (lf 1008922871206674456) (lf 14429708435) (lf 14429708435)) (node (lf 483381) (lf 105564659515436) (lf 483381) (lf 483381)) (node (lf 122609909481630) (lf 1080980466318524500) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178833) (lf 6125039683181291503624) (lf 3178833) (lf 3178833))) (node (node (lf 10805829787) (lf 1080949679992504348) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 1008918473160097844) (lf 15369674949) (lf 15369674949)) (node (lf 2040039) (lf 1130514566271811592) (lf 2040039) (lf 2040039)) (node (lf 3449251) (lf 7453250294686092181516) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 1026932871938015243) (lf 972878685319921696) (lf 4630618117)) (node (lf 126456052433063) (lf 11543085096) (lf 126456052433063) (lf 126456052433063)) (node (lf 14966972619) (lf 136351656640566) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 1103490771094913056) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433759) (lf 102258474123288) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 1117018059967332392) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 9150611986836148224064) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227943) (lf 138004682702958) (lf 3227943) (lf 3227943))) (node (node (lf 32437673631771) (lf 1026943867054456856) (lf 32437673631771) (lf 32437673631771)) (node (lf 11732412989545260630046) (lf 9150593961442522431532) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709823844512) (lf 1035951066443415642) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211609) (lf 7969759126551875895304) (lf 3211609) (lf 3211609))) (node (node (lf 53330676293657) (lf 8486340029205837201436) (lf 53330676293657) (lf 53330676293657)) (node (lf 13893165251) (lf 1026938369496236084) (lf 13893165251) (lf 13893165251)) (node (lf 1957999) (lf 1130494775330652172) (lf 1957999) (lf 1957999)) (node (lf 6039994379) (lf 828750302298767380) (lf 6039994379) (lf 6039994379)))) (node (node (node (lf 319495) (lf 1026943867054456843) (lf 909828290939273254) (lf 319495)) (node (lf 837765199746654346) (lf 1035927976698888232) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5839151171) (lf 963872580879171642) (lf 5839151171) (lf 5839151171)) (node (lf 3195139) (lf 1130512369127571492) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 963870381587218456) (lf 1319057) (lf 1319057)) (node (lf 65425170161703) (lf 1026915279751774252) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 1035940071327088716) (lf 16711885013) (lf 16711885013)) (node (lf 3408183) (lf 1130514570432561222) (lf 3408183) (lf 3408183))) (node (node (lf 837756402512576650) (lf 837755296490520604) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953526433) (lf 100061598367796) (lf 12953526433) (lf 12953526433)) (node (lf 1035953273856082082) (lf 1080987063388291168) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3514795) (lf 828743704692031500) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 8486421093999130017820) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 15301640244) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1103503963892465676) (lf 1974385) (lf 1974385)) (node (lf 105557411561483) (lf 7305658332095684329492) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 1269899) (lf 819740897712504856) (lf 999907981276201030) (lf 1269899)) (node (lf 130303739076749) (lf 12885426216) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530389) (lf 136351925076026) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 1130512369261789222) (lf 3195149) (lf 3195149))) (node (node (lf 46731190542357) (lf 1026926274868150296) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513974) (lf 7527109346167288709164) (lf 16644513974) (lf 16644513974)) (node (lf 53332690034775) (lf 8412679184486756958292) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342661) (lf 6124949611188743929864) (lf 3342661) (lf 3342661))) (node (node (lf 88521223348365) (lf 8486276978811053899804) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 1080966172666970164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911075) (lf 1130484879457419272) (lf 16040911075) (lf 16040911075)) (node (lf 3211631) (lf 7969687071156861091852) (lf 3211631) (lf 3211631))) (node (node (lf 29140078370853) (lf 9150548916650155622428) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388921925) (lf 8855301946572114755638) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 1130511268542185492) (lf 2007251) (lf 2007251)) (node (lf 105557411659783) (lf 6051252716781923729434) (lf 105557411659783) (lf 105557411659783)))))) (node (node (node (node (node (lf 286725) (lf 125351036878859) (lf 720660608143589402) (lf 286725)) (node (lf 88253503491431971867082756) (lf 10469720092) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1495239061920104460) (lf 8412634131997808754742) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023603) (lf 1103500665894404116) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 85767946993688) (lf 118759604551760) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1026932871938015272) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406084) (lf 7896161332227578953792) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 1103503965637296166) (lf 3211535) (lf 3211535))) (node (node (lf 83417800140907063963435012) (lf 12885426200) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228341787) (lf 8855274919476792344620) (lf 4228341787) (lf 4228341787)) (node (lf 12913153249393756520526) (lf 14227816532) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3293511) (lf 5682263782215928414216) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489084564) (lf 819740897712701468) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042086981) (lf 963875879145439284) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911015) (lf 1130493675550572552) (lf 16040911015) (lf 16040911015)) (node (lf 3441009) (lf 7305631306099873546252) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1335443) (lf 12483387450) (lf 738678305187987488) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 136349911810076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 1008906379203444790) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 1103472079396962336) (lf 7986798647) (lf 7986798647))) (node (node (lf 385031) (lf 819749693805658136) (lf 385031) (lf 385031)) (node (lf 16174817455) (lf 117654858416168) (lf 16174817455) (lf 16174817455)) (node (lf 14430134471) (lf 1080969471202115648) (lf 14430134471) (lf 14430134471)) (node (lf 3326235) (lf 134703463465030) (lf 3326235) (lf 3326235))) (node (node (lf 14362787986) (lf 1117009263874179096) (lf 14362787986) (lf 14362787986)) (node (lf 532509) (lf 8855392013067104190508) (lf 532509) (lf 532509)) (node (lf 53332287299617) (lf 14362034262) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375445) (lf 720650712538939400) (lf 3375445) (lf 3375445))) (node (node (lf 12819095707) (lf 7822239228152575868956) (lf 12819095707) (lf 12819095707)) (node (lf 125907840311429) (lf 13690830900) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 1103503963624030216) (lf 61030076604459) (lf 61030076604459)) (node (lf 3219847) (lf 891789697402585100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 116554273030155) (lf 828753601907441700) (lf 10000343173)) (node (lf 162730472669192) (lf 117653515960360) (lf 162730472669192) (lf 162730472669192)) (node (lf 1071978770998051014) (lf 864793390150582330) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16711884985) (lf 1103500666699710496) (lf 16711884985) (lf 16711884985))) (node (node (lf 1140957193) (lf 6040223768) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 868392) (lf 12550856883) (lf 12550856883)) (node (lf 12691900403601495457816) (lf 12885770304) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3162411) (lf 1130514569895690302) (lf 3162411) (lf 3162411))) (node (node (lf 50031738707987) (lf 15033171992) (lf 50031738707987) (lf 50031738707987)) (node (lf 864796144299327662) (lf 9150611975841031946284) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778806307) (lf 15435874394) (lf 6778806307) (lf 6778806307)) (node (lf 3440987) (lf 7969885227341442498568) (lf 3440987) (lf 3440987))) (node (node (lf 123705863954589) (lf 7822284264148849655836) (lf 123705863954589) (lf 123705863954589)) (node (lf 14564253893) (lf 131948912263220) (lf 14564253893) (lf 14564253893)) (node (lf 61030076833871) (lf 1103486371706159116) (lf 61030076833871) (lf 61030076833871)) (node (lf 85771235524636) (lf 6125057704176870785044) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 79790579942186610048679940) (lf 15301640199) (lf 882796791798988838) (lf 79790579942186610048679940)) (node (lf 24741897609229) (lf 963872580610506792) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 1008908577555562554) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 1103503965503078436) (lf 3350935) (lf 3350935))) (node (node (lf 12013707411) (lf 100062672109592) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 11543150636) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275530) (lf 1008918473831350348) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162431) (lf 1130525565817438282) (lf 3162431) (lf 3162431))) (node (node (lf 1946378261) (lf 1026906483658653724) (lf 1946378261) (lf 1946378261)) (node (lf 5033746499) (lf 1080963973643681844) (lf 5033746499) (lf 5033746499)) (node (lf 195719848296484) (lf 126459138850916) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506533) (lf 666609716033650700) (lf 3506533) (lf 3506533))) (node (node (lf 12013838499) (lf 8265096193911231774748) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 868404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974509) (lf 1103469879568367636) (lf 1974509) (lf 1974509)) (node (lf 9329000488) (lf 891813891221798932) (lf 9329000488) (lf 9329000488))))) (node (node (node (node (lf 548875) (lf 954863182198259723) (lf 738675006653104154) (lf 548875)) (node (lf 125905692565637) (lf 8855446047466539712540) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713566560397) (lf 9150503894947532996662) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 1130493676758532122) (lf 1859795) (lf 1859795))) (node (node (lf 112710479126669) (lf 85769020735512) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433771) (lf 13690830888) (lf 1433771) (lf 1433771)) (node (lf 9003002018649834291348) (lf 954868681233039424) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 138001058709546) (lf 3326223) (lf 3326223))) (node (node (lf 85771907383428) (lf 1026932871938015256) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015911211163) (lf 7896071249239915102252) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913148743045081579550) (lf 9150593983432754987092) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244363) (lf 828743704423596040) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 954848888547082268) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 1035933474257109044) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526599) (lf 134702523547656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391859) (lf 6272631652368769122316) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 1026926274868150283) (lf 7453232291282698944544) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 963864884028997672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 8855464076158700388406) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 1130496975696117792) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187979) (lf 1008900880973791256) (lf 1187979) (lf 1187979)) (node (lf 16174817425) (lf 737320) (lf 16174817425) (lf 16174817425)) (node (lf 53332287348821) (lf 8486511185782886891584) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 16443179088) (lf 3277089) (lf 3277089))) (node (node (lf 48930482233365) (lf 1026938369496236056) (lf 48930482233365) (lf 48930482233365)) (node (lf 11658630516849915559964) (lf 8412679162496524402732) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 123710025212065) (lf 123159664394326) (lf 123710025212065) (lf 123710025212065)) (node (lf 3490133) (lf 738665111048454152) (lf 3490133) (lf 3490133))) (node (node (lf 14966841503) (lf 8412535038512355262492) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 1026937269984591924) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177957) (lf 1130484879725854732) (lf 16175177957) (lf 16175177957)) (node (lf 85771235328024) (lf 828747003763834900) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 11074117765) (lf 14227767307) (lf 972867685371740196) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 131948911951912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716465226540220432) (lf 7896125300132025040954) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2056413) (lf 1103473179177041956) (lf 2056413) (lf 2056413))) (node (node (lf 5435957257) (lf 7113965592) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 837764092583641132) (lf 12550824083) (lf 12550824083)) (node (lf 14564384981) (lf 8265096220299510841420) (lf 14564384981) (lf 14564384981)) (node (lf 3326251) (lf 1130522266477199422) (lf 3326251) (lf 3326251))) (node (node (lf 85232590957989897410068490) (lf 1080990361923141656) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 860289795624386718) (lf 11543593004) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181459523) (lf 8486529217773582450784) (lf 7181459523) (lf 7181459523)) (node (lf 3211615) (lf 8191327221019652587528) (lf 3211615) (lf 3211615))) (node (node (lf 123708011454621) (lf 8486367050803601473564) (lf 123708011454621) (lf 123708011454621)) (node (lf 14564253833) (lf 1035951066443415604) (lf 14564253833) (lf 14564253833)) (node (lf 13503516619794991923246) (lf 1103490769752735756) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 85771235835932) (lf 738671708118220820) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 9664798852) (lf 868363) (lf 972868784883367974) (lf 9664798852)) (node (lf 15906218155) (lf 963875879145439272) (lf 15906218155) (lf 15906218155)) (node (lf 1744981) (lf 125356808634426) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 1130496976098770982) (lf 3178761) (lf 3178761))) (node (node (lf 1728659) (lf 963872580610506776) (lf 1728659) (lf 1728659)) (node (lf 12282388647) (lf 7896026213243641315372) (lf 12282388647) (lf 12282388647)) (node (lf 15101305045) (lf 8855473095452583051340) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 1130525566756962392) (lf 3350935) (lf 3350935))) (node (node (lf 1946329101) (lf 774704901304713244) (lf 1946329101) (lf 1946329101)) (node (lf 14161584323) (lf 954865381221548084) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 1080990361923174502) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3424615) (lf 6051225687487578062860) (lf 3424615) (lf 3424615))) (node (node (lf 15235080355) (lf 8855392004271011168284) (lf 15235080355) (lf 15235080355)) (node (lf 113263389532354) (lf 102266795671606) (lf 113263389532354) (lf 113263389532354)) (node (lf 811091) (lf 1103473178103300116) (lf 811091) (lf 811091)) (node (lf 918828887084204043) (lf 1071957876316946452) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954865381221548043) (lf 7969741122048971030554) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 1026906484061798428) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886822541) (lf 8855392018564662329398) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 138001058578458) (lf 2040053) (lf 2040053))) (node (node (lf 112711552966797) (lf 94560953106456) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 1026937269984591912) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856315822162) (lf 8265105220901695832128) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3408153) (lf 1130514568553513002) (lf 3408153) (lf 3408153))) (node (node (lf 954848892909928580) (lf 13690830872) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126002723126591642) (lf 864785693569187884) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008928926440472734) (lf 125358553464916) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3440973) (lf 6051225685288554807304) (lf 3440973) (lf 3440973))) (node (node (lf 4228112411) (lf 1026906483658752028) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182403) (lf 12885426228) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 1130511267736879112) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375481) (lf 7969732107153134878732) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 954875276826345479) (lf 891813892027105312) (lf 4630585349)) (node (lf 100067236438178) (lf 94565113888808) (lf 100067236438178) (lf 100067236438178)) (node (lf 7449731143) (lf 1080963973644107830) (lf 7449731143) (lf 7449731143)) (node (lf 1117028512710705334) (lf 1130507970812559392) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302667) (lf 1116987273641295896) (lf 1302667) (lf 1302667)) (node (lf 1080969475363537040) (lf 1117015860944044072) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 53332287348761) (lf 8486529200181396406336) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309861) (lf 134705074077790) (lf 3309861) (lf 3309861))) (node (node (lf 1261056275853246472) (lf 1117010363385823256) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 96111964126363120197550110) (lf 1116987273641672748) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1013431976714764448) (lf 14362165334) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424599) (lf 7453232278088559411208) (lf 3424599) (lf 3424599))) (node (node (lf 53328528777241) (lf 100066027552796) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736550504384708614) (lf 1117009263874179124) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676909) (lf 1103472078054785036) (lf 15906676909) (lf 15906676909)) (node (lf 112155286503435) (lf 7969687075554907602964) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 13221798021) (lf 9329000538) (lf 855785095410728998) (lf 13221798021)) (node (lf 102816082649251) (lf 918834384642424872) (lf 102816082649251) (lf 102816082649251)) (node (lf 6107603027) (lf 7896161328929044070458) (lf 6107603027) (lf 6107603027)) (node (lf 137455329968348) (lf 1103486373316771876) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1187981) (lf 864791188308672536) (lf 1187981) (lf 1187981)) (node (lf 1387137825643986964) (lf 963864884029063212) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711885015) (lf 9150539935839179931724) (lf 16711885015) (lf 16711885015)) (node (lf 3506485) (lf 134703328395332) (lf 3506485) (lf 3506485))) (node (node (lf 711654513434574986) (lf 16643981336) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953575609) (lf 864791188308672564) (lf 12953575609) (lf 12953575609)) (node (lf 15369789603) (lf 1035951066711900256) (lf 15369789603) (lf 15369789603)) (node (lf 3408225) (lf 6051198665889813790732) (lf 3408225) (lf 3408225))) (node (node (lf 1008911880453079184) (lf 105563585773596) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613961) (lf 1035953265466703924) (lf 1613961) (lf 1613961)) (node (lf 131957436039342) (lf 134699570298892) (lf 131957436039342) (lf 131957436039342)) (node (lf 10469212171) (lf 828753600833699860) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 352267) (lf 85764591550488) (lf 107764488208452) (lf 352267)) (node (lf 11611185293) (lf 1035933474257109032) (lf 11611185293) (lf 11611185293)) (node (lf 1531272257522515988) (lf 1080966172667363386) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 1130507971215212582) (lf 3293449) (lf 3293449))) (node (node (lf 46731190509587) (lf 963875879145439256) (lf 46731190509587) (lf 46731190509587)) (node (lf 136902151184567) (lf 8855256905078282829868) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 136353133035596) (lf 14832803997) (lf 14832803997)) (node (lf 3195205) (lf 5682227753418909384712) (lf 3195205) (lf 3195205))) (node (node (lf 86322065875085) (lf 774704903854850076) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1026922976333217844) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 136355548954736) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 7305604284502109274124) (lf 3441003) (lf 3441003))) (node (node (lf 1351717) (lf 8265105201110486532124) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 8412580088802280210486) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023669) (lf 1103486372243030036) (lf 2023669) (lf 2023669)) (node (lf 11543085063) (lf 7969903248337021779988) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 1597573) (lf 102261695397895) (lf 828752502127362080) (lf 1597573)) (node (lf 30239724216359) (lf 126454307012636) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970472097464460) (lf 1008906378532306998) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121147495) (lf 1130514567479771162) (lf 8121147495) (lf 8121147495))) (node (node (lf 7527046286980976582794) (lf 123151745089560) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 14227767336) (lf 16040452263) (lf 16040452263)) (node (lf 14967054551) (lf 9150548936441364922432) (lf 14967054551) (lf 14967054551)) (node (lf 3195163) (lf 1130534359763107882) (lf 3195163) (lf 3195163))) (node (node (lf 14429905043) (lf 1026937269984591896) (lf 14429905043) (lf 14429905043)) (node (lf 483373) (lf 9150503889449974857772) (lf 483373) (lf 483373)) (node (lf 1843297) (lf 1117009263874359380) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 828750301493461000) (lf 3211601) (lf 3211601))) (node (node (lf 1319071) (lf 1116978477548339228) (lf 1319071) (lf 1319071)) (node (lf 14295801989) (lf 1026932871938015284) (lf 14295801989) (lf 14295801989)) (node (lf 1974501) (lf 134699301863432) (lf 1974501) (lf 1974501)) (node (lf 3473785) (lf 882806691430170636) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 112157300195335) (lf 999900283084193824) (lf 2483200005)) (node (lf 1035927981531652258) (lf 102258474123304) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16040714443) (lf 7822284280641524072506) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 1130512368859136032) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695903) (lf 105557411659800) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 15301640232) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 125357211287616) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309863) (lf 1103489673596534846) (lf 3309863) (lf 3309863))) (node (node (lf 50029859676187) (lf 1035951066443415576) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115691405495) (lf 123156845821996) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859683) (lf 123152416637018) (lf 1859683) (lf 1859683)) (node (lf 3227993) (lf 972878683709308936) (lf 3227993) (lf 3227993))) (node (node (lf 87045020344130017658339344) (lf 837755299711893532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14430036163) (lf 1035945568885194804) (lf 14430036163) (lf 14430036163)) (node (lf 62129856929895) (lf 1103475376589717516) (lf 62129856929895) (lf 62129856929895)) (node (lf 125351036649483) (lf 7231844334202947633172) (lf 125351036649483) (lf 125351036649483)))) (node (node (node (lf 581639) (lf 123152416636939) (lf 101166210482214) (lf 581639)) (node (lf 837764100167843978) (lf 12214255656) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839151123) (lf 8265105217603160948794) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 1130514568150859812) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 100061598367768) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1035922479140732972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711950553) (lf 112157300310092) (lf 16711950553) (lf 16711950553)) (node (lf 3473719) (lf 138001997496390) (lf 3473719) (lf 3473719))) (node (node (lf 1286173) (lf 864776894657396764) (lf 1286173) (lf 1286173)) (node (lf 106115624272032) (lf 1008906378532012084) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876069) (lf 15033253984) (lf 1876069) (lf 1876069)) (node (lf 3375461) (lf 7010429357724455305228) (lf 3375461) (lf 3375461))) (node (node (lf 2885984291) (lf 918820093004709916) (lf 2885984291) (lf 2885984291)) (node (lf 50032947060803) (lf 1080990361923141684) (lf 50032947060803) (lf 50032947060803)) (node (lf 202317723713616) (lf 1130525561656688652) (lf 202317723713616) (lf 202317723713616)) (node (lf 112155286634507) (lf 747678907372978196) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 1400971) (lf 837755296490422296) (lf 1071965575314260038) (lf 1400971)) (node (lf 1062944631225090188) (lf 954875276826345512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 918839883140268096) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 1130514568285077542) (lf 3244301) (lf 3244301))) (node (node (lf 29138736029701) (lf 1035933474257109016) (lf 29138736029701) (lf 29138736029701)) (node (lf 136352328261814) (lf 8264979109117012951084) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690034719) (lf 8486466160781729382484) (lf 53332690034719) (lf 53332690034719)) (node (lf 3162439) (lf 7231754255613330292744) (lf 3162439) (lf 3162439))) (node (node (lf 121506840682645) (lf 774704904928591900) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 1116994970222805044) (lf 1613893) (lf 1613893)) (node (lf 15504007367) (lf 1130488177992351752) (lf 15504007367) (lf 15504007367)) (node (lf 3285391) (lf 6051252709085342334988) (lf 3285391) (lf 3285391))) (node (node (lf 55528357437477) (lf 117658213859356) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921869) (lf 105565330604086) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 1103490770289606676) (lf 2007219) (lf 2007219)) (node (lf 116553870114827) (lf 6125039693076896153626) (lf 116553870114827) (lf 116553870114827)))))) (node (node (node (node (node (lf 548869) (lf 7113965579) (lf 7969714100451206758426) (lf 548869)) (node (lf 88255274378863047984037892) (lf 8412724189696705167388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495237412451287052) (lf 8486421108292781178934) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056419) (lf 1130525562193559572) (lf 2056419) (lf 2056419))) (node (node (lf 81000833945388945089052676) (lf 1008892084880637976) (lf 1071975470918910040) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1035940071326973992) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406036) (lf 8265096213702441074752) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 1130525563401519142) (lf 3244303) (lf 3244303))) (node (node (lf 83418980732527781374738436) (lf 954875276826345496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959775259) (lf 9150422824656682041388) (lf 3959775259) (lf 3959775259)) (node (lf 105784551419033653416149022) (lf 8412724220483030745172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342663) (lf 5903624711100845686792) (lf 3342663) (lf 3342663))) (node (node (lf 990879889489084556) (lf 837755296490618908) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 46734412128261) (lf 105559156588596) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577781959) (lf 1103473177297993736) (lf 16577781959) (lf 16577781959)) (node (lf 3457393) (lf 7453205258689818394636) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597587) (lf 954868679756480523) (lf 7969732118148251156512) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 94561490010152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 8855446061760190873654) (lf 5436465223) (lf 5436465223)) (node (lf 7986667575) (lf 1130493677161185312) (lf 7986667575) (lf 7986667575))) (node (node (lf 647199) (lf 864785690750451736) (lf 647199) (lf 647199)) (node (lf 12953428113) (lf 1117010363385823272) (lf 12953428113) (lf 12953428113)) (node (lf 14967038151) (lf 1116998268757950528) (lf 14967038151) (lf 14967038151)) (node (lf 3178785) (lf 138001998348358) (lf 3178785) (lf 3178785))) (node (node (lf 14362787998) (lf 14227767320) (lf 14362787998) (lf 14362787998)) (node (lf 434221) (lf 9150539918246993887276) (lf 434221) (lf 434221)) (node (lf 1585320401457315920) (lf 8412724221582542372950) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391829) (lf 7231862342004387381256) (lf 3391829) (lf 3391829))) (node (node (lf 14966579355) (lf 7896026204447548293148) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 963886874261880884) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 1130525561388253192) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3416479) (lf 7969903243938975268876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074084997) (lf 1026937269984591883) (lf 972878685588357156) (lf 11074084997)) (node (lf 1400875) (lf 123151745187880) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 8855301948771138011194) (lf 62128917192781) (lf 62128917192781)) (node (lf 1121531563521802424) (lf 1103503965234642976) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214731789) (lf 123151745187864) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 16107044904) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987498008) (lf 9150666030031676768320) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3195179) (lf 134702925742142) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 1080989262411497496) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327646) (lf 125355869110316) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181492323) (lf 868442) (lf 7181492323) (lf 7181492323)) (node (lf 3473755) (lf 909801896888844296) (lf 3473755) (lf 3473755))) (node (node (lf 123708011454623) (lf 7896071240443822080028) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630405) (lf 136347495645236) (lf 1630405) (lf 1630405)) (node (lf 61030076833839) (lf 1130507969470382092) (lf 61030076833839) (lf 61030076833839)) (node (lf 837755301926486044) (lf 7010501419716539875348) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 9739988966106397196292) (lf 15301640203) (lf 7969876236634862157862) (lf 9739988966106397196292)) (node (lf 3020201997) (lf 12482723880) (lf 3020201997) (lf 3020201997)) (node (lf 14430134467) (lf 102261695660090) (lf 14430134467) (lf 14430134467)) (node (lf 3482023) (lf 1130525563267301412) (lf 3482023) (lf 3482023))) (node (node (lf 14161191059) (lf 1080963973643681816) (lf 14161191059) (lf 14161191059)) (node (lf 12819308727) (lf 6863008545114027376684) (lf 12819308727) (lf 12819308727)) (node (lf 1558297154224275482) (lf 123158993305676) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211583) (lf 1130534361910591562) (lf 3211583) (lf 3211583))) (node (node (lf 18143888187405) (lf 85769020833820) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 12214255668) (lf 5570617411) (lf 5570617411)) (node (lf 15369789605) (lf 15301689444) (lf 15369789605) (lf 15369789605)) (node (lf 3539301) (lf 7969660049559096819724) (lf 3539301) (lf 3539301))) (node (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 1117024657037197364) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 1130491477332590612) (lf 974947) (lf 974947)) (node (lf 327691) (lf 101165002522644) (lf 327691) (lf 327691))))) (node (node (node (node (lf 286739) (lf 100061598367755) (lf 7969732114849716273178) (lf 286739)) (node (lf 94569074278532) (lf 9150593952646429409308) (lf 94569074278532) (lf 94569074278532)) (node (lf 121509793849485) (lf 112162400469046) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859763) (lf 1130494776270176282) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 1080949679992307736) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433767) (lf 963886874261880872) (lf 1433767) (lf 1433767)) (node (lf 1761367) (lf 8855392024062220468288) (lf 1761367) (lf 1761367)) (node (lf 3195157) (lf 1130507971483648042) (lf 3195157) (lf 3195157))) (node (node (lf 954848892909928580) (lf 1035940071326973976) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1126004372998078634) (lf 864785692495446060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025162959) (lf 123159530176596) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293515) (lf 7010429355525432049672) (lf 3293515) (lf 3293515))) (node (node (lf 2214846491) (lf 963856087936040988) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 105560230330420) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941383) (lf 138001058430984) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424627) (lf 7231862344203410636812) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 105560230330375) (lf 747685504442744864) (lf 872488965)) (node (lf 100617059360931) (lf 1008900880973791272) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989323) (lf 125356540198966) (lf 6375989323) (lf 6375989323)) (node (lf 16577781975) (lf 134702523744288) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302673) (lf 1026915279751708696) (lf 1302673) (lf 1302673)) (node (lf 105564794618000) (lf 1026943867054456872) (lf 105564794618000) (lf 105564794618000)) (node (lf 66526426882133) (lf 1008911876761583680) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326241) (lf 16845832272) (lf 3326241) (lf 3326241))) (node (node (lf 48929945329673) (lf 1035945568885194776) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 963864885371519020) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 125358687682646) (lf 123710025179297) (lf 123710025179297)) (node (lf 3539285) (lf 7969732104954111623176) (lf 3539285) (lf 3539285))) (node (node (lf 1318945) (lf 8486322014807327686684) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 1035944469373550644) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175177933) (lf 1130488178260787212) (lf 16175177933) (lf 16175177933)) (node (lf 2684551179) (lf 7231817312605183361044) (lf 2684551179) (lf 2684551179)))) (node (node (node (lf 13221601413) (lf 117653784674315) (lf 8191327236412815376420) (lf 13221601413)) (node (lf 90068884532267570048622602) (lf 136347495333928) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12396716473473078771728) (lf 8486421110491804434490) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2007277) (lf 1130496975964553252) (lf 2007277) (lf 2007277))) (node (node (lf 5436088337) (lf 131948911951896) (lf 5436088337) (lf 5436088337)) (node (lf 3557187621) (lf 864785690750517292) (lf 3557187621) (lf 3557187621)) (node (lf 136903762043093) (lf 8412670172889455689804) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375413) (lf 1130525565012131902) (lf 3375413) (lf 3375413))) (node (node (lf 102815008792731) (lf 15435874328) (lf 102815008792731) (lf 102815008792731)) (node (lf 1581121) (lf 131952938975276) (lf 1581121) (lf 1581121)) (node (lf 7181459491) (lf 8855464099248444571744) (lf 7181459491) (lf 7181459491)) (node (lf 3277151) (lf 8781623031379431981064) (lf 3277151) (lf 3277151))) (node (node (lf 864779649745649808) (lf 864776897476165660) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630345) (lf 1080987063388209204) (lf 1630345) (lf 1630345)) (node (lf 131957436235982) (lf 1130512367516958732) (lf 131957436235982) (lf 131957436235982)) (node (lf 1026906483658555403) (lf 7969732111551181389844) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 1138699) (lf 1138794) (lf 8191327237512327004198) (lf 1138699)) (node (lf 95119232770189) (lf 105559156588584) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1035930175990972474) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 134702523793446) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 1008908577555300376) (lf 14161240211) (lf 14161240211)) (node (lf 12819292327) (lf 8264961094718503436332) (lf 12819292327) (lf 12819292327)) (node (lf 15101305037) (lf 126457528238156) (lf 15101305037) (lf 15101305037)) (node (lf 3522881) (lf 1130534362850115672) (lf 3522881) (lf 3522881))) (node (node (lf 88521223397525) (lf 6862963500321660567580) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 963872580610506804) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 136354877866086) (lf 1892455) (lf 1892455)) (node (lf 3457383) (lf 6125012663782550487052) (lf 3457383) (lf 3457383))) (node (node (lf 12013887651) (lf 9150539909450900865052) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 7822284278442500816950) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 1130496974890811412) (lf 811059) (lf 811059)) (node (lf 1026915279751708683) (lf 7969876226739257507860) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1138821) (lf 102260621656075) (lf 972878684917268506) (lf 1138821)) (node (lf 1026915284114751620) (lf 125354795368476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464516) (lf 9150539923744552026166) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007269) (lf 1130507970409906202) (lf 2007269) (lf 2007269))) (node (node (lf 6346382602072256233604) (lf 3489988632) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 1035944469373550632) (lf 12819226795) (lf 12819226795)) (node (lf 12618104419557713788998) (lf 8412679173491640680512) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3490073) (lf 138000118448170) (lf 3490073) (lf 3490073))) (node (node (lf 116558702747780) (lf 963886874261880856) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227823600260169882) (lf 8855301941074556616748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160269340830) (lf 8855473099850629562452) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457357) (lf 7231817306008113594376) (lf 3457357) (lf 3457357))) (node (node (lf 6375596059) (lf 1035913683047710748) (lf 6375596059) (lf 6375596059)) (node (lf 14295867589) (lf 954875276826345524) (lf 14295867589) (lf 14295867589)) (node (lf 1892581) (lf 1103490769484300296) (lf 1892581) (lf 1892581)) (node (lf 3408249) (lf 828753600296828940) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 954875276826345483) (lf 909828290536620064) (lf 1409392645)) (node (lf 126455515504802) (lf 1080958476085461032) (lf 126455515504802) (lf 126455515504802)) (node (lf 7449862223) (lf 12214681654) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 1103489671583268896) (lf 2039929) (lf 2039929))) (node (node (lf 1433739) (lf 11543085080) (lf 1433739) (lf 1433739)) (node (lf 131954281660560) (lf 15033172008) (lf 131954281660560) (lf 131954281660560)) (node (lf 66526426882073) (lf 1026926275271098432) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162407) (lf 138003608961118) (lf 3162407) (lf 3162407))) (node (node (lf 10330573015638421438472) (lf 14362001432) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11732417495893935505438) (lf 11543461932) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709958095008) (lf 131955757547606) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490135) (lf 747672310303211528) (lf 3490135) (lf 3490135))) (node (node (lf 53330676293661) (lf 7822257242551085383708) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854511622) (lf 14227767348) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906480301) (lf 1130493675819008012) (lf 15906480301) (lf 15906480301)) (node (lf 116553869885451) (lf 6051252713483388846100) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 7231862348606289805445) (lf 737291) (lf 882806693175001126) (lf 7231862348606289805445)) (node (lf 6862972516324592599178) (lf 963870381587218472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5704933395) (lf 8486457139288823463994) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 1103489671851704356) (lf 3162371) (lf 3162371))) (node (node (lf 10805715081) (lf 918834384642424856) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 94564040212524) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 116561923440716) (lf 15101272277) (lf 15101272277)) (node (lf 3522869) (lf 1130525565414785092) (lf 3522869) (lf 3522869))) (node (node (lf 837756402579759242) (lf 774704900767809564) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691389089) (lf 918834384642424884) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 8855473106447699329120) (lf 15504007363) (lf 15504007363)) (node (lf 3440993) (lf 6124985642184786214924) (lf 3440993) (lf 3440993))) (node (node (lf 1008911880453062800) (lf 8265060165114212745244) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1777801) (lf 1080989262411497524) (lf 1777801) (lf 1777801)) (node (lf 1080995317645164718) (lf 137998105182220) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 94560953106443) (lf 7010510426915794632724) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 614411) (lf 774704900767711256) (lf 972885284000301124) (lf 614411)) (node (lf 15906218149) (lf 105560230330408) (lf 15906218149) (lf 15906218149)) (node (lf 1531270608053633044) (lf 12483117114) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326217) (lf 1103489671985922086) (lf 3326217) (lf 3326217))) (node (node (lf 46732801122323) (lf 105559156588568) (lf 46732801122323) (lf 46732801122323)) (node (lf 12886417590) (lf 100067101294636) (lf 12886417590) (lf 12886417590)) (node (lf 14832738461) (lf 963886874530332756) (lf 14832738461) (lf 14832738461)) (node (lf 3227973) (lf 5903588682303826657288) (lf 3227973) (lf 3227973))) (node (node (lf 121506572230805) (lf 8264916049926136627228) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 1035930175722176564) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 1130480481410842632) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457387) (lf 7453178237092054122508) (lf 3457387) (lf 3457387))) (node (node (lf 55528088969251) (lf 8486466129995403804700) (lf 55528088969251) (lf 55528088969251)) (node (lf 113263322349706) (lf 8486367065097252634678) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056437) (lf 1130507970007253012) (lf 2056437) (lf 2056437)) (node (lf 11543085067) (lf 972858889278717972) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 1204363) (lf 102261695397899) (lf 7010501426313609642016) (lf 1204363)) (node (lf 56628003282983) (lf 1080949679992946716) (lf 56628003282983) (lf 56628003282983)) (node (lf 8707854107422429315212) (lf 12214550582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147479) (lf 137999044706330) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046286980775231620) (lf 125351036780568) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 117653784674344) (lf 16040583343) (lf 16040583343)) (node (lf 14564384967) (lf 117660629778496) (lf 14564384967) (lf 14564384967)) (node (lf 3244315) (lf 134702926594110) (lf 3244315) (lf 3244315))) (node (node (lf 14429905055) (lf 1035944469373550616) (lf 14429905055) (lf 14429905055)) (node (lf 483357) (lf 112161729380396) (lf 483357) (lf 483357)) (node (lf 53332690018385) (lf 14227947604) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244369) (lf 7231844327605877866504) (lf 3244369) (lf 3244369))) (node (node (lf 12819112095) (lf 10469408796) (lf 12819112095) (lf 12819112095)) (node (lf 15369543813) (lf 1035940071326974004) (lf 15369543813) (lf 15369543813)) (node (lf 2040037) (lf 137997836746760) (lf 2040037) (lf 2040037)) (node (lf 3506553) (lf 909828289194442764) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630683653) (lf 112157300195339) (lf 7969876233336327274528) (lf 4630683653)) (node (lf 22542605918217) (lf 105557411659816) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972615) (lf 8265006138411358617658) (lf 14966972615) (lf 14966972615)) (node (lf 25233924184) (lf 1130514567882424352) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695919) (lf 112155286732824) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 126450951569448) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769369) (lf 1035933474525855808) (lf 66526963769369) (lf 66526963769369)) (node (lf 3408169) (lf 1130511271360757822) (lf 3408169) (lf 3408169))) (node (node (lf 50029725442067) (lf 123152416636952) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 8486529189186280128556) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 15033172058) (lf 6913040483) (lf 6913040483)) (node (lf 3277145) (lf 999900281473581064) (lf 3277145) (lf 3277145))) (node (node (lf 87046200935750735069642768) (lf 8855274910680699322396) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14430101703) (lf 1080981565829988404) (lf 14430101703) (lf 14430101703)) (node (lf 62129856929871) (lf 1130496974353940492) (lf 62129856929871) (lf 62129856929871)) (node (lf 131948911722507) (lf 7305631310497920057364) (lf 131948911722507) (lf 131948911722507)))) (node (node (node (lf 1122313) (lf 15033171979) (lf 972878685722574886) (lf 1122313)) (node (lf 837765199679471754) (lf 864793387331960872) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107586579) (lf 8412679170193105797178) (lf 6107586579) (lf 6107586579)) (node (lf 3252619) (lf 134701180911652) (lf 3252619) (lf 3252619))) (node (node (lf 1812111379) (lf 1008906378532012056) (lf 1812111379) (lf 1812111379)) (node (lf 1396180759832092722) (lf 94565113954348) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1117015867454570708) (lf 13690945612) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3522871) (lf 1130525565549002822) (lf 3522871) (lf 3522871))) (node (node (lf 18143888236565) (lf 954848888546983964) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1026920777309929524) (lf 1597507) (lf 1597507)) (node (lf 195719848542276) (lf 131956428636256) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391845) (lf 7231790286609372577804) (lf 3391845) (lf 3391845))) (node (node (lf 2886000675) (lf 112160655638556) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 15435874356) (lf 58829979623499) (lf 58829979623499)) (node (lf 24696987758) (lf 1103512759985618956) (lf 24696987758) (lf 24696987758)) (node (lf 123151745089547) (lf 7969741118750436147220) (lf 123151745089547) (lf 123151745089547)))) (node (node (node (lf 1663115) (lf 864776894657298456) (lf 111063023091786) (lf 1663115)) (node (lf 1433647) (lf 963882476215304232) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 8486421113790339317824) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293453) (lf 134701315129382) (lf 3293453) (lf 3293453))) (node (node (lf 46732801155093) (lf 105560230330392) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644571321) (lf 8412553061706957799468) (lf 16644571321) (lf 16644571321)) (node (lf 53332690001999) (lf 9150548947436481200212) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211591) (lf 7453115184498247565320) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682637) (lf 8855211860285916020764) (lf 121506840682637) (lf 121506840682637)) (node (lf 46734412128323) (lf 12482723892) (lf 46734412128323) (lf 46734412128323)) (node (lf 15504007335) (lf 1103469878763061256) (lf 15504007335) (lf 15504007335)) (node (lf 3309935) (lf 6125039685380314759180) (lf 3309935) (lf 3309935))) (node (node (lf 55528894308389) (lf 1035913683048022044) (lf 55528894308389) (lf 55528894308389)) (node (lf 42336231399437) (lf 7822338321638029361206) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 1130514567077117972) (lf 2056439) (lf 2056439)) (node (lf 116557561364532) (lf 828750302701420570) (lf 116557561364532) (lf 116557561364532)))))))
set_option maxRecDepth 524288 in
private def p34220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42b2900c0e1224d47fe184833aa3fb1bb438351fb8bc60ada8fcc0790c9209ac12d51f7852646ba8fac17b219d1bae19a81470dd61d4435151f3a30e02aa8f8c7a523df1a140555149861202ac8a48146a14b02ac22790a50d0547b603e8920a3d705740b0918f1b850976324807d04d209728aec1e122b947a607081a90241479e02c80c5010a019c8f2c6710cf9478e184824aa3c3116427d84e6a3bf13ec6a951dd88aa11ca8edc075049531d612086c10f392f865f0831b18e9476688780e30315475e03d864d0c920064028804d02b2056c0cd818aa3ab0c6c63b51d3851a097a8e8c649188b0c6c1908c449243192449051cf808a42d28e6c7010765472e39191c98dda1a0233fc6cb0ea219fa8e3c0d504ea0aba8e2c999137b0c6c4de518f80f2035413a918e924307a414a825e919b24844668bb101f62662490c92101f203fc4f549219242040444651c3851e08d2360c7890d81441e22a84bd220d19a6334872ca2270a3c88947578eae14a28e0d1bf215d0d16324835506891d0e3d38742a37f0c6c5f251bd8a521d5c31e47998f361e628ddc68b015546e68918e169c2b448c70a47278f4e1c9a8dbc1a50699448e0d19122a2bf034c8af51b59c22169470e452d8a5a35f28d9c3650029460e0689182a363038c89c496f863625ba6f3c0af016a44626f1cde71bc636b40af8dae9bc7059c0b08de29bcf379c70581631b6546be2ec85990ba9449e0d49126a35b0634716818f224638428d5c0ab228e1b1a362c7a30d8946a618d8ae4a34f3a548688e92a34b077c2ba822ca3471e4c35d51a18d5619c63c98670a33f366c8688d98a33b434476e519b9cfa15d476d51998f4a19ea8cbce0f1c3a15d48688e1aa32b127c29951939dba45b477451918ac244be2f9912f0eb9463e0268096a31b1e943635165a2ca1aea8c5c05b22e545b621f916ca313063c0b080ab010e461e34187a30cf14616027809aa30701e40218096a303192463951638c9a010c02281888cb300bc3318069044e19b400986590dfa0eca35bc431086a3b6a332c7070156199434646638d6e1af432c86630cda1c148b1517f8d0e02aa32fc0ab0d061a1c32c865f0cda1c048b1d16300d145f605583b30d0e45ee3c98700a2f31af43a88704a2ef016c02e8e7aa2eb076412f51259c92449475b517383be089a8b8c575076545be012825ea2db129c28d516b8b4a0d9427083e8a2d3434476f5167808a01b28b2c7930d0d458e00383b2a2c301cc03a8e10a2bf01e40bd9118a23b02ac88e866ca2bb0a6c17282348d431df4350515b869e06f28acc64906aa0b941a2515785364556177834ca26b44d435b515382e2450a8a8c7a30d6d453e3d2869ca1570fe4868840d1dc23b64775805d084e0d848a58ef10876146428d851d091e42aa8a6c7a30df9452e213805d032e02ac34186870cb2197c38d8701089613ec1d851498d3a451e3d28684a28b067c324829106b20d223e9c6a7037d1f1e326864900f201ec0c387d304921f1a8a1c64902af01ec0ab511ba236058403c8de0a28302bc157513f8352192489ec2e7069944ee068806ca2730694887513781c2048289ac7a30cd944ce354868f8f4a1a3a898c291069144be3d4878aa25b033c77550c380fe430a895c6630d7944a6021806c8ee71e9c3b9512785ce048210cc6bd0156198c34542118422006c10c51258c920b9c1ab8344a247192488fc07b223d44860ef8224a23f03a40ad511d8f461a0a88dc15d02be05847048de12233012c04b5117886610bc88acee121a23b9a1a3c291068e19240d4834ca227078411a478783c208da333c6670f0d444632686090bee0e6c242510f8c92443603d815aa21710fc28d434785ce3aea1a2c34701760d1236fc619072e13cc242466b8cd61b7a884c619099e191a0f6c1eb03da184a872c4f721c9441e23a872d0c7a19a6334879ea20b023421051038f2e1b463d386d0a20318b430a82f50c8d43fe0f2802aa1fb1ca423a46d98f521b6287dc32115b543e622a84748f1f1e3c2f947298f361ca234bc6690d2d43de39287418f521d0287ac7410f521e52879c0db055d43c60e6853aa1df1c94398c7a90e6143b6324831106260b2c12c50eba1ce184a874c2ad054a0302873c025004e156a872c1c9011a061a871c627096a1252870c6070bf2427286fc29504b143761c480150de61e8c32b50db8c72149c3abc7990f361d5a86cc45308e5435e188831500fa078c14b8258a1ab036403650d381ca04321f7c37107dd434603f843906e20fda867c0e102194336086802504290c563248314a197129c28a46e58f461b92864c0b3017a0742863c57d0b0e184a862c0b9005507960f281e70c25430e21d83f6a183035c0ce81cea17f110c06050bd89de107285dc1a10a2942e606b90b7833a074285ac0d700d91d2e3d1874aa167038408741d789de10820e9c1d7015e074a858c5b70ca942be3248c76a15b036c1ad82b6a1570ec4854c44b214f1bf4852c7a30e35428e14985d687df01fc21c83ee8a5b366c2708da68a2f06840e8852d0ca9144e28b80bd0a25428631084bf0c79427e2db86090bf6427627b8654a13718ec2b090998f2e1d7e3d3875ea12f13bc32a509587be13aa849c61f096e18f2848c6210c79423e2318465005508f60f482950479423627d845909c9) (ReplayFast.packedGroup 6 0x3a3c1428ed09b97372c93192452246445c8f69161031a01640d492511d1e3b4414280ab0d0a1e94385927522d63b1293ad123222e47b48b09263031a01646e592451da23a3c14280ab017a02ec05a8dfa9b97498c9229123222e47b48b0818d00b2489c0559211033a372a932c2d7067548469319245222e02f405d80b524d637ee93283f69b97448c88b91ed22c2498c0c68059248a489c05586890efa1d3c6e58e971c5a37ec0d58e9b0a4614226e5cdcb2246445c8f6916124c6063402c9245244e02ac34287a50d8e1a741849275028d37ee891911723da4584931818d00b2491491380ab0d061e8c38d80bd016a3a5c71681ab1d3613842918e9508960fe41f94dcba246445c8f6916124c6063402c9245244e02ac34287a50d8e1a7405780bb016a05746e592791bc637bc1849211029a003c06f824b1bf6098402780969bdf38b40af8deea4f3372c891911723da4584931818d00b2491491380ab0d0a1e94363869d24f20c240a692758022003c125826124e949e60ae9123222e47b48b09263031a0164922922701561a0c3d1871b0cda02bc05a8e971c5a05846df918f0096026472783f90066112c0da80669b9719346e581ab0a6d38e61fc844a9b9706ac0a0815d1c72057c0b08dcb0c92380c70392778a4631aa6e5c0e1021a445c8f69245244e498c8919161031a02bc05d8053009636fc9088dca9c73445c8f69245244e0cbc931912322c2063405e80af017602d47258e2d1c9248449268e3906d60fda93ad123222e47b48b09263031a0164922922701561a243be86e90d0e1e4c38080af01760ecc939c56f24e308ec15782d7069e0cd2908c05901561a243be86e90d0e1e4c38086850f4a1b1c1b083b30ade08dc11d81d905ae092c9088334a4df0d3c157526d803608da935d11723da448c934d1c1236a388a1f4c5a507d1499e2708a04a44f0a0c91352658d0e1e4c380835f0052016491283b2a4c7491421a843303563bc2852c52321494986338871ea4bf1694128824f001e0cac0a343e185060c240088013029a0f84128465f80b2197a92ed0d11dc9495617482348d6f1adc770842d1dcd49460d58ecea48f1a0c0555245a43a445e92081a9222e44868908289051639d2890ce89050e3b4288bd251033a06a40d59123031a02ec05a80590c9244847448e231c963b44778911700e602ac34187a30cda491c74e825f03c639ac11f9244a48f448c7118073031a016488b80ab0d0a1e94363869d017a02bc05a830903be092c130911b028e052c00884e11dce43441f98ee107f2452c7755121a4a206a40d5912322423a1c7678e21248e3a6c1849255086210d48b4d1691dc949569238e9b03be448c7108073031a02f405a805901561a1434387a50f261b1c38082510b4a3b9486883f71dbe0d7c8b85247a2463884039818d017a02ec05a80590c92097c01481e307ee399c772823f006610c49255121886e4944891818d017a02d402c91212382383c92a91611c2246d405585a521a20fdc3439197248e386a92ad123031a02ec02c91f904ba36bc7068071005e08fc925c0ab24671a0c3d1866d00d1448621b9251033a063405d80b500b2192403980ab0d0e1a243c9877d0e021aec3a7924b24aa48cc7158e3f1c5a484c270825f047e14340129121091e0b5c0925233886e49440c6805900e602ac34387930e02492c92a86890efa1d3c34187a30cda19e40ce9123017602d4324925d24be138474a825b23f209849198dd2a4bf49440ce818d0a12148c74b9123017619348fc825d030e28140da8161247236da92ec64d1cfa39b427091f9030e36ec0b08a04a4b70c1463452599d2a13846a25255817a02ec05a80590c920f6c1fb802906be097c7369171234d492e21b9251031a016403980ab0d121df4374819d0352181c2ff924b21a2165405a80bd0352067421b818d00b201cc05586890efa1ba492583f706be434434387930e02495471591711c7949560d5819d0c9a14dc05a80bd035210dc0c6805900e602ac344877d0dd2492c1f983f90d061e8c38d864924aa0c246398c6b0a46467492bc5751d01495676485230895492e0c68649249a0d449258ec486a30c241a88336a49b19249268e34a4a716946335251833a493e06580cd1c85493671f83090b4a138463342198432089a925c4e1249316941838c66a48f0d7c3c991cca48b00cc0345217a42e02aa921ce8d04ba394a920c0bd017646ba91fc5a51d1d1e363d3878d0be548f60ef830904c2092a91dc71b089501ae02c806aa473016411f803300c948de1848334a46b123c28e8512a46700bc0b08084a4633a7412e8e6aa45f0164033522d817a02ec21684311dbe3bc4915c5930bb148a602c803500cd489e1458e9ca44b15bc11b52238a46113a910c3390bb6487e1a782b6a43b02f405d91758b0a1762890c0bb016a1924890822522ea38b290dc437222d45968b2822aa433178c72552178d1248563be86e8a42738b412e8e26a4230d3c907c261055d451e00a80ab228e196a906c7510d953aee02c860b0bfe04ac0988df31c2a3acc070818f240a3adc75d8123024a06a41794ebb891e127c753843301561a1c3c98701076e15bc2ba8ebb2417178c2e8520985ce0d12903c0e1240909760f1825ca40b06ac24e81228dd7065403986ea8def1e4c37b52038bc6)) (q (ReplayFast.packedGroup 6 0x138490d819700e60f9c02c8ee3019a209413f80ab0d121df4374828d1d2a0d441488ec486a302c414784e11dce0c2430385ff0c920d448c2c595233631ca412c4e11dc603340418ee72436065c03983e700b219248c292331d2a0a1405586850d121e943be86c70dd24a4c412929da2aa3b12412c6490612209406080db25333b8c32686490a6e49dc71f529387ce19249499297a52e3b12949ce7d03be0a140cb80730612092c1918336a4670164324807d1242097c73e81e3051248ca8c2c4e11dc603340418ee72436065c03983e700b2192405984450756461474a828501561a243be86e92526491494bc34906aa3aaa949c4e11dce0d461848197050a0cec16b8337069e138432683511c7e049c8cad19503a9461605c808309c23b9c90d819700e60f9c02c86491242097c73e802503b2078c1448e5d015608fc34387930d76089476bc2d70241020e0418ed700fe434421e83f307ee3b7c1fc835f1dd20a4c21380cd0baa17642ed856f089a429c94a4ed78526020c7748ed725263a6c8c28195031e449476751858bb215bc0418ee507ce192494c8ecf069a461494b929b884a01641b283b2a53317642b78425019a01cc02c828301561a1434387a50f261a74363870107c24a5494bc5831dbd4a5602c83b2a52717541f392918c9201f412d92898556030276bc0831dca3ba476b92891d9d46ce1aa8eb6a30b3b9421280cd00e6016438087930d0e02ac14082ef1d0d3b5e04184411dbe0d9405980b9084a03348d9807300b2065488b8e9b050602ac34186850d0e1e8c3d287930e361b1c38083b30ade17442ed844d07f20f7c1fd83fd049e3b5c6ee82612309445e02c86491242097c74381e3050e445c733528f87e60fdc1fc835f2295020e1498082a507065c0398059019a10a4931c0ab0d061e8c38d844c810746bc04184e1087a4a0a041d1b307ce193432592630506020c03f843d251b0fcc1fb80c125170dac06a8420810713840cb807300b23b8c066842901561a0c34387a30f261c6c38080830baa17642ed856f24d6160c76d526b8852033402c844f09f60eda041c07309c23b8c066819700b210a405586870f261c0434287a50d8e1a741f380b90166110476d91190496020c0a3922581ba00441d8848f0245446602c81d90026077c1d992251cf9020e0ae864d0c9609840418097013a013c20b40838c9a192c324841d1ba6020c6294dff82ba02cc05c815f02c237fc88c8dd2a4c713840cb807324d64a1c93191a6a4d73b8c214924ea36705140a1926b23663b3c14f9289a27e3ada8d9c0730c920c2474d807d12420a64943825f1d0e3b940ec81e3050e399c11f80331dd201640668425043202ac2b786850bb21e94220865b23663b7a935c64924d64a24922829f07ce0d24270928300fe10f406082ad0ba94a26270926b250601fc21e83f307ee0fe41af928904fe0a7c8a58ec8a5131384941843d235d4a0e762829f227e3aaa935c4e1028601cc324830924d6484403e89210532097c0ec81e325064a1e324928580fa0a6412f8029087a0fda941c0591db63b8c73e8e5d088203342148287047e17642b78218a4d70c240a19263a4c610cc270807307ce1934325924f00fe10f41f983f707f20d7c1b5842124d6034c8a580c105323a5a927c0590c923a54771807d12420a64066924ea4c710cc270807307ce1934325864924c601fc21e83f307ee0fe4014835f06d61084935914b1d2e0a6412f514b80e603348a5526b84fe0354060526380b2192471f8e95019601f44908299249f097c73e81e3050e48ce72e9117815608fc01992329b9748ac76e43e7833a493c88b9123017a02ec6e583e71c364344915926a87cf06741f34e07861205321f3c1ab222e47b41f39263017602f46e5924d068e0a146f3d1591d190f9e93191171b96381c6f3912323da45840c68059015606a41f3527b80b2001c03343e78d121df43a786850f4a1c2c363869d22c206341f3814b029200446fb83091d863b4486883e91d8937de344877d0e9e38b474d85090a463a5a1f3c18d015e02d40ae927b24fa4a047618e3521a2057c0b08ec51bee371c2d2804b07ce0fe404c52818c9249fe1848c68a4fb392c768911b061209840a6800f049549ee7168e9b0a1206d449c5263a22e372c703912323da45840c680bd01760164931872303521bb492692798d1a02aa6f3c19d1bcd49d618485a50656093a937cef109c244526f3c1ab1bcd48b68f68e93245648b2926d24d05060a14761922b1da149368f68e8f1d2648ac913522da34e10c474e516ba44e45aa6f3d1171b96381c8f69211224645840c680590352491418482830156379c34287a50d3a1b1c0a3800f04960984891911723da45840c6805901561a243be86e9015e02ec93783369c0f02f405d8e0724363b7c916925c9c0f48ac76f84291db9379e0ae911723da372c90881a9248a0a0c184912322c2063402c80ab0d061a1434487a30f4a1df438d86c70dd2498c9268edf1de23924868815f02c23b947038ddd0b4a379c130824ea49b4914141830909c2445419b92751c7a434492652758c9206cc47852639b96445c05e80bb0baa48ac2ed8edf1c7a488c76e52459d863b3c86884e11d8948468d384e11d35372e891911723da45840c68059248a498c6e58e231c22484414280aaa2d7) (ReplayFast.packedGroup 6 0x4a961f380591b6d4886147836523da0a2c02c80b31d2e4a6c1d8856f091e144c28e823b089e0b5c910529392420a2c0ca808307ba4a0a6dbc51b091e0ec21eec07d00e60164055808307ce1924146825d2296096c12f826103b236dc24d83dd1db5126e326843f0a361464060849b1cd7036c29d43dd8d0a1e9432d86830f4619e403980591cb6373c01983dc9b6f01cc02c80ab0d0a1e9432d86830f4619e46db8033252639f46dd83651cd54a4e02c8575047e08626dbc6850f4a196c34187a30cf201cc02c8e5d1b6e0d940178e6b9cd60212941c28b00e6065402c80ab0d0e1e4c38083e71d2a39b493a9277a2da3a4a93ac57525363a5a490c08306a20f9c4909265a2da1ada490ce9d00fa24841979121032a01cc02c92310155495e8b68ee0a4631a1c3c986bb1d3a01f44908e89065e44841f380590c9248c4146823f03b6097c11280251dad42ae3458edb084a3b72345c42d084e3b8a1a8c44323ed020e041835121561a2c88b91251d9d445e92b8073032a0c248688ef11dbe10d4142805901561a0c3d186870f261c0435d91170d121df4374871b051e3ba493a92950ade499411d5275851e01fc1af83f701664a9a88bcef1050a3b7c21a83e700b23a1c0ef8575045a0edc16b92928d17020c1a88ef12156434476f843500e63a6c93a868b1d9e065488b527586a23a6c14692a4a22f01fc1469116a1570d448559257819a3ba28fcc595236715d4637514b851a47e2855c3511dca42ac7678351224b0f9c324829123660d22345c07307ce0164324807d12420a5c743825f069a0a240ec81e305ae399c11f82250d7a1d4434580ab031e4492855c08306a23bc4218807300b2065414580ab0d0a1e9434e86c7215647b474d85a5061249d4128800f028d42ae04183511de210c4039819500b20a2c05586850f4a1b1c74390ab1d36169418481df04a142ae1a880831de210c4039819500b20a2c055807d0d0a1e9432d86830f4619e41a8807300b2192414691f904b6097c6ee826103b200bc1eed2a3010a0f74735c13f00290d4604183511cd642ac8a592ab0106486c03981971cd60d44855914b1da20a1402c80ab0d0e1e4c38086830f461c6c183926b21a219343248c7724ee01fc02c91710b7a495a8b8c07f00b245c2935cec922b23aba92bc44f089a13ec1fc83b106be0fd28a5c19700e60c24147914b0c92299c03188f0a2970a0c123914aa2e34a541db835f09f638e671c83f4a297486c02c80ab0d161d443bf86890efa1ba48a5833b066e0b5c1a791710c96172c2ed82b701aa444c13e82b0a297486c02c80ab0d121df437490d11dc23bac19d833705ae0d3c8a591718ade08ea8a5c05901561a1c3c987010d061e8c38d807f252a49ac1af85db07ee44fe05982b6a15739ac1a88083215644fc8a580cd05223b228a5c08306a239ac855913f00fe02fc1fb835f04fe486c0cb807300b202ac34387930e020a440418ed100b249148b88e74a27f01fc05f83f307f209fc2ff90d10c0e165490d819700e601643248309227e02ac066919d1dd6495c639513f84fe17fc3038595032e1924344877d0dd244fc19d8c7318ee16f49418a6704423a0289fc6890efa1ba42ff86070b2a452c74450aba15644fc955c0cb019a4aa676491451c8544fe041921b00e6065c73590ab1da20a1402c80ab0d0e1e4c35d86830f461c6c2ff835121a2181c2ca864d0c9244fc1838c7318ee16f495492779d86451471e853724ed4aa62ba92231cea451471552a19d860d241aa8ea6a27f44fc76e528f87ce1924908d2111ce94a3616b834ca27f0a141f380590c923a0476481df0aea0d3416b822ca157020c2ff835121a2181c2ca8e6b032e01cc324830905064a3c63990ab019a44fa855d21b00b202ac34186890f461df438d86e906760cdc1a7807f07ce1934325928d0c9217fc86886070b2a31cc90d80b3215615d49508e80a15719248558e7aa543192463b85bd07ce15d422792230a3a0754715528fa51e0334775528f9d120a0c2ff90d10c0e165490d805901561a243be86e922971924639833b215708845334e6b87ce192473590ab23da455c74750aba1560a3485580831cd63b441a883e70c924a948a59121051248461a483551ce1452e03f864904be00a41fa83f903c6096c13090d12436065c039805901561a0c3d18679254144fe74085751db93b461a38ed0a15739ac74790ab01063a74736828924220d4403f80bf07e60fdc1fc835f229542ae89f8e8c9cd70d4403f8e6b017e09fc1f983f707f20d7c85591ed2422452e8a58e96a15739ac146808321563a72735c35101064a9473591ed242247b4913807f1d2e0c14059928e860b47b474b921b00e6065c02c922701561a243be86e90d061e8c38d8305254f47b49138337069e0adc2cc807f047608dc16b802906720fd41a783f9056e176c22652a5818a033474b91f91bad39ae041832f22420d44868807f2436065c03980590c9202ac34187a30cf239ac855825b04be098401481e307ea0fe4950d1f925424a8e0178088a54336ec6e78db70aea4a7e11f865ea157020c2ff835121a2181c2ca8649242239b42ba830518e539ae03f807307ce192474e825b04be098401481e307ea39ac1fc90ab006602246f05293891e049a8c2c35b1d55209677386070bfe19248c243518106))) (q (q (ReplayFast.packedGroup 6 0x164324926b01560a0c143924f1cda0d948a5825b076236ec130870707fa4724951526b80b21a1434387a50f261a7438083070761497e21e80bf084e1a1434387a50f261a743808307252a37be2b7920a8d17048c1f6c195017e02e40398649004a0374070825f029a05241848dee860f0654041807300220d940a68309249d020e34592ab01060f9c18383ed2423146428d864d228a460624e853a87db0fb404183e70d1642be8b68ec29cd702ac34186870f461e4c336870100ce001c1d843ed8d160fb4735926aa14f19240c791551c6939ae1f6828f07ce020c18385191b6e1a2c324929d0d160164183808307ce146c24785190a3a0fb414790a71da2109c039864d0c920d941d886fd0e021e8c3c9871b0d0e112c1fe83df215e02ac0a188212566134473550afa3da0a146df886f01aa4aca853c4270baa17642ed856f214d0fb6183868b010601cc02c91f71da210d41f690af1bce1c043c986870156063c9544de7886a0eac1f3851b091e01646f3835f06ca45648cd83b6a2b301fc1fb50af85123a026f3c43525490fb6345830723ee3b4421a808307ce146428e851b091e01cc02c90af07da379c2ba91591cea0a148a280ab031e38aa6f3c059060e020c1f3851b091e146428e868b075647dc76890af07da10d42ff86070b2a01cc6f39180a2b30eac324919b0aea01fc1fb8e6d0052474a853c3b7214e113a1f6c43507561a0c34387a30f261c6c380844b07620edc1fc835f07da466a857c68b060e47dc768843501060f9c28c851d0a36123c039805906ca0ec437e87010f461e4c38d868708960f7c8578de7828602ac13f8289251d0c1e1f380bf0c921a2c041843f25420f9c05f86490d160c1c76483dd86920d5475743078d16020c21d8de7060e3b148ac8eaa860f0c1c345808308863b441ee91ad8c9247e2183c30707b9379e345808307ba10ec05f83e70c92379c94b8083088617fc21f86070b2a1a2c76880bf07ce19242d28c6f0aea48426f3c68b0106110c76883dd050a10ec21180bf00e60f9c02c8649028602ac34387930e021aec94781df0aea4a6c116928d1d890f7634583dd23da379c74743dd8d16020c2218ed1087610fc211807300b2181c2ff859524be4adc95a83dd22963a3c7369145051249d48d6866487bb1a2c6e383dd228a063c6d952b58c9a192c04083fd083a4ad295bd19b23014ad63248c52a4bf1a2c0418423017e01cc1f386490286050492f867b07ba452c747834906aa3a321eec68b0106110c768843b084636fc1ee8dbaa4bf1a2c04184431da210ec2118e951cfa0f7614483dc8cf700bc1b283fd010e19f433d87930f4a1c0438e92348d17020c1f3868b019a497c94952b1887e3b7292fc0830d16032c06280cd1bae01e493b830901860f9c02f83ab24be146495992b107e6390c206852f07b14ace14780c0a4bf020c21d925ea56347dc490cee31dd6169449052779bae452c74b525f8d16033406280830c9249947718dd722963a5c18491f98b4a31da8cec69d0d8e497a490c3ab0c0e17fc32491f91d011a2e3458921233a020c21d91f707b64ac28cec92101061a2c21a84271dd610ec8fb4db780fe0fdc1b583f30c960a3c06080d503ad2486345807f010610ec1fb83e70a320fcc1fc835f0a36123c490828300e6065402c80ab0d061e8c38d86870f261c0493b851d08964672345c08307ce36dc34592b5256548ae14e922aa56b020c6db868b084a0f9c949d16d1db936de4908283032a020c03983e700b202ac34287a50d3a1b1c6db929324be4aca949cdb725254ace8b68edaa4af0f9c92b52af851e372c2ea85db089d4a4e04183e724ae0a4c93683e7235e495a939c51d089549b621f84431dc136de490828300e6065402c80ab0d0e1e4c38086850f4a0c2404183e71b6e146c24783b122331b1c34e80730022004c0a38dff8656092a6dbc921050601cc0ca805901561a143d2869d0d8e36dc92f92930d0e1e4c3808309017e3b8c88c824b04c202cc05f8073032a016405586890efa1ba434387930e021a143d2869d0d061e8c38d8dff24e64a526ffc0b3017e01cc008814702ba37fc1598e3f0bb649b486452939b6e16ec1d58921050601cc0ca805901561a143d286c70d3a0c24412925f86120a0c0ca807324bd45d614e91749b6f24841418073032a016405586830f461c6c04183e725260a3c6db8ee70886175428c85db1dc649b628e844e9b6f24841418073032a016405586870f261c0434287a50d8e1a7434187a30e360c2404183e70c920f846db929b246a0ec42b783f907be0ff4247926d1042093c28d82610166110c04d8de0a527020c94983511dcd4a4e490828300e6065402c80ab0d0e1e4c38086850f4a1b1c34e86830f461c6c184808307c236dc1f38059246a0ec41ef848f04a2146c0ef84431d1136de1f380591b6e49962218eeaa46b01641d8923508952486041892107b649949499287255e4ac688a842b23394abe21a84271dd54a4e1ed91a7084e3a5a932c43b00fe0fdc014864923a6499293bc059076149961f3843b0a32147403f83f706be0fcc1fc83db234e4a9437e87a30e36112c74b492181060f9c1a8926512420a2c0ca808300e60f9c02c80ab0d061a1c34487a30f261df438d87010dd24a4c8f68e9524ee48861b2922125494ab622792350761) (ReplayFast.packedGroup 6 0xf9c1ee4dc39b86019c05c864905220f9c1a483551c62126c7534e319c62451432685371ca64492718c3e7052219241a48355228a38c2729c0831cc1370e03383e7052219241a48355228a370c0c78e309b87370c03383470c920a441f3834906aa394c7384e618a4634fa729c3e700ce0a44324834d05ae0d241aa834f228a01cc02c82890aea02ac7308683047e1e8c7188e530d4e3aec8f581bc9b870f9c03382910c920d241aa8dc31d5d39868b280aa9b87019c8a284431c061104324829107ce0d241aa8dc31d4d380e0cb818f1c91370e033864905220f9c1a483551ce2110c033864905220f9c1a483551d6e019c21e864905220f9c1a4835500e6380c1408def1d560d9494d864905220f9c1a48355010601cc37f87a50e160f8c1fe8e8d2296370a701c3e7052219241a682d700b202ac34186870f461e4c38d87010d76380c94a80130459380e2dd9145052208162b785d12432176c911406780ce0814764485580fa48fc42a4de79da23b4c73a43ad9da20d942ba917c840b019c04183e7040a108c1d691f7252610d477543ad88460eb490d8ef1086a10c492e928c875b108c8fb4205840a019c1d6819500e601641f391f7224202ac34387930e02380c6f392929c070f9c28d848f00b2493c92b43ad8106181c2ff843f08864994958926b1d0108160338e81032a01cc02c8067040a47dc89080ab010619241d68eeb24fe43441d5819500e63ba470191a7051a48ca701c08307ce216470180c1051a3a5a701c1390c9a035406d92771c86061c358c16124cd0eb6890808307ce181c2ff8595251a497c34287a50d8e1a740ca808300e639ea102c19500ce020c03980590c9202e405f83ad224202ac34187a30cf219b43588e8118d20c2474b927704ba097c12d802f1cc2006c01281d904c208fc91c8205010a03e40ae810d1c0539ee918830903be0f866ff814a875b02fc0ca806700e6016421e84411dc63a0476e8365050e02ac34387930e0237bc1d9406787c20eb473a806701060f9c73d91f71da242bc769c6070bfe0eac9354e7b810601cc21f844308763b0c7688ec50aea0d9494d923d0dfe373e3d2870a875b0eb41f0c423084e10ac21291f722290eb603383e7075a47dc890916d07c11c1e03e828d01810f861f3851b091e47dc039819500b202ac34387930e021c1c34287a50e161b1c34e86830f461c6c33685190a3a39ec770844b07f20f8476d8dbb80fe0fca1f0c08300e60f841fe83e91b9e452c749470780b2493a1d6c19500ce020c0398059087e110c21d912101561a0c34286870f461e943c9871b0e161c041d68e7b1cfa3a241b28dbb24690eb6039819500b202ac34287a50e161b1c34e86830f4619b4221843f0876020c1d68edb0e0e0f841f143ad80e6065402c80ab0d0e1e4c38086850f4a1a7404183e7075a0c24912814c875b01cc0ca805901561a1c3c9870124624a0c2ba825d0cbe4a6c11f8e5c80cf020c0398059075a496c72d80671d9e3b0c0cb90d11d8a47dc8908ed101561a143d2870b242648f272dc429084a45a2033c19524b60eb4041807307ce016432491f7224202ac344877d0e9e4a340338e8718d2216428483090a4639b4715828d078b036c060406780e6065402c80ab01061924033927f21a21a243be874f0d0a1e943858195010601cc1f392311dde142428f83c5051a48cc94883e3088e35221e2d1a71d320f8c1e283fb1d21019e34287a50d3a1a0c3d1866d032a020c03983e700b2001c008806700d205340a4823f061205749218e5b01b63b4a946c6070bfe192477085951a8a31a46a385bd06123524749828d252149d606d81d0a4b70eb4041807300b2108c76c8ecf1d86065c86884411d8a448476880ab0d0a1e9434e870b247a00440a6831f029148f61f483e31d1e0ff48a58dc6a42743447628363078e3afa76cc0831db13bbe7728e9b07c6452c1fe8ddc9db3192492d4ed386b6073a72dc64d0a6e484c0da8d3e8e0f0a1c05980b900e60fe41fd83fd1da6373c8a5804f1d2648f404d43e1832a01cc02c800707c201a4749823f04ba396a1d6c0830c0e17fc1d5870723ee16541d68e7524be3b421d6c70723ee4484213807307ce01640ca80ab0d0e1e4c380924f091e0eb403f83f7004e048a1d6c6870f261c0434287a50e1617fc1d586070b2a109c0418073075a4a5476c919b0aea0f8c6ddc3e907fa39b48a58dba9db3109c04185ff0756181c2ca83ad0d0a1e9438580731de23b9c24883e31dde0fec1e88ed8875b0eb46a2524f87560ec41db835f06ca45648cd8ee68e0f0eac04186070bfe1c1c7678e75032e493c768926b8b2a497e2ba8d44a49f02fc213808300e6016421e8ec506ca493c6f7929aa49f1bfc38087a50f261c2c34383e301560ff41408e399b8e452c7474707884e0eac03983e700b206543839121088a02ac34186850f461e9438d869d249e123c92f80b902464724013851d1c71497e04183e70d15493e34387930e021a143d2869d0d061e8c38d866d032a02cc05c8427010601cc1f3805907620edc1af800700220fd4033814d02920fe4184815d089648c428e81b50aea07447154707832a02fc05c842700e60f9c02c86490e0e123c92f80ab05060a1c736825f004a048a8e4c0b30c1617fc09381d506b60bca383c43d032a02fc05c842700e6)) (q (ReplayFast.packedGroup 6 0x56e181806707ce192416c82db00fe43441fb8e1b004e056a16dc2d91b964484181912300ce47041f380591c36388c7078e1d10aa01dc218807d04ba452c1469291093638346d7867b03b608fc06282190b7a2b1a16ccdcb22420c0c03383e700b2192440c851b091e37bc1ed807f07e60fdc1fc8029004e0d7c1b5910f1c32388c7079197006a10d41dc86fd0dfe1c143d187a50ea21bcc32d86bd07160e248e980672382150402c91611c22077c8b991a5002a08fc16d82d908ae46426f7c30307ce206428d848f1b96448489183ab0d6e019c02c8e231c1e387442a857506ca09741dc8e0d0e0a076c11f87510d7a089a40cc5ff1b96181c1d5859522420c0c03383e700b219ec40c83db00fe0fdc013835f221e388c8cb8435076621a438087930d0e381c05548199032372c033867b2242448c06683ab0d6e019c7118e0f1c3a15d41f44db78c9a19246db485580ce49a2181c3031033019c42a43039b96019c18188190cf637ec8f692271bdd37ee0338303103219ec6e591211bdd206605f80b923820f9c936849b087620642d28eda9bdf448c0668423017e02e403391c100b2192470d8e2321a246d470e825d2296096c03b8e0d1b5e0984055803307fa461c04443039b96448c18146599d3a15d47364303819a108c05980bf00ce470402c8e23051619648f691611c2246d421d867b01561a0c34487a30efa1c6c3748303254d19660338e2305160eac06684232382181c2ff85951c1e15d432c91b5087637bc6a2465980ce016412e914b1c1a36bc11f86589bdf019c7118e0f0aea0eac2ff86070b2a0a2c066842300b219ec2228e2110d202ac34186870f461e4c38d870122e1372e7188293235e019c6f78dcb10a937be03384411bf5372e033843d1b96448c72991ed00ce110c33d84231c0e0a4c70882831bdd394e033843d1b96019c221867b084602e414983e70c92394c0ad802504be396c1418e7b850e39b272dce07052637ba729c067088619ec2118e070526383c1438def9bde0fa2718c067237136de03d914302b6038c6db80c09c0f019c1f380cb018a03347218dd722a6387a6fdd1231c35372e8918e1c9b6f035406d818a9a8745343364855a246387a40cc06707ce192470d8e9322de056a33dc199224638821f4c05900ee199494d40839cea3b4430385ff0b2a3b0c2ba8d4280cf020c033893900c62ab209dc2d7024d019e1f3806723da0a3c09d842307d221549168dcb2436206476884310cf5206690d808307ce19246fd83091dba206424d485587d2108c21684330cf73ba47718db70a310fa621184270856109472d91150a3248ac6db8eda878b3a5c9408ec88277019c14783e70c92455409d430588863ba209dc13b1db23b2209dc067051e020c03983e70c920c141e28195214e451406d8dc30182146c253807900fe20647618dc71d8a04ec33d43c5878a019c1f3828f0c9245521e2c30500ce0a3c04183e707d20f148ba8e071da23b3c76190d1093621547624e07851e47b404183e70c9237ec28d851924ae36dc703830918ce20642d2849b1db5381e2538e929bf7192476f8e9b1de2434418492531dc90f160398059060a019c14783e9249a02ac34187a30e3647b40418649078a39ec72943c5860a019c14791ed01060f9c324922b255e3b0c7498523061238f440c83c487d30c1403391ed010601cc1f3805907d237ec8b580ab0d0a1e943858e071d1e3b4476783070a3236dc7624e078d0e1e4c38086850f4a1c2c34e806723da020c03983e700b23a0428d8519091e36dc1d88e310022381a740c08300e63bc474d9117060e3b926fdd17500cd0fa61828067051e47b4041807300b20fa48b580ab0d0a1e943858e7b1d1e3b441838ec500fe37ea73dc30500ce0a3c04183e71cf6036c42c80c09cf71a243be874f00ce47b4041864918d2142418485231c590fa6033828f235e0c16033828f07ce19248aa8304860f0d941f44305860a019c8f683070106192476c8e539d1e3b0c76890d124923b126ffce9b087e3a4a182c30700ce020c03983e700b20c140ca8dc31da210ec7628365247a1c343c987011bfd0c1603391ed060e45ac041807300b202ac18286850f4a1c2c7298ecf1da210ec76283652479394e03391ed060e45ac039805901561a243be86e90d0e1e4c38086850f4a1b1c34e830501660a3c0418e5306120534008800f252a092c2b7826124e1394e8f68e9b087638c6344877d0dd21a1c3c987010d061e8c38d91ed2462488474a4305860e019c03983e700b202ac34387930e020c146ffcdff1d410c161d584f9088a02cc041864924fe019c14783049bff0a3c17491c3047600942b78129091e0eda183c06723da020c0398059088611046e183071d863a4c184828301561a143d2869d0d8e052c0a6800f1bfd370e0ca81971d9d0f7632681af0a4614dc69f4307860e019c8f68e8d1d42020c9404307887a110c0598067051e47b4039805907ba0c1c0558dc306b647ea6e1ce35050638b21eec06723da020c03980590c9a06bc29b8307015634fc2918ecf05063a6a183c067051e0c1c2b782e904750c1e34387930e021a143d2869d25364a541838ec480cf0f9c03383dd0846370c8fb8347243610d48c94dc38846109c9088e5a87bb0f746e1806707ce48447184dc39b860f7603386490522) (q (ReplayFast.packedGroup 6 0x362c8a581870d6235da041c0030356067404183cf0c9a14dc033852d1b4e367c7308d808497193429b80670c9214b46d38d9f1b0208162918c648107000c1028ec51cea02f48fb8ed11d8615d42ff86070b2a19340ce92511c6a138404185a51d1e38e48a58161030e27fa102c003040a02f48fb8ee7233617fc30385950c9a06744128d450612050474a8a1d2296061a102c003017a47dc05d80b50c9206ac1d6824b07c2196474d40038006019c1f98d7c8007000c03383f31b25000e03982050c92000c03e828d04b609848a5825d032a0fcc03383031b350fce001807d0c920a341f0c3e104bd0c0e0338da90862362402d830287c3036418243ad8bfe181c2ca80671b1236a46cc852d24bd0816324800300fa0a3412f8067075a02cc10283051af9081600183ad088202cc324807d051a097c0338205060a364a1d6c28d25221752102c073040a000c03e828d0c92096c130914b04ba45dc85583ad23ee02cc1e2c64900fa0a34182825e875b019c1818d9a860b006c036430380ce36246cf8d851aee0a1c01c83fd01920b6e8f980888007181c2ff86490006081493481951b863b1473a8e8f1da245b42d285951d86020c2ba814318dd08161028e1706a219ea102c3511b85000e32682db040a49a4182800301b20eb48b683030d160f148ca430385b608149348003075a45b41d5830307c23b149228ed10b4a3b3c71a864d0a6e3b242918d3c87c345b41d5926922c20c241f083f3253245a21f9c30922da0eac32484310b4a207463384e1233a39243d286850156033c8c943e1a2da0eac9379280875b0c141d683c50d2643021e2c60b0bfe141a1d6c5ff0c0e165418280d90c920eb47628e751d863b446f385750b4a31bc0a08a1922c601b21d6c309104a193412585192302146a125c3090c9247e42848ef08007081416d830500061a2c1df83050d16111428786bc80070b6c1028423060645841e2916d22ee000c7628e7d1db6143477383090aea02ac34286870f4a1e4c88c91cc800708148b082db060a0f148b6917709f2108c18180031cea3b0c1f983ac800745dc21180b30c920c24125800318ce169472580cf01561a143d2869d0d8e49f40a5424b9242464a001c3090bfe181c2ca91770846192400185a5233a31bc3d286850156033c71585751c79000e21180b31d12392c0ef80cf01561a143d2869d0d8e092c128826107be446c0a3800301be46247048de1009644ea1e2c3c51d8a3b941849298878b193429b842306060f147678e871de23924774805b019e47c48ce43c589c20f149408e351da2148c2d28d3c860b019c30385ff0c9236246c98d9b1b520c242d28c670a5a45b42ca91b31b3108168fb820501b6019c30585ff0c12110c22083051afa1a2c25483e10a0f0d6c17983e787ce0482182c4410886081406d80670bfe182428383051b4e1a2c25483e106b63ada283c0db00ce17fc3048d9b0d1612a48c283e189a20752182c423040a0b6c181916109c20c143d2874d07c21a2c24785070a3a1af685c8693a2c642d2345c12307cf006485a43e189c2019c324927f1b250c1627084410886108c385830507c23b24761836507c60ff41fb8dc687c3110c1f343058d8e1a74270806707c2364a102c303060a387c70580cf040a47da182d1f705b60c0c221820507e614342848e49019e0c12286cee3019e38fa284c3090c92138463443f39d92033c71a43e78d8e1a7427083e186120f9c1f043b980ce36040678d9e85b70c0c8b080671b163a547088e6d00b60fcc74e843105b61a4c3458e951d3a10c4736805b0d0e1a243c9877d0e021d3c28483b91d3514260338d8b1d2a3a742188e1109c21964284850d127212d41e68e988d27019c6c58e951d3a10c4736805b06061a4c345c0ab0d163a5a32cc6070bfe3a4c2ca865924b11a4e74e84311cda016c34386890f261df4380874f0d2610c427085090a1a147424791c885b73a541f98e9d086239b402d80671b160364708830322c238b416d86bd0156031c8948dbe8d7b3a742188e6d00b61a1c3c987010d7a0ee68b6851b1d26123c1b2865907711af674e84311d3613846fb42db9c5a3a5474e84311cda016c18182db01561aee0678e9685b73a742188e6d00b61a1c3c9870105b61a4e6ff83650cb20eca16dc6890efa1d3c34287a50d3a10c474784e105b614321f9d1f71d2a3a5c2128e6d00b6019c6c5830322c2110c22083f301561a2e0648dbf07ef010c89d43f39d2a3a4c1b28e111d36138421280671b16458434287a50e160f8c1fd83fd1d2236fc024913a86070c0c14182811ce90c0e73d8e8e840b11048bb84430846458405586830d0a1a1c34487a30f4a1e4c3be871b0d3a1aec3748303040a02cc1f6c29323f50f9e00781df029a39f42708e86840b110c0598067040a0b5c1f383ed1af90f9e059806707ce364c1f6c06d003204821f3c0b300ce048400c83ed00da14b2102c34f088245dc221842307ce48dc7078e1f040a38821f3c44122ee110c2118e751d923b3c102c2930b76077c102822c86071a243be874f0d0a1e9434e84231d1e3a547088e971d3638b427085230a0e0b6e247868a82b71df4349406782b6019c1f3864905220d241aa8e1485b3161411b415b80ce46e46e583e70c9a192c181815b23da0a3c6db885500fe0fcc1fb928b2565) (ReplayFast.packedGroup 6 0xf921d8c05d07610ede02e83b6829701cc0a5422980b608a2116c05b0459089e02d82268457016c11543e380ee0f8a043c071010d1d86223840284a301d4128475b8f361e3a3acc79b0ed91cd63cd87348ea31e6c3b047138f4e1c4a32ec7930cb91cf63c9873c8d231e4c34847098f46491a32bc7a30cad1bc63d187088ddf1bc437746d78de21b5a361c6f10d851a6637886988e9f1d6c3ac47498eb61d2239bc75b0e6d1cb63ad872c8e331d6c38c474d8f121dda39fc7890edd1c5e3c487168e471e243b146e18f521b82388c7a90ee11c3e3d487688ddb1bb43c0470b8dda1c8a37dc6ed0df519863a886608e031d443bf46b58ea21ad2196c77d06591bf63be874e8deb1df439f46ad8efa1ab232dc7a50cb51b8e3d286f48be71e442f946e18f1617ca196c6e106591986371832c802b198400a465d8cba005232dc65b0029195e32b80148dd318ac88446cb80fa437a363c05121a5027e03c809e813701e404d43f180fe0fc21fac07f07e9097e03e825e84af01f412b425980fa0962188c6490621121e30c8486813301e404c409780f2025a04ec079013915b630b856c891b186424644898c321222242c6190909122e30c848a8c8f185432343178c920c5a189c64906250c3e324830e82ab01ec0aa415380f6054a0acc07b02b102ae1ed80aa87bb01f41ee46bd80ce467a35dc0671b511ade0338da68d63019c6d1469d80ce367a34dc0671b351a4e0338d948d1b019c6c5468980ce3612343c0671b01140e0338d7a87cf019c6be43e1826206fa1e2c19d226d0d460ce8120867706741f342db8b6e105a125c503242e0cea124c1a10a5e0742055d1230d2603641e28693000645141fb80ab0c9a061c06c864922ce378c8e240ab800617fc0d491450c9a181c3258187015645b41a88595068e49a42d28e6d1c5a36fc74981610aea27fc1ef841d13b502ae3268003228a061c34980d90c9602ac7058e211b5e107470f85370a460ff416d89d6815719340019145030e1a4c06c8649052206a41a480ab0492092c72442498c9a061c06c82490497138416d87cc849302e474d83e10d123772055c003228a380c34980d903520a4403b80c1084609247158e491c5a36cc02d828109c216941a384410496390c71e80ab07fa0d9434683e30d071bb4388424980061a4c0d4869b00061a1c34980d90c9a45140c3864b0c923a348b38de31372092434189748d370a4406c80c1084601dc27083df1d0e3a6c6ee805b0502031c8c4802d00d91a4e343824e8d1317540b082a90f8e1f0a343d20900051a1633c87a30d351a0e1d6827c8cf7166415b43e187c23a6a1f9c02707510f7632491d2849f019c6c74003a246000a102c1ff2135000e102800323da0f749344205849e000c10280671b26035c8f6864b07e5126e1748120849f081400191ed0c96036c343916b0d06093c1f9c0470cf6036c14782b3216a006c34e424f86120a3c0ca91ed22c2019c3248d9b1b520fcc2d281a11042467424d87a51b321a143bd83650d6e019c6cf80c91aee19246d485a5104210c406d828f0c9a17dc3048509055e0adc13085db049e1724365856f0ea208dc387801b00520f941fc83fb013236540bd859d07a2121c1d44683840a036c00191ed00ce362c8948003040a019c8f68d8b008e036c147864b0d06000c8f6820506b63a32343c3dd00051a0e13e82ae8cb30674060450d80520ea2284c06706b6363a1eec28f0b0a482a181c1e1042908161028ec5000647b474783031da216940338d931c6a19343258ec907ae0f54766853b082e3afc29283fb19c9081610283dd0cb2019c6cd800306063b9c8f68e95032a45ac14791610d263b8c286842b01561ac4284465980ba196476d450981b20a3c34286890f4a1df436386e923c61a1c90743dd8606000c1ee86830d76028406c91ed22d60a3c34985db0d7a16948ce87a50ef617242b785088d7b44b472546bba3da1aec7164683800647b48b0820506060f740ca916b0d060c2434986bd079e1ade32486b70156017440e85a51dc11af606c828f0d0a1a243d2877d0d8e1ba434382af04c2478c358c1d90d3b166411b4687861203640ca828f055216649384683a3da45ac74e8e9708621a0c1e78e928d0701741b280ab0d061a1c3d187930e361c0434985db25590f760338da900ce47b46c5830923590c0e001828f040a110c8d7424b8496390c0648db28497033c0638dd6840b08147628ecf09c23b3c71a83dd1d910816102800323da3a5471f80671b36193432583f7075a374c0c3827d1cba05841328982840b000c12583031b8647b48b083ad040914261828236840b142434e8e49019e109410245099dd2142474b42058c9a14dc9138649040a1a747788e9b061216940ee881d2356094234ec64d0a6e13842848e611c59092e00191ed0496178c34942058c92393c7338e27061213841024693875a036414791ed0c960acc33dd12904f9092e0338d8b0612092a32cc1ab22d9141e21f859487e7019c6c5852d25010f862d28ef085b7459c6f1425d8d1202aa12dc0432169011e02390b48107134429d40038c92000c05a80bb031a020c70b8e1d1c1e01dc02d8287248249a4711825d2296096c2188e0d1b5e098401c83e105b6031c0ce8e0a87c30ff470f43ad808e4352181c0670c9a14b46d38d812502))))) (q (q (q (ReplayFast.packedGroup 6 0xdac1f8521781be058c0a4521383da08d20a6c4e102994846233920b86f2184a116c2810459482607684a50251045e0ba8116a3f70c845bd51f989a214ca8fbc0e3221947c61bc83f0975b1d343a349e7975a47c444480ff13cd47c607c810112392eb6464899501f62eb28f5c123003e03028f3c237004203028f2c7970ebe157a8f1c6490ca9474e30e8638a39b11843198612a393136c36f45ef8bde0b528e2c5410abd440e2788536868f0d1c39185610bce17bc31d910305a90d1e369879d05aa17ac31d429f868e0a7c2e846d583fe0b5436986d50e461cb42b085ed08e9470638c8764a37318cc2544ea78a823a9c2d351b58b7a151c2d351b387220e7c01543f380320fca3fcc7510f091fae07882d48fd31fa43fc87eaa35f03ec8bb51ad83fa15928d5c0f108e9469e26a915a9d270df474951a5804208d28cfc4d322b51fa618e87e8a33b1cb4239519b80f2007c00b807b022606228cbc72d0be546561ef908ca32713dc20e4fad9f763eb40b08f5a8fd30c6c3f4519180f2005c03e8021042a09f28c4c4d70909461e39186d28f9301e403d87c88ff30c9c3fc518589da132c74851819f6e05847aa47ff8a8215823e4c4f1039a061a3e2c3df0b4d1ee61ef84e48f6312ec87c47ad8f5a1f143d881010f711f1607d80f90ffd1eb63d687c501fe1f228bcc62705bd45de22984b108e945d61ef85aa8f1f01e400f801700f61e3c0c151738ca6061a8b8c57b0c2545be704827ca2db09f48b5c01700420852335c62105be18f433587a0a2d300bc91791e50a59459603c807b0ca6061c1e28188a2c3007c05a8120a2b718ac3234f7982ce057c7bc4f8b82c63e2a8aac6650761454e14a81e9046d1e1e1478786a297013c04d514983de07c430951438c2607c418a4755a11a12cc27d87430eaa14a289ec05b03b6195a89dc0db06b60aba896c575076d44a603b842f0e114496143819922fd44860259118a237147c285511981aa09ac04d511781b6067c060511581b60684060510f851a0962884c28d04d2078c12b50fd8a82426a86fc45509cd435e84c863a8ac715042b150d387fa0fec7af50afa15e0bf2724ce490b5143362ef90c18cce1e72857c62b033e42ba6ffcdff076142be85781d4a17f18ac857c4d321570bdc3234e0d884e38341db50a7805e428e1fe80869de313841f146cd8dda1b32777c05102253bae33c80849dd30a4415747c3807e1f0a773c07d052e0302772c65b0cdd3b8e02a8ee18ad6085276fc05500553b762ab8edb8c62184a04fc56d0b6616d404f4ed9834603a40944ed384f20ae606a809a85630ae405882b082fb0d740be86549da30cf4162830e9d9f13dc04a818a869b0a441a64ecd8886428a764cb7f064e2c2271ec32f1c793b1629f85609d87114c25684749d7f14fc8c849bb865226ea75dc4ed0ca93ade2768484822f038c0a94111822e00640884eaf872e1232755c29706953a9e2af8ea18ea21dd274ec7270ebe157c2f684729d37185c32a4e9987363a5e23084889d2b0e6c2464e938e5211ca748c461090d3a3e1d0856c9d1b12ac2994e89839a0d72743c7550a4d3a0603980771c62115487e87449cfb1b8c38e4e7b8f2e18f273ac5550aa600aa736c4b908e60df42104e6785464a22730c5f50ca939760e581c50181396e26b85329ca701dc0388e429c9f01dc03a8e349c9718e4724c7990ee9390e22384049c7f38e43a24e3d835e0d7271cc7990c7938d62a085aa9c6311542754e2d852e0c348db4e2b80f2034c0604e278032083a354c1bd0d520212710c04f0131387e6dd915906d6075a70cc0510429385e8cc86fe9c2b0ecc706cd4300d1382e0b380849c13185c10a4e0789e2062a701c035076637fe6a1922e9bf7010c04c4df78346055a6f7c5b7083d379e05980b10ba9378e0d181209bc3032401d84010111377633680689baf06741ac81d48b1f00cc034458d8b1a163c3094dd38ab6184a6e5c6190ca9371e03c81889b8713d432a4dbf87ee060a1b9c37506e6184a6dbc075050645226d9c75b0e8a13926d7d1350449248649082289b5310fc1e14da788521c226d1c02f080248bc6cfd1e5010d366e02890ce9b3306ac0904d95a24e364e00c806c9b1f06a4148913c9b170a4c2f182b29b1310ac9314d8584ee19526c0c28522fd35f62d786549af70d246bbc34b19cb0b1418a4c6f8b6209f24bac1ad12e9319e26684610dbd3196292844a93af0d841d849b981c204a2354d1990d511f1e22187c692eb0a7c85f4921a2f20eda42ac401010d20962798486903b14940df48198e1249e433691fd00d2001c1d847d38c2a19523e6c7090fa51f1e14f85d68f8711c408347a982ba04323d3c36907851e9627986548f4719c4034479b86c20eca39bc7370be51e4e018818f245e19cc356915b05ed0dbe0bf865486db0dbc1b686128f23065c384478f82261e2e27a81868f13048c3c0c63305e51dfe8bc83b28433016c10c477d818e46221f4c42d07d1198e02e86628ef701d48f14777819a112a3b8c42924450c1e03b83068edf01748d2476d80e2479a3b4c05121991d8e32490d68a5b01c4951406780ce14b2034c05900d1019602c8064828f01cc0a3422580b60892044c0710111093603a824c829301cc0a4414d80e605321dac05d07690ece02e83b2810b01c404243e580ee) (ReplayFast.packedGroup 6 0x115471890f708e54abe74e8796a55b015410a52ab85524a8e9519292a5530ca44e552a78a8208123a9c7410ea54a9600e8214a5470ca44eac32113a94a860ff8346a53b0c645bf52998b7a34625bcc6390c3e2f0a4dec9bd16f14a5e26e8532a52b266c1928b90a527267c1928b94a50f0e9493bc20d0ad949c60cd81ce905b20b43ba526ba4d60ca419089c8a4d7264c1928b88a4b30ca44f55257851a0ada91ac1b511f526565c583251329271691a83290642271291ac98d064a2e0a919c999064a2e3a912c1bb10f1488e5bd831f1335485e2598916a4073f0c7fb85231ff126f619489bca3ff0c8419489cea3db0a642ea51cd8c422d9a8c4c3250632261a848d09116cd45be17c8eb096f32de418f8998a2af03349124089806602226dbc1951b6d44b60669276a24b10f48ac46658866199288dc64f22dd445e0669234a1270d8c9114f9b80b644921f0c0cb07c13e36214911a9c1b03347064ee5850647fa1f4c0cd07d1375e06d8dd69c47016c92c414d832e053270ec6192399386e21a912c90ab032442a4e118522445a705c0371c15368e0648da28ef70a0c3bd4771819e1dc2183c42d060d1dbe142876e8edb00bc3b64e0f89da46226f1c05524e10f8e21283e29b2b069c0aa4871806e495a415c4f71dc920a614992028fe7067409147ef8352455a3f6c0e9242d1f7e0748de28faf03646ca452d818a14b20acc07300ee38748688e1b00ea38448f68e0f250e388c30385ff0fbd055e3248159004e055c05e9159034a000a2bfc57f24d509ce20882730fad1f762d885af0fba02cc3f747dd8b5e36ea3ebc7ed10e2026a3a4c749101620a43ee87d70fe601c403a807704da3e6a3ebc8290fba01c403b85b10b5a202c3eb82111f211f5e2d685b10fad1f76405874910561f743f94e5386d6122a3eec5ad10161d2441588290fba0fe403880751ca636ec05f825900520fd2729c2110fae3e32438c01b003a096405f83f090b715d49194829901609e419387f68fdf20a404d47d78fae07fc0fd87ee905716c44384829803a0fd2413c6531cb51fb605880b304b200a41f847e188860a6406047d78fc208043eb47df8aea165443447d5888e149a3a4c80b0e9221b23e8c3290fa119a68bb866921251f3e3f885b510c11d263ee807700e20c9c19483210fee16d43f687790e32394c20387490f9e0e143ea86531056396c4134749864e0c843fb85b50fda1de43a4807300ee13e43ef84e910511fb672788668fbf1f7419383290fee16d403b80710eea1de43a887191ca61f7c20347d58faa217a3efc7d510b6150494687de8fab194c3f687d5070a073442684d70a7520b63cc863a8f9f1f3c416885b2523073488147ed8fee16d443347dd8fba16d42d987ec8fbb1f7441d85b7064e1fba3f9c3270fe51fb619387ec8fbb0c9c94885b7107e393c2a087750ea24a343ee52918fe2393c2a087750ea24a343eb528f858a0bca8bbc0ff22ed4a360ff8560a51746e41e24e3f9c7e4232944c4cd09094a0e2f385aa9cd70a3c11d4dff804a006410a400d9cd600040068dfea5031c2400683b0a1831784860863ea15f0d5c85743b586c20ed22e9c43d0532174a919c005246508b60ef822ca00f014408a4563870a158a7c5c32906562b8a7bdcf7b1f16401a93fc4ed090d49f6311861f1add49ee06d8538a2173b142b0854119d51d8e18a82690ec5128e251910aa4ef14942274dfb81a237ea859c045216549c6134856b03c6084a4bcc61306da25962ac802a87c70d8c1fd83e28d9707a4365495792ae25944b681ff12f125960fd81fd1329255e4ab896504022562937c2af0b620ada936c0db039e075415782b70d3713c434d42f180fe0bc417681ed0c260de401545d183520d2a2e7c5cf017e1742935c6010bf2181c30681ed24d30a3c11b4e7d880200ec064842706c239f44eb86ff22f61b8c38f83890976112a73ec4010076032425884b5071239f42254d0d896212d425b8d0c8ccb01cc02e8491032e19944eb5267a2f60ec28f2c61d0a7e479431d4f759eea18ea386c5750e19499627b818aa4c713cc245525f841e15b2354c0c70d513dee0b3815f1ef549762058654a4b719542f282b2a4af059c92b525980ea077c32d5257818e021a342c03f0d0935f62778d7ca4a71834245525189e61184245524f8f3a18fa8c5c61f0c7940560ef8218a00740540b08f989e8f0a048c5469b8b621952055c0ab0d353c067a383ff1e013e1631c8f758dc21e523bec0730ef93c16782900302c63e12782c16702be3dd277ac4130ca93b962db80950841385670a8f071de605847824e159c2a3bdc0b18f129c2b059c0af8ef480273b9491740058026001470a524d87f20ea2924c53f0abd491e336914d0761491670b8086a487179432a4e0386c2380a920c6730dea131291fc6e3071148e691c90e2a47b09a415752398e621d4a3d2c5af0f4943be229923721de438a91bc0ff1d8548d6339870324f60ec2919c663044d48c6306861103e548b612f82c50621485e0d1849f02451a16064819702c6138442a8685242d1c3614482268113031421784e106c60ffc1f1870d0d0619c437b868100d20e2c0fe8088a457044c086922789ea1212912c44b0f471e8c38f5223884a0fec1f183890dee1c32910c1e904da1b2a2ecc0b30162176290dc40d2433)) (q (ReplayFast.packedGroup 6 0x27569b883f50652099c30c89d509ea0c8492f93738b62478a92fd25f26914dc613393238b5e4c8a9b4c2c51c394ad605e84ed25693e2e7c5899c93030ca44c0535983fa29429a3d0990c714d0657b8621040a28ea99cc62f0c254bf60fd8aaea56b02cc95a525f8b5a497a97dc5ad07ea0aa492f4e8d8182096419f830e84cf3a341338bb7055246761938b289d1b099c64983211d1944160ff8e50a1af435c8e24e3f896638fa746c267176d2b7e9a38ade961746743b2497192e22c2a515c20103fe28aa585cb0b268125c6190832912e12c6e27b91048fbb0e14958440782f209f2133c4070fba16c41338b1a9cdb0c9c194897c96372c6c1948e6c96374cec97d4267880e16c42d786530fba16b429984ab07b6099c193832106522c6c948898284cf2e945ed8ae517920e1413347dd8b42101c2d892f7080e16c43ee85ad0b5e194c1ed93591b7602fc1fa802904b24ce49b08ed126864b649b58e8d09720c9c57b862125f94d665f58ba517b62f4c5728bc9070a12e4133c45508e6099c3958e350e46098c2b1533986524ce2998c0ff08e94bee4cc8adf25224d1a736cbe514424a449864407880e39b497bcbe525570c9c5a64e6d880e0aa46bbd30d17c91e66324909c880f16843cc84070c2e35dc92f83f509de478a6bbc61723c613c42778dbb07ea02fc05e802706f20dac1548d7704d215b2203c79926b2101c9558e6c96330c8458c52ab9d1a440c0e6930e9d1b0c9c4c14e6d880e1e649ac899f25224bea203c799080e39b427792f7255539b615493070b320c846418cbd26623302203d35907b6267c5ed8bc909e2478c2fe84071cda20ac299831506fa12ac09c92b0880f2f2422a83db174a3a3420347998b3a1e62654c32119051e669ac8ca90f324da27c2c2bd1f094dbe1c28e9c9dcf07f484d47999dce4d0c3cc936b864e2d423ccc45507b64dac3cc92d9864e2cf23ccc4b9064e260c27b91e30bfa4b643a2879923a616645a452d9897238c409c933d06222bdc19792d8a6d74db41938b3d163e12e49b5536d864e2d1a9a1c327166d3b9e4cf8bdb17922fac5e9845509724dac5d290e109ee478c2fe8ee70e8a1e648e9859917bd3b9e25c8bc921a20f6c718908d02722f0c87283150622091c365833f1dce38d421e8775264a1e649a1536b870a4cfe99f872b08e54da6654936096330c9c58c536786420c9c587536586462b8a9b1cb8706462b5a9b0d2fb261f0c84987535f9af643b2987c32716354bee5728323172932a615492fb26be4c1c955809526c20c849878ca8a6bf0f6c983935f26c30c84659535fa62a12e41908ca91906115420352fba6b20f6c4cf8bdb17922fac5e984550972101c5d2809525f5101e1c284730e561c8c38b874d0ac6101c71a81f50102091c13e4fd39f8a3f4c2ba8fcaa6b30ca49ac535d81a6025a9adc0fb11a54d669ac82a926714d660ae93589aef05546bb5359a5562c2a6bbcd7706252636569832b13194d5e1238e34a66f4cdc3b25355858a3b4419e862d05ea1b2c179535383fe28ea133c38504cd4d4631682f505e51c3e3878794a69f14fc30e909aa69b0af431286e0a69707f45214b4b96960c9c5f15349864e2c4a9a3c323171d4d1631783c109514d0e8e98bde92e30c9c4b8534192da0c8c4c4533f8e4647124c0c3271301482e1bb920aa4bf00a400e925ea6730cac5724b0b864a4ce24b9c32712e51de619083271615099e3ba87790ea21c642b18267080d4cf6162833d06214cee1958ade962b0c9c58a533986562b3a730ce610b29497e1bc836b24bd4cde3968478a4b349645d85335975e4cce19489e893bb0ca44ee5331870a4792997c1ff12b943661c290d89aef05546bb532d8336067c1894807a57e201a995c59710d14ca61ad806d049d4c9e0db81b312754c963178594a64713cc990c61923c54c7e03f908f090a121c1b5810900554b6615e866aa52b4b6494a50a191a642845b34e5380fe00ac0868e52a46b48d44e5531d817a0d2a87ad0f509d5311e18d8c46a6370a3412f4e878e863a1a61fc31b187d312618d8c4898970c6c6255319863631a298bc32112094c561908cbca6270af416a5311873220aa987c45525f54c361908cc4a5fb115497e530b81fe441a984c32119254c1e1908ccaa60b0c8465452fb89724bec31f530385fe3942736c24717ca39b45db530186fa4712736c4f725ee13dc32487d3012a0f6c5e4845517d613dc5ed8bd30a8216ac3ba87291cd94bfe013801d02254bf631e87970e4e1d0c23a8e3101e204e40c452fb89ee1e5c3938e6ca5f3192474d52f790560f4429952f5a5ea0c6c19489c2a5eb4bc44cf52f389de1f4a978c31f16fd4bbe31784a89eeb151c30e8f74a5db18ac25452eb88ee4ba63968764a5cf165c50e4e4b8c3a392c8da52e58b2e2f7a971d2d317d14b862cb8a1aa5bf183430084a8a5bb068c0748154a5b717c423a52d986520c844e95295933a0c945c949d193a24a5296bc32913d94b5621e85d4a5a70ca451152d18f3218fa967c7970c7d48469089158a59b0ca450e52cb8ee61e0c2ee52c986522812963c329142d4b162a0928ca46707fc76251ffa3fe48ca4e8c32906422742961c19d06b94b065f292bf8652288295ec06d07b14aee19489f0a573040407f8892a56f00ac16684690c254ad60e78536a563) (q (ReplayFast.packedGroup 6 0x2b947c28af6a78f29441938a3a84cf16bc133841709f20f6c27253c5864e2eda120c24116a209041938beaa78716bc21053c1864632429dfd1cb08951d861ef8760978f0c9c5e3524f86fa10625f1cb19178d2c5658a8be28de31bc433c45a98e46493a131c5df0f061d7c3b987ff04c616a284cd0990c7d3e163108f84a77b18e484cd0990ffd4eee25e84af12554ee62d78798a76b1cc43ca530d8c4e4c322f9c627057a17ca986d30d09cd4bee16292fb251d09061208b3d967a0c9c5e95381804a4e029b6d36d171138e603f80c09abf38e46af539f8b4216e29acc20122c94d5615e86270eb52cce09c818484830054746801526c22ccc97b854126aa1854120832715ee22dc15e93590b420c9c97b85410b72478c9cf84f501fe2ca29acc32709ee4d649cfc32726a628ec16a918725194d6607880ff16521b0e2678e9084834bdc9aa8b6726a629443ff87670d860904110859b17bd2cce00a8b331d19439687282b29d1b2d1c1938bda96674d849aa93b51d1a2cca871ced9024a009416692b496674bdc2a093b926b20c9c5998af7116e116415e86270e6e438a9accbc3174a11641ef908d273d3a369b086150f324d547465353a2ca0c9c9ac5165a6a62b92746ced9024a049c8b290e5004a0b3405d80bd1d194ee627d938d064e2cca9dbc4ad21b14ed659b93b3864e2f229d8c4f526e94ebe65e93ad86422f6a2d4c5410b514eae2de8bdea28719248a192b4912f07f444b53678a8e18942de9363844215e2986d30d09292eb65d685a6a6af11dc97491c488070f7c20150fba1f64d269a48b8a95af0c8c1908ad6971f2c545c752b187be0e148ee92b10e5604e43a693570629469e9b3936295bf2c5456f50fb864643ea587c2f7234d1cd622c873494df2c3c0fe8a6ea74f192495a8315004a4e9a39ac4fb0e6a47829d4c37307854e9e014846b22914e969748564a74706140c393a18096044a9cfcbc311a62d9c9c690e2880b148c202482d8c3a20b48da523981da0492293d2390a4d4236986908ca6bf10ec6dd533b88ce184a941c68f0dfd476e22c84fb21c546768f08cd927363402755c3df2369392e18a8eab062100562cf80149c7316f46ac45ad88760fc200ac015179200545f5933b002a2f4c5f285ad097216745d283df17d2392c9724b1f82724d7a2d6c5ad176d1ec607f87b0802b4dac00a93428d93077432e86c923b51fd60f1910e802b4cec0ae919d002a4b621c3c6570de60e2a00ac32709721154180930f163e4e7495583df0fea2bdc15e86211c7218f43cb87270f1a11cc23a854d0a9e1fdc3a2838701ee005494184e50d4213f40a35283864e115484a8b4c963f0c9c25c8455267a3b4409c8247169a2c7c1ef90950e8a1d1c71c874d250546762d6919ca73b0c9c58f539b88aa425276dc6170aa23b6a724ce490c75428658c90a0a72b2c645da47798ef24e521d2d0d10951024627b85b301220e9421053999a1e12fc493539785960c3a9cacad306462e0a9b8c0b526e14e4e03d8b30a72307cc12a80c0a71f01ec01092b484cf099c20b47538c42187461945ad873616b2274c5270ea613a22d6c59f0b594e365e484fb178516b627a937b0b592de62238ba48b5b16b499d8beb16f22ee69c688c7096e2ee25bccbeb17a62de43cb874317ca2f245d29195a32a2f0a9c6c4bf0966230a9c5d2b5030a062400d81c901354e261879387851a03541594b3186220c4c03e937e916b22d425a8b30a70b01ec03e8312a70702b405a81d50f1d4e060a892b48a2b02cc28a537f85960b340154dc780f6371a9bec55503e54be605f80b305654a260c2818901a607521bdc37b00553a1e23084f5251116b696c839b25f24dfc9a184f50b5a12ac2428461064e2ccc25a88b68b5b13d42d68327169a2d445a78b1f26ea111c1ef8e87166516b627a86490b5a4df29bfd2f909ea19242d9937d864e1f4c5a852f987364aac27a937d25f24cec1938b4f166e2c7c22383df1d0e4dec5994e8789f63a1c846537d89ea12ac25984bf090a118449b537b88c24a229bcc13921294dde2288484a6eb11842678484a5f313d42d692f8a6e302ec0d690eca6db0c9c1908b10a6d304e42755365858a0c440a7815102454d7e0d78184a677185c32485b321391cd63a2873521c54c7e1b583f4a5271184949530d8e6a1d12736c1392679186e736861b17c939b6736861b05524c32736c61b25552c561908b14933339b499d8998a60f19249b452ed8652284a30dc5a10c3528be10081ff145d4a4e26792ec8c37186c5f5861b25260aa498352938c364daa850d3651725394e31885590c251d5610081ff1471186e9b883f506ee007401380291b7602fc30d826707b61d541548e5304b23b4494984f5263e2f245e990a10f2e1d0c846935ea5270aa44eacae50656267a3aad37107ea0dac1bb80291b7602f405f82670c32192403f89d50c364dc41fa801d0052099c1ed929309ea4c7c5ca8bc917a6234c0dd875526bf13345e152fb8d960c3a95ac31506220a5c12c461b84ce4ad430d4e5389da4a4472952b5a6460fd40148dbb017e0aa412c8ed125f60aa49b68541064e0aa49a0525f864e0ca44c149d589da14dc95a848b02de19542d8825926bd186e9b883f506f20ddc133861913aa1504190864924be186c3108613058a2ff292fc20514f5) (ReplayFast.packedGroup 6 0x61c0718eeea6770b2488650e3a1c6332a98bc0bd1b76000a980c02b02a22cc293ec63326752d8e93e8b62999b12fc6664b3b86322b3245ac8b516754bde3248928a5b30c6c62952b580f601f418a521180fe4842958c0ad016e0aba8ecc65523b2061a94ec0bf25394aae0d18122a28302ec8a0529d81660aba42ac03b10a94a5e0d2910c9c4f009471351b1830e062c03d913901c646c4029800324230dac01551ab87ea154c1b5856c95fb0c9c57e51a9863a46a214bc29704bd464e2d2824ca27300a4012910d227202f48a1d159000543de17981a90245312e6258321253932a66548ba4a1e302bc9cf46eb85060c2437550e398f60cc461d50bf8c623abc30950bd806248ba61ecb83063630f2855c0ed0c250d2605880af06913abe1638eaea1230b8c3094ee78932184a57ec31b15f93abe164802a9d2717a42394c3f987e2e22479cce707be34fa20bc8f3082d392e27a908f005604242434a678636299a70fc3211749335666a8c589bdf02548c94d1d920a03fc6494d03927213ec49b400d80ba003267bc05302253126624832106322df2624cc491725335618d8bb69897312c5ca4c9d8c5a3272072c0e501ce184a64ec2c905e532460cf8348990b13dc6f74c1785fe0bca5f1c0e3030d2ec6322907496c718746994b5384422d4a5a5c4d319912c9e98b88d2925313c432a4417882e3242479c8f3095e23cc25e88f4904f209c25784bd12512c5600a84f1010612ac878936095bf0a3415948f3990a12dc4794827923212dc67b43eb87d642f220bcc9d0962240a1f5ce1f07d6430a0e2c4bd116d020e00a8083038a135c00a826789e243c20e2c083038a00542788611164e121c16283c50a75072e6cc84a8838b2c9c0418619002a192427886550396099c20b8b15038a209c28d843f0c7e1e5c3af8adf0b5e1232133cb2701060054278826721c5105e30c801509e246142308633082d2b7e9808ade84cf4614133853a966b187c69b4b278106135c00a4ad7848e2b5a20bc4172285072e85085a103952c5600a897989e214ea0e5c1cb2141099e0e2816f1c95072e0e582670c0a0b148554267802a13c40e5808304ce14ec00a84f10c921f4c2dc897926ca0d0c3168619162a4f3a4bcc01509e219244bc87d2962b0e5c94b848d094616be8e783d884cf005404184f10c921f4c0e585b90b5e099c29d4ad787b616aa365c0b1015e0d2a2d7c0151c964dc40e29102882f05bc29d426782de3aba0f8c5410b4d072e00a808309b24282041d2f7002a4d840f882c50a82072c58a808325b107c62a0936103962b5c0f892d9002a4f149d98455256213c41939091267e2e943cb837d0e86099a0f8d381002a1f240e684f11da24cf4365814f054a0ab412c8211003607c49c8811303164a4404d843b0b5e105a56bd3610a82072c56b8b1527922b5c58a801501074ecc0418b1d864e2d9a041c327039a13c40419291178613e48d54b158a824f1496c4ad7a70200540e68ed1067a0a3412c938914df006c0898e068e9b0c845b144d386422fa20e5c1cb0e9a005427890f709a642824dccbb1191923de0e688f68e9b005427893d10e9923de27893cc8e9b0054162860509ba42aa0e5c1cb25562d2c0e592ab0e9a2cd49588b1d064e2e8a3a6c74d03964aac00a8b2709e24f04269c1cd0105072e3a681cb21420054172c1cd09e2020a0e5c01509e2134c878877913722b7c00a919f042218ac2698615002a13c4324853b0a66072c0e2850f24220b940b7817108320df48e287650e5a477456b8a6f170e23dc07f8fce85cb4e3c18892b5062a0b940f89390937342fc00a474d9d264aac3a68d731a964ac467a474d9d264aac58a8cff1a3a33542a089b90272340c77383df212a1d143a3874d1c6a091c7688c1726aa2ed24dcc01509e20c449c5933d067e26e258ad39517c64d2c9588b14a6972c741918c8095a74d2c56952aba5560052749ce9321ed105e20b8015261b13c40e6924f87a214ea87bd0a1002a07342788d391a46352c229929109f225548d58c3b267a2fac09c90f722ed46ae2298627261a125409c8733030a1c9c8d54bb186422ec28d3cdcf0e393a4e00a84f127a23a4c56f50f7a1ee139a749c015234e1de4927862d08aa13c494b93cd09f20684725851b027205c421d84e708323a4c3a2524f802a469c3bc84550c2a4e9c0a784f1252e4f3428d81710876493c99f51a7802a13c48d393d1839a4f3626e853aa73f02cc28d5341a25e3b12955c4f10c924e7c3e94ee788aa116467f42638b7a098a693c4f5090d22a649d84b71a4d090625988a8802b090400a8e8c915312fc496424184824aac5f2824191520b141208ee7064e15049a04ee7848222a41628ee715c91bae06f86ea9dcf2d9c3108ee714a14b669e48b2892f3319c2dc49658c5e184c2abc55712c922a64bc88a925b14dde1be9376a2cb12dc4a2497991522f4a458c393091522a61209165097212fc25593cd064e22ac9c0938f0c9222a430c84f508c23a44242810b06fa4794458862f12f122ae25f84b3115545968b292ab279945969e68241064e45929e6c241279a12fc46953cd97ca4f3457253cf890e05bc8a153cd8a82090452881fd0b514dae0fe93bc9dcf150477345a98b5215825e3d36b17d52cd65e38b34a79713347485165a2ca42629e4cb3708aa)))) (q (q (ReplayFast.packedGroup 6 0x3a2c6bd8ddd9b6e3a7a6a8c61522dd2f4630a82ff1be1113e066844f24c248ba569c3651bb92a4e5498046956b006415582a928992a4e30a8619156a2a4c25684b317692a4e55a861517a22a4a55ac6170c2a2b4c54984af1aa207fc55a4ad38c2e185430c84ad09662b4aa26c06d28912f462578bd0a397472c226544ba2a61e1c13e54498c2a0bfc6c6511b8052007488d54478c3204440e782ff1c5e04ac6f85445862a0694187535b911627a407f8996a5734ae49ad899e913b2274a2281bb036a2572a22ca710366258a44ec89d113206dc43a5443947e28ac539440b88164f8aa20c05301c2044aa1fc461267146462d89190a87b111c295543b88a612bc23a441f8b66107a7decf7b1f791e2e03c807b0f15107e27983a1083d3a561cd937a98df13b426b8e94975b01e403e8c6e89cb0f7c5d684e4a873184495a54378b6e42728c0d1811f5150d67be8ffb02c63eda7d8c1631efd3c167828fb099cb01f403d8ce4a86705840df5431a3fa3ffaa17c5b10fa550b64c4928d12b94d1e9a391c49d3716d474d52778b6a0e9c93b542b84fa507e06a8098a5fb185c8e0c5b523c51eb630b87aca20b0e148e24d1d91722364080887a9a27057492247e98bfa008403e801700f24ad488d87e88453076c11f822896730c9c3b64ad39a2607fc54d49fb942e07fc4b5498f864a263a4f7ca47179607f456c4917945e4bf459c4409881247042b247ad84ea0842023c4ab0ca23474096812f13de12f425f80471afe0eb4712853b1525011e68e89ef097a12fc097812d0f5a03c430b861913f6035c0238a93220a279c48b819d23f2073c05f939f0c2e18644ab80f915a544161fb8615039a50c417f8dc1079e3ab473e8ea49527185c30c8d07152607fc5d5404781ae50bc02349fb8c2a34740978d8d06b60bfa4f7c12f025a03c44f789fb283e4414a16943306b650aa023c06d008e012472b542d8ca250b40c554338c3218545da86171a262a6c0ff942f06b63632a17c3f7008e36d41e78e5f1cfa3962882c61505fe38bc9fb8d8c93f703c430b86150c3250bca1882ff08e238bc6c68a9b176a344c023910493df27ec4f754318c2a50bc17f942aa85f0734703942d87ee35faa15cea307aa363268ed42b11a6186449384b9128a040444984ab0c3250b40e683211a3950b6328853a9a87350c9e2542b8c2a2552a14c2d3269d509e0e68534a25f44bc2af51f98ca247e406049fb8c2a12f407f80fb1339245e30c891713f612f44f080f9174d50968a686f2a847109c85493c4a48b03249e283fd24895086066922893f718545e086150c3233fc08089faa83f185425d80ff17a147e628791f89a13342425f891e93df185430c8bb5124a03e44f7541d897212f449e541b93de03fc4ce47ad81e2194430c87aca83312e425e8940925b12f449647ad9b8e1eb248bc6191186220c0808916a34300fc8d04d039a0625129b1c3c12649422e31293629c93151c2de8e489b8718646e1437786ee45625d8cbb121153a7674e8e7aa82f035c0e8541589e60e84242539188864e428a5c61706de10542da914aa827126490954118c3e13ec86d53d789ea4f5a9c0c0432701503e8c284ed099650360298484a00311643dc4f718c4218ea527d001149e3dc2a05c5e30ba5502627a848aa033063c0c981912031501e3288184a003059c7b84f6f82ce057c7b7422b850e08aa42dc43510b53ffe0c880cf24f10a6614c825e9f8713cc2464f739ee6058c0af8f829ee73dcc0b390009f633ec47b04fbf9f563d5a7decf671f6a05847e14faf9f5e05847de4fb19f7e05847d84fab9f5605847dc4f719f02057c7b84a4f82c63ffa51ccabb149e080451c540583f607f45ec4acb95962d7c0fd8af0959707fc0fe8acaa34b46940605403806648baa00c0250219372e2768dcaa7ff04c40c781bca443488432a53fd850e1c229fdc02f245d4fe60d581269f4b10ac21a8fa48df71bec34053f781ae06740ea481d819e20729fac9ab12c60884504429583d20a5411a53f3a79a08ec07680bb02414fc611d93ef8176049a944d28927db06740c252ab81d24aaa9f5c045219d4fa60228112a7cf10e41b883c2a7cb15fc3c3856ca7c70dac2d653e180b60b829efc0e102494f7614e823aa7b706a4093450d8e4e45da10bc0550a1a085a9ecc4250899396e2768e5a8ff317743fc855ea7af423c24252cba596169a1d2d0c307494f563af87270aca4f4e1698476a1db0c442fe831300fa1e642db90eca7a3066c0a953cf82ea0552925c05924954a1630d9284a79b07b411c537182924dc491753c98866275a9e2c42d06ca0ec21f0c52103260f829e0c0e91b2946861b0913d88e20e226eec23f1bb90cd614383348af3088c2bc41bd819606f48d0922e9bbb00cc89e8ddca7670f4424552538b6a494c2b65117884e445a772c1951dc9321604a8c84a50f16dc9434e8f8b663a3a8c4c3212311382e0638e0aa27303843f947938c9244e220dc15f0f25106620d865308314e9e2ba877f0e194e7e15382a101814e563af8564a727135c29a4bf9a2f60eca3a6c74d17f1410e1fd9042a7230a4c88a538f84fa0a8412f538b84d23b4220fc07900fe107a9c4c07b00fa02d405b8d7b27254e06068809aa6e3453c3374e07839a381a9b2c45508ed4d568a28002a697066c886533f8316) (ReplayFast.packedGroup 6 0x1b3411a5169a4e248747b5458981763bcc8b48ef300b2063405780bb0ade16142c585891ed63d8421a81a9034606747ae8f511ea60a2c03980cb1c0647bc8dd8f5f231a1c042e585db24aa08d414a81d91eb21dec9ecc2610565495605a8dad1b5608cc80a82ed02323b7c7aa4665815e02ec9818ef300da006c7ad866524aa3d5a332cf6726063bcc2c98f5303463d441438664a74f12449e4850b0dfa1c0a332c1311de60f547af83cf1ec23d940678664a4e349c4981cf6702624c0a938d271260706747a95271817636b46d58f5b24e23d5c174823b22de08d42c4849903d949c693883cb1ec2032c0c6805903523d7414581a31ea201cc8bf917b26063b561e88ed507654c0e2ba83cb1ec149c621b924d83563da2904c2690565471e22083c2a2e310ec7b44ee1884e0a3c06691c722e200b401980351eaa3d7c0f08ee0a38f01743368671229a0ecc2b79153046e08ec7ac802505de3d74857818d032a3d449cb910ca2e30334213805d051e384c9558f5100e645b42b7858507663dac8bd916f05de3d74145819522fd45be11a8025024945b614791698f0e08ec80a8f548eff0d941d945938efe164c7b54829884e3d922c9c8291eb516361778f5c844b03ac85540a981b23bcc0198f65018602bc6d68dab01521094213842908563d8c7b08f691ed6129c9f3858d0b260b5c80a8f57044a44d689a8068a237129c7b450a588524292118c3cf04623d8285ac0d9018142be03a828322fd405611f90079eb60ba47ab4edf86da3b7a118c2311ed20f5486980d9019e10941eb806d1ece0064632871f22f64f142478e8b8356048a118c3d521a6033c212852308961c7c8bd8e8b278907ae11881eb03d2078413e830f200e036c1ac926ea00f07a40f0827d0ca607ac18a8025031605527f9c3551eb53eb68568f5a833f067c936477f81ae06746d68dab216a005c3bf80bf24da3e961ad8f5a8eff4acc3838f570efe3d6276ac3611ebd3a2e24883d71ecd384e06680688d9b0ba47ad424d850a093436685c89c0310ec1bb4ddf80ea40526eec3f907dd1636094920901d616326edcdad1b5619526e4c7d71eb5018621a857503be01d4144805b274e0ecc37f870522f644ac3b782d700c21f5c8bf4061819601847a98e2301ba0d423ebc7df1ea206340c78195024e3d4c7ae80db215d1dfe1ea8f5f079e3d847d2857506c21dfc1ea8f5f00ea0a2402d85750ede10d41b082d706763d4c7ad87d71eba0ecca188f648b0316048b84d7b9102221c25c889095f31e8c18e832316d1293e5278fac956b30bc65e833118d92a4e95c89268f470c84193831b15f114b62968ff307fe3d92296c40107f63d8a20ec0cd0f464f62155c2a90556512430a82a905fe10741eb8eb0883b14b46f8841d1c5e2ad4023848f0fe514b655a852c883b0aac154944907ae06bc55a82a9083a18649f48a928607185c1814a938ca2185417f83ad17a23ac429d8a931ca114b630c93e8883b0aac15494488557185415482ff0a5a09ac55a861905560a8c154841d1b922f44745807900b219640ce8423039e05740b88ead1c2635ec06680df1bb937260bd8db4883b1074328853b156a107432892050a6d1076296841d156a186415485db1c5e032c9d08bd102562a4c7588ead280619dc38592050ee23ad26dec2d31be114b61548dcd1b7a0aac15482610eda057430a861905fe04442968bd09b7b36f406685b1083a00cc30a82ab0552098417f8dcd1b92021433e867100d208fc7378dd58b32512a6e4c61505fe18640ae944702222f440b3819d1c5d14b60b381631c5e49c4709441d9c020aa46e68dbd1c024c0c134911b0c2e45ac20e82ab05460aa413085db1baa14b420086151b9114b6066852c9bab033430b861900aa0ea41fc852d8a5a1a04385844d084619626e6c61505fe37026dec2a91b79372617f8ea29b7b185417f8eac9b6b012c08a4db18e3a373c1f2441d85460aa420e80cb018a38948e38db0883b36d455a86170c320a8c1548261083a397c76a8e41238e09a402a944d1baa446c9269168883b36d455a8619055209847008dd1083a38dc6e4944d0eda05740b390071bf11076134911b0ca2185c30a8619055216c402a83a9083a45bc30b8055042a078430c826922360ea41fc8ab5055209842ed944d1b7a401c8b48dab006248bc33b870b0ee2430c6ed4dbd8c2e186488d83a907f2194430a82a904c205740c3876d1b7a36e48b6871f234637042f183c705f2377c6e6940785ae1dba8b6c5db0ee211346ed8423034e45b2981c2a91ba136d66da8e01855209d46e8c615260536d61549407006a0df455a86510b62176c2108e011baa36d4134944d223648bc33b870b0ee2376ca27844327b20fc46e853d987f64f62a27cddf085616b422683fb1ba1380655a82a904c2185498180350c325134917876d0cde05740b39199200e3784700544d8c3204ac7778bd0a80f18548b7c2ff1c5d45b630b82ab0b62399c383807922d92ad6070944d0c2a0aa417f86171bfe39445e880e922de067455a516f9c26185c30c8e2f280e057c4f3887903fe21d255ac01f1cce108c154861505fe384c55a8ead019a016406e865105560a8c8b7544d956a0aa430a82ff17a23ab4066805901ba007c32882ab054604ac71780e90cb20674709842322df073c0ae818904d6)) (q (ReplayFast.packedGroup 6 0x3d6c18a8d8e84bb10ec7b140a582763d740528f5b029b0b9c3eb40a5884602947ab805b01d23d4403980a31b5a36ac12e917f0d4245ec16c8f6b029a10e47b085750d060d847af8027004a09641fa85b724b91a0e21183b2829b03a47a880730146108c0528f5700b6097435082d91ed645fc8bd80dd004a3d8c12f8301029a3da421f8f610aea1dfa16cc0dd004a110c21e8f6905b23d8a09dc13b01da03ac6d68dab0b021a0a37ed1591ec51a0e013813b042603a47a88073014606540528f5700b603ac34191bb241a0cbc06e80250b1a3d640ef8db706561dea341c6831ed210bc8928f628d071a0c4148f608d07129c8e3413b8276084e1828f6482773dac0748f51032a02947ab805b00e6028c10986a504ba45fc37e917b0276123c3418e1b1ec11a0e24780e91ea20654253849f1ed23d9c7c68f64827703a47a88073014606540528f5700b61a9493c8683237644ac3b18f69027615d47b093e71ec60f1c7b284e107c63d7a09dc32f014a3d5c07580e9004a01942c68f59027608b23b1c6a5004e36a47b093f9014a3d5c2ba805b01d23d4403980a3032a46ec895832f004a0b5c116922d1eb11a9621b843508623da47b08f63062f129c9f3421380ca084c3178631024d084e2b78f6b01d23d440ca832f014a3d5c02d80ed01d6028c00c80251b5a36ac30985510b1a3d6418b81df06121a943bd82610f8e377c1098f5503fa31b2352c073014646343e391ee8b1b0c4412f40a58d9a029216cc14d0602097a052c0250469028e051827f004a08d405180a51ed60a2c2c640a5814609fc01282d8814709fc00f802500ca3d5c14482811ed63d6405182591cce1752051cf5705023d6413f802504be0a247b5843d1ec611047b0836508863da47b282811eb20a1c7ae80a5014603740138019003e0c049bf830d1ea213840a6869f0d4a1a0c1f18f5f0ec63d540ed865d00660f5477945d185ce09fc1aa85d09dab06643eb82e71eb93b36779851f08520c141e38f5f245219dc3858ddd0eed36c6032812297f3016428f8429060a1c2438d87771bba197a296c42b1ec614b432f85a506c636c20f4c02907864f9c8e38423087e3d8c7b58f6917f23d5c0f48f590b4a0f2c1e783c71ece3bcc7af90d30a3e0d8c6d8877697f310fc7b4842317f1388e0c990a497f30f2c1e783c71ece3bcc7af90d30a3e0d8c01a877722ae1c7411f8dcf1eaa0f940f185a51eb11f1e2158f648ccb10ac145917e8ba7016c7ac80750cda1c247ad857b9eba06547a880e900ca1f5c1718377861e4432178c52303263d8421383d7274e3d9a11bcf5f1ec20d84213805d00fe0c14032843b0af63dac2e98f53046e036485a92b30e0e0a447ab8f591eba15d40c88bf9215d08de03f843b0af63dac2e98f531ec23d7c6d68dab1de60f64332856f0aea3d5c3c3828f00ae39ac11b802506ee0bc2332c361084e01741d991fd1eb6127477093f925563d5c1738f5105123d740398ffe8ba701942c980db07b214bc7d281d48af710ec7b08f5f00ca0a4c85a83d90bc615ec7d68f528af7178c032843b052642d47798dad1b56174c24e920527f2006401380ed0af642fa2e9c03506c2109c02e83050ba61f1c7ac8f5d00ea0644141924b23de45b49028f5701ba388a32fc3051ec614b4212844a8b9b032c098922e8b1316242c8c19903263d747a98ff3052201946d68dab24d91626182843500ba0a1403a87090cda16242c885751eae1e1c7aa803322da01a22c8c075050a10d42c4805d060a46ec895927923fa019432f83b7091e45b47ab9407024d162602e830524f247f40328dad0ade197c1db848f0246049c16480ed202a3b6c6ff8f54831b0a3c1598427087606347b1929b0e0a1c042c48f59050a16942e6458988763d8c94d91fd0cee0c1413482951eaa00cc80a806885eb0a148c9418d8ade06347ab828f1cd60adc159944b0b6a168c17a8f5a831b15bc2ba8ecd1ed501967b2806508524932032c5911eca0c148b48ef30b1206747a98ed51ec201947ab805b031a0a1c12e86ad03563da429190a50bb645bc0e083cd0cc945be05780bb243d19960d586651ed145a62c480651eae45a476a8f61078e3d7c7b2830500ca3d5c02d818d22fe19c491483cb26050c1606680cf060945a614385909dab3d940328f5700b6063405e80bb084e06a40d181ab033a3d747a88f691ea60a1c03980cf22fe45ec85285db22d212447b3916f1ed63b542b785d6a2df3d948b78ef300ca3d5c02d819d1ea6033c21381a31ea201cc0c681a91eba0a1c8bf867122f649c42ba922f000e0eca8b4c0651eae06a47ae8287031a068c7a880731eca06747a980cf03563da402d90a50bb6109c8bf917b017a02ec8b4516f9eca109c0d18f5100e606340328f5700b606747a980cf03523d74143917f22f606ac7b480bd017642942ed83d71ece12448b4c3b71c3615bc2eb8f6a8b2306a47ae458980e6068c7a843059ea6164c779406580ca3bcc366830480cb02ec6d68dab00ca49c49818f6b1eb60ba411d916f0b22504a032d169033a3d4c065805903563da40d48f5d0b12063403286710d9a0a547ac90af08523d928b4c0bb016a36b46d58033006a3d547af81e1046e08d431882ed02323b7a182c0bb046a02bc1824589815e02ec8b4921d0b1145a605780bb22d23bcc90ec06d0036) (q (ReplayFast.packedGroup 6 0x128424e86cb1ec207947b484271dc6148c2258f5f07f247c432f4001800a036c7a98f650d42123c06182311de601ac7b3849f093a3d847b48427032600041438f5b0ba23d72035c13100d5000600280c304623bcc02c8f65103200047094061806a384a002c00500c23d5c2c5877e80c33d9403280a500c210ac2128f6b1ec60a4c71c4061827601847ac82811eca0c141188ef300b204a403a917f234608b416b80a300ca0482094c0a500c23d640ef8f5b02760194053857b05220d5406083ed056e0abc03f8f6b0bb609847b185a5049902960308f5903be0a041188ef31eb63d9418280050276016405f8423087e10e42208f691ec63dac76a85a500ea49e48dd86ed241a172417a85db27b101861188ef300c23d6c11f8f551eca0c14002805900ca1c1c0a980a5087e10e422085db06b60d547b48f631ed63d4c7ae80770512064485240619eca0c14002813b00ca3d6c094870700c2108c21f843908823d547b48f631ed6076c03b82891daa0862094cf5b1eca0c14002813b04623bcc02c80651eb201d41408f47234644ac0c681290182108c21f91bb1daa3da2094cf5900fe1f8c0948f62831b3d6403a830504623bcc02c829305223dac7ae857b0cc904a62c18f6b0b4a1f92030cf65000a08c477980650e0e054c6f184390bb63d7c7b1803508390016002806500c21c1c7ac40619ec204ec1188ef31eca01847b1929b0e0a44ac0948f57050208b41f482d71b9104a609482471ec204ec1188ef31eca01847b1929b0dfe373c0028065051e469414e92b31da23dac03d82850b4a0c1c7a883e902862082094c0611ec63d847b2800500ca04a47ab828f0cf6479a094c247027608c4779929b0dfe46340ef828107d20fb47ad8f6b0af60bd4148920e80c33d847b2842704623bcc182800502760164051806500fe4acc7ab8061031a08dc7ac82b707da3d6c1488f6b1eba15ec857917b23460edc3b7848f05ae04a211bc0650e0d0636002806500fe4acc7ab8f61031a3dac0f5c2930181063621382311de60c1402c80a300ca0a2412e823f1eaa3d6c1ad83551ea63d740c881531eb242bc8d18ed70edd054e146920880c30014032807f25663d5c7b090e90bc63dac7b285e51b5a36ac32a82311de60a2412e823f1eaa02947ac85891ed23d6c2058f5f06c20182052c28d247900167b0813b017e00143298153014a0fb415b8f6b1eca176c0c68dd51ead0636130842304623bcc144825d047e3d541348f590b12077c0c640a582a6108c09d82311de607ac7ab8fa51ea6032c7b282371ed6110c21e80a51ed23d8c8bd80771f363fcc7ae423784623bcc144825d047e3d547ad826906aa3d642bd858907d208da12ec2311de60c1442d40a584623bcc21e80a51ec907ae0a986530d9a07a614a911304f9054e09d80bf1b160acc7b58f650bb64a74051806502a63d5c24d8f5a82a708c4779842305123d6c1ad83551ea63d740c883e91ec610ec7b487710e421c042e54005817e36b46d5800524b6108c05f82311de60164051806504c2376c2f2926f04da09dc7ac8f5500ea077411f8f571eb642b41aa8f5303163d7406581910d9a0a0c8dd8e6b238648340f5877b02a506361268f690b4a0972002c13b1ec208c47798dad1b563d940028d8b087a3d8c94d91fd0cee384c0198d851ea900162118f6104623bcc09d8f65060a198c0028dad1b563dac3868f57031a3d8c21d8f690b1248847ac418d88463d8409d82311de63d9418280050cc63dac3868f571b5a36ac1ed84452486063209dc5931eae07a41f68f6b0aea3d842c98f5703d20fb47b5828900ca0f2c1e38f651ebe174c383813b1eb23da403a83ba827701943838f591ece15bc18b8f6500ca14b428e8525027507a62c98f5704623bcc03281e90bc60a947b58f65051215d47b083cb078e3d9c7af80350ba61c1c0608f590b2201fc29683590a4a3d4a2e9c43f08723da47b18077077507a62c98f5704623bcc0f48d8b05663dac13f8291051a15d47b083c71ebe00d42c8c2311de60f2c7b28f67060a10ac2e985cd0d4907a62c98f570ade01941508f650cea3d840f48f5900ea0a041dd8f69087e030401187d687770f1c7af83cb1ece08c4779859117f107a61e3823101460194134870700ae0eec1df81e9218919d62c98f570ade15d42e78f6a840f08fc0ed80331c26081c35a86748b2715bc3bf4229845200cc89a42f18f3600d48fe86771c250126024806c846f45c47b142319eca1a841ea823105e23da425382368463164c7a982311ec50bc61e783d51ebe164c1788f5282a7054c7a8479b884e1e6a3ebc4a707851dfe3668e6a8ec736647b446fd8066173406d8f528d97048c09084990942424214ec29d0b0a479a352cfa51ea51a860518db08d07064c89442518d5619c42e64213887642ea052d29b1ec5028e05280a305263daa09dc1d51ea5028e09d80a501d23d4403980ed01d6028c6d68dab051e09443418213218e3d82109cf5700b610d41094683814a0a3c7ab805b027603a47a88073014609443528213842647ba128c0e91ea202941488f5d051a3d64184828f1eae077c05f80a3004e463412885a50df904ee05280bf01d23d4400f818f032a3d4c7088f5c814b007c03280a5018204ec7ae8f5b05ce0d5436542d985ce3d6a052c13b1eba03a40758213014a) (ReplayFast.packedGroup 6 0x26726adcd5f1ab536c65d48e171bc11f8603e87e08f2301cc3c84683884a033c341923a8b4f0fec2d3496f86520c9c4b74dad83fa07fc572488f8502223c08088ce9b57348c25d8d609b5306a40ce835d2281369e1c29337060d363e21e92189b1750543068e8e9527111c2f04919897243e2462c547211522ee95c8a9313e203e45db4115804e007408a425d84ba246408088c490fb362c43e88ba9b1703e407d8b6c924b118475b48d191a2506c07d80f917692346492889102022342666c4bd199921f66c589b701fe21f26c5c10101f223aa141c2870506414a285d033206a3c7480e903906c201042854d858652287a695ccb906422f5a4dfd22306360ca44df44938c3e116427d8639276a124a3d2c6190f4934363138c3a9a130c845f24cff8c3e3492410c18f10410ce60cc833884a300d41284cf98c3250fa5fcc64923612c562ae8b148107157404144d989da13621ddc4ef07752ea621389d696c709ac9c34af984c22be2458c4f311612cce06293fa962312449e44b07899a3a6248dc02312352bbe31b8b62883b05ec20e49ed88c2503a4c8c1a3223d106e065841a926b0b24855491b802e4e22489c2c71ca5242e0698e209053014487f4821818e50ca051c2750145206621783fb0a460f8c8d387768ff313bc29d433985160ce23f2c10b0212155a3f1c3d510550a6e14d823a8faf0e1425c8e9c8f8f4abc31f47af8a7e4edc97483068edf16c46e1433186621dba3ccc0150a9716dc3cc43878a7e152c1c347578eae462a3c2c48f0a251dfe11981f28edf0b048bc44d989b2121a3b1d2dd06211d66866863a8e43115487c84e701e22cca386c3c10c5e1184254470789e2509a382c5b723c51c061c290d925d2157a0f3c1e70ace386237ecd6f1aea16f46b946fb8f120482376cd01097a24da372c4f309091b362a893388d97036c0ea46b581c2072a352c32111451a8618d8b068cf71e143ac908a8ceb1b5c16a46638eba197e36c82e08bdf109c22645d980760e2437d80868ba712cc9de45d18966462a2e5cbe9063631e21bdc10b09020dea089c4d70225172609687c2883704ac20d45938b0a4f722c8c32b064a2c422c4cf4307fa3d022bfc02f007200ec793457ba6b615ec07d8101119515ee48f80f9175d0276069809c814f130c39c873d229a1aac1d880a7014206fa1f0c3ef07b1094612883e08ac304b440e91330f8514b62178ef08a17384c2139246894b0144026818889370e149ab444181c6055220ec0d307d3012c04c43bb8bea17fc85843a3888e17721bcc37907e90cd63af86d10bde158218bc0e926790c1e1c2855e860b0e8c93142ed83fe2ab2157cd3f179218746a28621183e187c6928aad05da0c14682918501e20abc9508d40855f15441574305897a24e2176caad0c3a35143108c1f0c3e34942f3863f0f2e1d7c393928d1a8215441578d0505b203fc49c42d98bd211d2157d30726310a76013801d02190a0614080fb01fe266a140c9ed01f22eca12ec25d13c603e45d4425d81f603fc4c842379a1a08dc25e84bf19f10936a0e8d08846f34346958d0d097633fa0cdc19b282d08b61168943124a12b449a4231858a4cea116c22d2776246a116c4b9242d08ae483890b0972244a111c6150c5a44049a8857f1dce4aaa10fc53f0ff108761cb8fc2843316d42b642138d22041a0f0c3231655077e25790d883b32bbc1938b5c831b0c745b941538c92370a0a6c5b71bdd04a6307860105e502a678b9013047e4022052c42903321c22051c0d5009a026c84e918e80d7103498f406581c64f3a006c0cf1b4d001629782128003001406182311de6016405180650d42123c06d8f53014a45340a68001024204c43668f5b1ece3d5c173849f1eba3d840c88287250100060548f57001a0534052800501b63d4c06182311de60164000823f1eaa3d6c1738f5d03220a1c38480751eb24424035834f025105367b286a1084e10a488d8f6080d702a47ab82311de600047ad823f1eaa001406d8f531eca030c6f182691ebe0ac491485db0bc619dc7b5870b0f8e01ac8968f66800302a47ab800d05ae02948a8800501b63d4c7b280c304623bcc02c80010f5e19c416c8f5d032208ac332856f0bb23daa09dc5230a1504a60548f57001a0b5c05286e5000a036c7a98301067a3d740c8833481531b34006c6a1001a3d5c3bf862f0151003600280db1ea61a840068f61094e3da40c98f650852127c7b3852504623bcc93d80a50186016409483c11562308c434821d0e1104a600280db1ea63d94350800d1ec2127c7b38525094e49ec7b480a5018608c477980591d9a3d8c341821f04462962006c0a5229a001406d8f531eca1a8424780c304623bcc05184271c364f141db8f6b1ec615bca058f59050200340c98762815302948a680050d42123c0588dad1b561dfc889856f1eaa484c8e184a503b23d8405483b6814b1a846d68dab014a3d5c3bf862f02523d9c24c81ed2386029480341298d4200141188ef3014a3d5c3bf862f0cda036c7a980c3015a028c6d68dab02621bf49148f551ebe444c0f082ed1dbd029638d866d000a036c7a98f650d42123c06182311de6000411f8f551eb601ac7b3813124523d7c6f18f59078e0a047b08427001a05342bd406b800a036c7a98f650d42030c05980a300ca36b46d5849f0932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc87c8ca0a38f16f41d151c38c4218e43cb875f09ea4dec8ddc37d064247145ed51b1a5522e2a8d4d3bd0a824d1c8d2c1f506fa281a5b7c773277a15049a3936f03ea0df45cc8a0701062dba4e6c1271db24f7c9f64669991219a45c549c7824e4f7c0ce8cfa8b8b2e3419489cc8aef2e1419489c6875f151c2e283af0aed15e62a385c70af1468e84782532461272e4e59327246a32aa8b1c4f525f92dd65ba8970961712e45854b1589ee2c526efc0c91bbd343630f8d0c892712cc249413b885204ea632c0cf18c90ad614882b497f319345fc437780e60dda458c4631161452e8a5916287bb192c1ee827ca29700640ab864d0c92010c0228f4686f711ec1bd50fd8c924ada006c193001904ee0c9813a845308fc11440d381a6452a42dc28910b531962138c649ec74f7c7b14c85a1f62b5e04187a2940f3d5456b8c849397272c44481bb140d31564c98989117a06d45c44993864a48944c949c9a1fa2f922c8c591139123ae47584af097a23b2475c8eb096e31528c9c5b11b95462e04980530841460602983a8a2fb18bc1e08461099a072a046c08d24c9089e22e8226a2e312ac29d822ca13b0f0431784610d6a3a5a5f1c1cd09e22f8c7034f5789ae099a623c4d722dd2c1600a8b0496f70df47ab4b05960a2dea620c01515b522a64548c47172122a618c91fa8d7332ac1908bca8a9b4274620831b1715090612088a8844f1b648bc82e103b60a1c11386b90cb6153422d86e090c721ac7278862857309d415c516f824a4f7c232927ea2db049c9ed92c28e1b133438651699a6e11646a4513384a607ca4b6d13312da0c744c351658652257a4b9c32912e540068008bc8a2af0ca44d95151864a26b257fc4ed15fd3dde3248f769f7f133474b4fb186360c846214d019a0212e49dd4f6f9f7e3dbc7d88ffca28303fc47450a58c1a429473a47b988aa1ee289acd15097a2522764cd19097a253a645cc8b097a23f262ec4f515fd2dd600a87a2967746a47644aff8c5e0f0426684610d6a4f2a233c02708ce072a57ccc2b0972306256dcaff16ea0c7456d47a38f462be459d8ace91df317425b88eea2670cac18f8acca25b43a487f511b85f63a225bdcae1063a2dea4b2c61912c925fe4bf911b0656266a4aeca3f0652257257fc31b064e2bfa524c1cd002928c65188327149144ae0708e8a821f03541f440e581ca043a894c04d00a2062a88fc02b1cea49f288dc32712fd44262da92f6a1ff2b7418e832b16ee00544cb50e9864e0c6c1948b01002a25ea685d4191a1612fc4914b05864e0c6c4bf8015160943668e7853aa1a718f43cb87270da2431e96d82d494c70c6c53150c5867a0bfa856c447150d42ae05d80af056525a61948968a14b0424a044b4996920c9c5ef4b6f970a0c645b74d019a1e12cc68050a38c6611848394ff3874e39d267dcf3d1fd204ac81d492d9fe624b467d509d86320c845ba5091899a40ea845c38f1c9528a65a4831d18e5289e513831b064e28a2513ca3d063a289a83fc0af0166146228ac0af0a2941d61948a50a0e71864309864d090d0d0e1a08343018141be1fb827ca09f2944821c32114f51f9627a860d0fca121a820c2ab228140fe1908a50a02b04740865013a81a121a376c6ed095e12dc4934937a02634b425f8936a02712cc8b25009871e00aa803d2dd26793fce25b84af12393f065ed8fad863631b27d2c2c51f434aac1884935926a43da7cfc32917c93e7607894089f370df4492c4cb12490d36744834d035a4a427c6c09509ee061a7abc4f71ead36ce22c8db29eef1dbc00a475789661d5a4b2c46112c93db60ce81269ed740fc82190409e033dac77fceff07fa0fec7ce4effa0e610047cf45898b123c041fd84011dfd3dae7d0907f07fe41d27a3cf4703113da613e8f6781aa0ada7b2c1e525593d8e3ef92888ed71dcc3b5475789f61d5a58ac70516293d8629f862326813d7e17393da9ebb17b41834f5b8b6e1f4a7acc797059e1e32585c3850fae179c2f48b0b0abd39ee9b78e7a9e9b12f47a64f57812a32140c483db26d13d562db809504f93d4e33385de9ea34b443a24ea787be3a9a0a2c0eb224d050e0a18145228d3d369b792ce802700d406580129e8f4d2c0c5477b87261b9233fc03904ca0774042867f0ef5067e1ac819e9e87036c92b4efd81c2048a112c225024516262c48efc8b7716ec3ac4f4186c20e22793c4b328213c5e8278f4d047e41ba335c1990cd53bce25e80fb1b4d3bc686b8be49dcf109c1d84ee58b6a370a771c61d1dbd3b862de8be49dbf16f43ac4ed789be40ea76ac193037d3b362408cf68bbb18a432345498b7a17721c3c549070d25fe4bf832915c13a7630e862114b53a6627a848c8b4f16f42d385dc93df03eca1d4917922e27ba724ce492301399e733816302c23f02733c00102be3e22729cdfb230613bc16d4e49a86a059c0af8f6c9c734e345e94e1b880200ec1b0879b284a0e2a1bbc07100ee3dda118c23106ed1a0e29186829c3310d41db4e1787be1f72709c4d709da12326f7c3611bdd08b611b822c9bdf017421a917c8297065477283090dce453c0a545d38c3e174a6bdc2371af5378e64783211765377e01b816321450ad606d83590569376e29d81a10a6537562a385bd09c916be2d7853a85b31c9c16c4dc98c3a39224cec31f0636) (ReplayFast.packedGroup 6 0x13b4198408b81160a044e8445d86461a9222dc32111a5115e49e8447121d0cce453832711790a06140833306a7018c31086390f3a1cfc81f936706424b92199c35305032e5404580630502188431c879d0e7e0ccc53d93670b2e33021d7c61722110cce3108901191d0a06310863900c60a0419983af06421e7439f936725c90ebe14083538116134a199d03f0503018c27a828106633a5462342818502018c31086390f3a1cfc19893670666165c5c6433396ea188431c879d0e7e0cc49b391630b2e3ec2198ca3f16ea0c6c8b18a5e8503022c5c888a900c6022c1939163162d018e9518281275a188431c879705021dcc190806315ae46a43108bb71cf62e92031c6210c72018c3cb875f238a0bc61be8925188d0a06031808b0c4218e43ce873f050232e45399367196a0ebc57f8c468503018c31086390f2e1d7c8e2837d0ffe07d42a084f10ee61174503828103fe2e049b78b8326f6311a140c6210c721e5c3af91c506fa150451f85791f0a089e2288e0e83734c6c13e40638c6e0bf404581b905e2188431c87970ebe018c11382038642116a031c63705fa022c0dc82f103a6188431c87970ebe0cc4088820300c6272c4f38fba80c7044431086390f421bbc3ce86670f2e1dcc3af8637238a393c190899320763eec2d183d707960a042b78f1d206a018c2ef83530b820ccc6f742038222074c8d882030a8250b496281b5170603ec7dd433183720cc431b82fd03a60c844c9909108ad0bc60e9889d2076168c1eb83d1079615bc78e903920660bc481a433183a618dc31086390f2e1d7c17e91b112ba1504a1692c5040606d418f903b099a0cc42bb41f7999e111c68341b98372022c310832116ea07dc2d390c117b618e43cb877323522de43eb45a78c4218e43cb87731bc634ac73d91a9174107de27a91c31ec506e604586210c721e5c3af81b903ee089e47d92c5117907de04582270c4218e43cb875f08ba1dcc0fb83af235219a21d7cca1191107de04581b90c4218e43cb875f075e4b140fb42278c6e168c2b78c5d044e32f2101ccab258a2e220dcc6210c721e5c3af845d0f3a199c3b9879514f21f6c5398a3f0a821ffc8e291a9040619a453485a7037115ee19488748a1721fc19488bc8363042c0848e7481171674045413786422652045c08b17b60c8409b408b826e18dc17e81b10116186c31b86210c721e5c3af87ff238a0df424783210a160c948c489c50c9239ec4c584d11aa235f2285c11103ea0bf40e9899320763eec2cc83d7079615ec28582211cd640a230dc6210c721e5c3af91c506fa249419081d313264242045cc85026e19ac19081b10c6e0bf434b86210c721e5c3b991a90fb20c6430d808b0fad1f664608e7b117d1f5e5d58e7b1735022e31086390f2e1d7c3b991a9238a1e7c3a781bb237a14ac27c808a8c372db473d8b6a8117186c5d2837d07f63bfc71a90370116091c99681d48cd706c431086390f2e1d7c8e2837d1d0d06c631086390f2e1d7c3ff8137036219ac3eb832512ad1f5e31083210c6e0bf43eb83252312271415586491cf635f44c547d783a6264c76b466b8c320c8422b84ed23124dcc4b844578c6e0bf40e9831908ad116e192887888af264c4c78331824a3b649ed93f901d60c4481e8b7109f62dca0d8c1370c4218e43ca86d90f2e06c4190845703ee116c041833088b718dc17e866b08b60aac34d445b87ae093a0fbc6210c721e5c3b9863709be07dc4608e7b15ae46a445f445796de2e9a0fbc63705fa271c76c93df27ee36fa0d8c6210c721e5c3af91c506fa07dc0d88ad686630cc4566936b147906c62d881b083ef13d47b141378c4218e43cb87730e4e1d7c31b82fd026e46c472787ff238a116c020848f0fb204443eb8a3f131222f43fd8b8303ee03ec1c184751fd2115c1e5865b1fce3f9437f8ee68fb3188431c87970ebe11748d887ff0b6232940e987d7131222f45c481b52121116e31086390f2e04dc2bb87270ebe1ffc3ec845b131222f44f78b828fb3188431c87970ebe47141be845d0b6206c431081370aee18e43cb875f0ffe1f5c62a8b890eae2e1a3ebc329265d04de31086390f2e1d7c22e81370c6e0bf465e86210c721e5c3af845d0ee615043ff91c503ea0df450386690d2f1344335cd511d661a6a334d1c506fa15043108e870af208145c48b810fae2e0a2bcca6b1cf629a222ed3490ffe077e515944303fa2b3a09bc5b10c4218e43ca86d9026e077c5c588fb075e0af40a98ab505bd077e2d886390f2e1dcc393875f0ffe47148d4837d0362116c5c28b8103be2e0a22dc1ff05a629aca1d8a6c8363372c3048e0e826f04dc47a88bd11f623e40d88898875f19a464b41378b3204da113c6210c721e543cb87730ebe393c3ff91c500822e540dcc5410db2188415e8f85040a4f841138a6c826f04dc53a8c99196a2e3465681b183fe174a09bc6210c721e7c3a78547172a0af40dc81b1237a14ac3358cbd0c4218e43cf8697075e50a40668136837329c41028caa836318840dc81b1197a0ebe3cb875f0ffe471402087731c9e1e7439f85790a8e1e540ff934d03f21f64536845d08b60ebc8a34bf797ee2fec8e985bd219932966e584cb1d65223e1928a188503223c140892296d3173c843490192024c2c65242c185822da2650c6210c721e5c39388fb1716)) (q (ReplayFast.packedGroup 6 0x184423285970432043402292f927520f6247ccbb321f22f1243cc973131921de43c8329064e21da43cc8a3065621e2477c9dd17c91de625c8778845f454c1178f6891db18cc30982e70005097ea1583e90162097a46dcd5f1a79236646d84bd11b1236e76489511b92254a46ccec91a3e372469048d5897a2542460d10f06aa0c3a45fcef3097a179c73d48bd93e212f444948b99fae3c3c11f8fc6916b0fdc20c48ad815a02dc15b40238042008c2ad4883910622d239bc93f127a250438788de83cb07946e942b98c4e1cda026c04d0571229e2de88a69157151c44c48a787be4b2a44ec95f13d24d9c4d248998b7a0f7c22392ca8ed70f7c3b5488f9132278422c89e2910f223c477476ba36a1dac9b3470f9ee21c3c9b340fd81fa12fc443489988aa114c4f948918cbe1c9239bc73723b5223e25f84b311d9221e25b89f4910722ac45684b7165521fe69484b7127d21d67b98faf000106ce0d988750376283a43ac9030366274a42dc38525d60c1a418c9491a82441c68a482f922a249c585894486970c3ca22834a836f06dc448480191b6236447188d711c21ebc46f47fb817e4c723facd212532347a398c7311ab11f966af8d5c836706d40d98cb0836f250c0db89028fb71f7c8f483108fb31594762838519d91f5e37e90888f43477c6a0429f8dfa0a7a3bcc4bd12891d366d589548e63351427d8d328ddf35846a584fb1a711b9e3a9863a8aaf18bc2ab85948db343440e5802707491a6e34d8e148d93088444546a5847e216a0f9c1f30fc2165234dce49047e3dba34bc291056509968228f9704ca414a33dc2690fe919ae0e880bb056519a627088188c3700c401780008b4b3cec7a785a51e91171637e8b688b5f19ec1d145a789da137423093cb0c564dd41e386b48b2314fc6d345799cea3abc70e441f883e0e84852448d89da1234251ceb71cb616bc6ed84a28aef34bc25b89488a573b742ab90be8a17187412644af8fca4c1a24ac3fb08023e9a22ec97d02022c8a224c4b90a550d4e7ae93d4866743e48ee80f116f50cc603e807904f90c962a090d7234a1ffa0f8ce4f03e238d414286c8858315042af93770dc1080e22491ee81170b2c1298315288a1102031c08b06a6022c03184bd0662080c646832513d5080e198820300c612fc04582c1066624941be84ed15fe3a5444791e5064a2852199cf9f14150b060458caf15fe13b44928cbf1d2a0df416043318116018c25e89b90406018c25f808b17ca0c8403184ab09ea1184242837d011632bc57f8e95197e0b068f28cb68407018c25b808b03c3342464d408b83c2022c10141e18116018c25e81e105822fbc19289a48583078403184bf096e022c199849505821174198449597e22fcc22ec4ed1d290cce0f08063097e022c5fe82c1066224941be8aff0ea6435c8a84331864a26aa160c4b7064a269a0f0c063011612dc25e828103c1089e1be80f11d3107865f88bef18ba3a1c3a9837d0736435c5fa408b844e018c25e81e101161de20f0c1e1044f022c22e833283c3022c03184b7097e0b0411381e109da3a54031808b096e089c190832315a907860f0839b1d0e0c941918976844f0b0403184bf096e022c19884ed1d2a089a198c57909ea1642160c621058218ec3cb875f0662125403184ab22de0cc60458b748583018c25f84b701164db4310863b0f2e1d7c113892506fa471487d4227970a0c9c5864137910212bc44140fd910e12cc441408b826e03f4045413781fa018c25e89c50582018c25b80fd0c4213b4113863b0f3a1cfc09b8e950b2e16741908a45177a4d9c5df41378c4218ec3cb875f066224941be91c5026d0cc6190898e844f0b0403184b701fa089c2768e950aed089e1608063096e03f43108577044e46c2160c063097e49ac07ec2c111a60c8407e42c180c603f416084bd06422eda160c063096e03f425584f506620b0427a8e950a160c84400450b873631bc707810b0c1a4f5c105821885833a54160433189ea018c31080fd0c761e5c3af84ab066245bc24ad1bb12490cc625f86210c761e5c3af84ab05821184242837d064247145e542c186422ee207ec90500c612f424a8c3d00c612fc25b84f506621254160862101fa142a160c2bd0581142e24a8063097e30fa24ac063097e12f431086490a1612545c18c870c761e7439f92a71912185c2cb869b19164d9c64744958a16018c25f84b709ea1254198c3310af33a5464a44958c4212543108b89254e32aa285c063097a29ac03184bf096e188427a8a71147e29b415e8e9501f9125607e82bd17162e14113cf9b21ad03f665e863b0f2e150486b878d06fa089a031c0630e9a018c07e83539a1223fa07ec35301fa018c7cf89ce86a7018c68440fd80c62f94190806301fa2e3a19bc32717c903f603180fd196e2f9431091d11dca32349858ca281fb018c5f28063106220bc53b86210c721e5439886d90f2e1c9c368875f057a4a340ff831b272a17b42a1854526260df499880f101fa03cc646865b28121b9c2308c9b05c20b7c24a828703320cda101c8d5064222e2031c06304060a061908b668407018c140820317ea165c5fb428180c6080c2ce8bf48407294c5aa854103fe16a2045c2030a15018e03183530115018e045828100c6188431c879d0e7e25749b385970b89134e2a88cf88663) (q (ReplayFast.packedGroup 6 0x192474d85b50c2e41dc823908120be421c1b181db00ee10c402d8289075e023c1b7818107ee39d481d8cfb1e7a037400943afa08e010413e8fa3061a3d0c1ff90170efa40ea103c207068304a40168b7482530934278812909ae31bc74a810922723a2c29a41298b3a0934278802d068a18dc285834123360ebc376812907220e7c75782098c6616d411782ff04120bca1d7c24d075e0d0601687a30a1612ac126802d068a18dc48d86ed0c6613c417f92fb068214ec299850f1cb9142e01683450c6e15e428585cb025308642aa82ff0251172e2858207805a18dc2ce83450b6a09842ae83d107aa0bfc8238f3d210a081c82f822f845e49a2285c50b0af30934278802d0c2e47049b045538b6a0b141cf91b31cea08bc899450b805a1e8a12fc04b04bd093601692a2825349a40948209835244c2016c5970af200b41cd82090b6a458c31c802100f24e3a104c02d0af23d5c44641b18c1a06c4a04402d8af2142c2ce8209049a15e42858345005a1674104833d065908262da861704ce24a43038940805b15e428585b504120aa4126850b0b6a15e4016820905520cb631f879d0cce172c121831b18a62a4c635424397ca3b8c5ef42098c2e1544494402d8a160aa42da857904c205741a286170aba19246728ed1267a053c12985531252091c5b1813902a246ac23c8655005a08640bb80570246017c1eb83cf091e4b7c27c88d906020d3c31f87970f3a1d0c36086670eb2430419685df0fea082439b88a10bd203fc2738bc88413091412182d303b60822196c0011fea49147f84209865a1acc10447598c7e1e5c3a188ca8aa7094c98084790aa60862285c579068a142c2ce888d25f22cec46e92908a1715e4172888c849b142c1268d0b0eb21fd42de88d492bb18cc7d04945858a1d8a4a1c24711b125061e8821891334b345ef45798af2165c1548899137a26fc771893f943a0c7c6394899a00e0d122bcc89906890e561d383950af1249e27a801902163d1a481c00306aa093a46ed33d029e146a46dd1d517c9233e27685370a76132c8784899a00e1dfe4b7896c8af70b1c3bf4551a356000a0c6c79d0cce00540c68b048a7b015c01543458af60d1429e855122c62d9c18d8bec8a7b0d1429e8af9068a14f42ce8c390c7e1e743338c2b105b2a4c607453d8af6018c30b84f10aa216d429e4551868a2c7457b4479873e0e4498043458aa20d1423c86210b2e1cde31d879d0cce17843ac87210b7a2b02390cab3088e2a222a8c3450b3a2b1a0c6c18d06360c9c57e90e91606471c57d418d97ca063441691c721fd11e62bd84f10c2e11e42da80630a7b1954303930d043111e69e383458a7a15ec23c88990aa216d48d583451dc918e627a82190362494a2a8c327002a0c6c584453d8af6018c7ab847988f2167429e85970c42236a23cc5970af61c842da861723560d144948479097212f42ce87368a7b167423c84ab0af6018c1338d0a88f31c8423c82190aa2233c310859d11b6188431c879711320af43908479043214f43c685510c2e16d48d5857b068a233c494845511ba240c66e870f19b5240e31088fb8c7223be3ce86671525237669e870f1a7511e6467857b0e4216d430b8899235618841a289290b3a11e42cb88db8fea1d6223cc37d0c721e5c39391dd19be0df431c87970e4e477423c82d30b2e173c1e89051209a111c46d48cf8e4222642ce86210c721e5c15e88cf06fa086429e878d1a92115469048cf8c4218e43cb8727119d0d16303800304320f541a2824e919f35248ee8d208e431c8459d48cb99e634846b887b91a911c862bd801500c61c8444ec4ab04cd1c862bd80151132188431c83270f2e1c9c3a18b37165215ec03181cd09e21c8427c9102913316745f2859717d21c3c5ef488d802a2cea416cad1063a2daa0c6c18d15b115ee2ce882d113215ec416888d25ae2eca446c82d17d220b41948a1f13360af450184551eea4b82416c88d113a0ca45ab8be506522d6c1ef8597105a2d8244ec9b1134626a41ef8597105a26ba446c8cb065215ec446862111392236465832912d6232c3108329119e2804985888c919f232c310863b06521e7439f936725cd227631d879d0e7e27ac2cb889c91972f9452888ab8e1e4b9244cd15716c921de194831b134115ee1cd85970b3a23ec477857b1156240425f8877043214f446e88e311ce235c44c88e490ef23bc47d859d0af6165c4558901097e21da455cb5d16ca2d5c5b08be511562d6a2bdc57b073623bc25585970b3a23ec03188cb119e16d410c860d0c1e155424482a707d21f6c9c748cf933225fc38790e89197165c2ce8be5128612fc465870f119d15ee47785970b3a23ec74e863b0f3a249c33384bf0af624fa477c5970b3a23ec4a0863f0f3a199c47789031202251419489b31dc626ba4a2cc3515263022481cb6516c23b8c5f248ef8c7e1e74333894512ba23bc969870f1526240a477c8ef152636124aec329141a28243878a0a928b18fc3ce866717ca250c5f4870f15262e7a4a1cbcf0e1e2f324a0c59d0b2e23ec493863f0f3a199c49f89691282178477190ac92830ca44b3493f948229345f291c71495249e47f8a4692070ca44ed4901865226aa47fc32912c523ee47d839b0b3a383c306821912fd23ee2ed84ed0c2e0e6c63784d71d2a383c88886030c1a) (ReplayFast.packedGroup 6 0x3cc4158226869b11241ac80f501e613dc224919b0386089c2db80950c6e157415482a103d24e7c87083eb029a10e41a685a2889303d407982271d9e025427b818701c616dc67b842087d74b540a6435387a220aa1a3cda10eda3762113c227068d0d3673085ff000610e42ca4347911a03d2161c0e12745089e07a80f3044e08ae04a85b707d64a42113c0f5039a03cc3fc84ab0c6e020c17d834c81e706040fa80f501e612ac161822b04ce0d1c2f3863b0f2e0cd41139394868f426c31085e9185508ae0798449045606040fa85d30a820d1a161c5cb030103ce0c081f5058618fc3cb875f0ffe154c0798cf106a603d22a1c029254903ce0c081f5058618fc3cb8553066a1d7c3ff857b0b5215942a18545122200fc07980ff106e20d486e457b830207d431f87970ebe1ffc1a34553830207d42bd42c3858615740c080f5039a13c4894821503ea080c31f8797066a03c4703818504f61e4c6e1844981ea06042ae8203070707342788275267d0b0e0c081f5239a4ef45f2422b8c6e33341154203842206020b4c4b9184903d607a806282cb13bc1cb8e5b09ae383c709853b1c02457c20c40f58aa603d4279861909661c1497a40f5a5821acc96085eb096615045e98bb7133e47345b388091016426c31d90d700821e5c3ce879f07061c9c3a182a90e9e2fa47a985bf0b822f2422a89190f1a059407a81690586437c32d844909fa080a359c329136a1504310855d13f6426a2f5c55325ea13bc3248637096616dc32a8111117617aa31cc3291369180627985b7264117ae17d8df08bd3426c2d48621097e23a22e9d09b0b52188457c448d89ae12322a9c5530652143c2e5c1f5239a27222bdd09917c915e62a08be48aa7143c0fa89b50c42426c2a08a2084bf097c0dc450f83024a8a23bc38508ed142e15e912e8967497c4ea419fa28a067a257c5590af5118e231877a828701cc0a1437b82120dea218c0cf1c450e7e582897e833f0a440cf432d82ba21f212ec15d04b9028e3d680a285e3061c0c580e3252d082626f8eb0840b0c7c4c241c586520c6c4ad418185e2004c0c081c504120cb41a98a8d1082339c67881ff0a82174c9a782050b520e7c66c8cef0c4212ac2578c0e86a70d4c533839f83fe0c6c46d8c6b0a8216a425f88f086a73ddc1a98ab7158e0e7c25f88a0873f111c86043539eee13d40ff83530a821ffc2d4909b0eca1d9c25585eb0c3e1c6436b82d501e23a64748837d19fe34dc3b08d2c86a73ddc0ff934f1aba35c4437844706a64302196cfad19d2354c7bb8d69088e252425f90c084130604178832d086208240ff839f19ce335c67884b921310e7e0ff83470a821ffc2d4909b0eba18843888af91da2091c2d5882f097e23ca1a3cd5d1616347a196c18105e2004c6a98d15097218fc3cb8727002625243d88d40838b0604178834100264b1c0ff8329142228842a085a9097e224a0c0c1c51eae07140c08347151a2a7456291050eca1cb444e832c868f07140c082f103fe0e7c66b834701fe24521cfc1cd09e20e7c68f85410ffe0d1c84d875d01e217a43a0818526f234121cfc385113a1f1a0e2c18105e207141a081ff065228842a08347213603c430f918513f907160c081c505e10d06194896a838b0d0419489f11e9a224a0c0c2f109663d5c17880131f5a004c0c082f10966359c0e28ed1073e30bc13c86211c0e03c441841c599d2345431b81c5267a350409c91351ea24e6a259c013258d10c696c831b18d62c2c62c435389560d4c25f894b095e31721d7c31b14c10e7e27891e304fa17f418a830f02ea0d546de8e50840f1d7c103415580320552178c18100262f6c5d282f1073e2f4c5858bb711a612fc31f87970f3e1d7c3a782a917d21f545f291c506fa3a1c71c439f85e2004c5ed8ba509e207345f288d31e9a2edc1cf861f1786132c133439fa1ae18ec1be8797124a1d0c5e1939309f240021c8c39102a50bc65d28181133e0bc45e988d3097e06d431f879f0e9e50f41548be885e32e944cf801303022f949788bdb133e234c45f8bb709da18648f182f1072309b476842f1a39a0bc486b435390fe12cc25f8930838b13c40e6826b030e38b488d418186a606041938b3b065200544c14181830207147ab925f06a72b941a98b3b065600544cf4353830207147ab89d4868b29446d682978ffe2f920e2c297273a0a5c9ac832716520e142b287650e5a071419643418652277a14bca51176e2b945d28385235a1d943968297065b0e147498e7a852f12f4469424da3c62dfa121c1ff15c1082654e8ab716162a32103c38506a506060098e8c82530e142b2402d942e0ca45ed40138b2e093401681290682004c1cd93830c71004e12683410b6a04a401683450c6e16740098181040e0864456822f0c1e18042aa822d05fe0bcc08e82971cea023c13e4207868216740168345073e0e440c088ad1d5e004c0948637041234020c0c0130b3a09341a085b502520d1431b8ce503020864116811d1cea023c4a1827c83030d041a28ce5002600b4094859d0aa60474680401380261674094832c80270d041a28ce5049a18dc01681290b3a18fc3ce86670f2e1c9c2da85cf2356081c10c822f0c020bfc947801307ae137c08e8e75011e015c07881810642332486085df1dfe1fd487c8c7c8303090c47c40138432)))) (q (q (ReplayFast.packedGroup 6 0x3d60708e6f1ce2127c09192ab016a40440b0852d20b60dc49f3882901ea411414c867f20a507be0728f9700be06bc098905f113641840c9812b1faa038406587ef23d21f7c9ef88bf017640442479059106e058408bc3e520224154017807120c20164003852d13ae416c37f917b233242bc8bf808520a60a2c1309063250a0aca072c60f0c0a017c0d7813120be226c830819302563f5407080cb00b239bc738804b022e06a40d1901104964f7c45f81ef099a03920f7c837091e415405d815d11b607bc135825891b741648298db7215e0044933424b8346404403981a920aa02ec025807920c2064c07082d7058a0b1c757811f021a0d7c0ae887120a60a0c184814b18b6138482d837120b220dc8aa414b861201cc125814a90e309ac12b4117809601e43078605113639bc73887ef044a0bac16282c70de2123c24f9055022e0d7c82c8837202201cc1d8917b215e45fc829828b0532418a38ec04b219d1a0e20093bf10a9110602e905882d70f3482c413b878e4162003c911015a02cc09d80b1000e1a0a06bc42520b503467378e710ca9001e0038f31005e05ac82f813b20ba1734337919901a2415c4a588da81a3001c798816b20be00bc2e6866f23324174057840110aa21c42204007800e0f3c82c400781a23e5c0b5905f027641744ad90571296417421380d7205203447cb816b20be02bc632871f0e3a45ec8cc88711faa257400383b1091e3bf24aec0d11f2e035c46d902892b7035c81480d11f2e417406184010076319438f871d0dee46647a091a1010e11b47ea815d216505ae1eb80d50796416409d80b3016202b40b58683a22a40a228ac48f175105ae7cb8f3120ba109c06181af0d06127444d871f02d6415c28a844b12970fe41fe8943a7c6416a28ac51d0a29236e06180af10e21104043416b82d6368a44dd02911b63cc209dc89b027524d61e590589137226c830491587a2415a44dd05d0a46226a09dd061122a416406a8f970276226e06d902890df0f5482b413b82760364798413b8276417421480c30d061c7c22583f907fa100482d8d8f20ad1a0e017905d015e45ec3388b330b9a04ac82f8fd501c23bf42478ba907cb3b3482b413b80ba417421480c320c6036c06c90291e6204ec82d836507fa112c341871f0e3a24d46e783e48277418c06c8f3101b640a402e905d015e226c4a187710e3e1c6c338874b166621bc09d494381b640a406c8f3120ba10a406180b30b86225482b89350e3e250622583f9243124d6057917b0ce23864599886f891e04ac437489b9e6200bc814819300e2417421480c3015e00348bf866d22f6173482f83d1113524c61e8905e924f123c9554915a0c22454868905a922b417421480af122a1c7c38e86712332035406d80d91f2e40a479883fd10e200bc7ea85cd20be127c77e491b87923cc248ad05d0186112c1fd88f2922303547cb48f9825e3f52479c3c720ad11067ea815d02c2110480848db825612748958fd491373cc48148b3302563f5477e848f093e236c82c486f9dfa3f523f7d0291e6204ac89b8fd48f03257c52180f911351bc675787808733027c437426f800602ac8ae824e813f19342da809f073215ac13784208733182c30385ff0c120e64378409f8c0e4a1c32493110b6a23cc13e809f00d60f5400187ef015523ce32685b50ad61084988918e8ceb1d9c15e867491d34d7c94846f18c2e15b4325861288d3279c1a688d086a312a423483508a5b0d8c1ff852d0de2021a463c4b1095a231a46ec01b2801171e03a8d8087cb171c1f248db93ae0edc83c857520ad07260e480c08eab1d5451c420fa252083a224c33d058a2574224475591b650143aa8ae291b72aeca028b4491b326047c548d58c2e447a465c61b245d1d36113874c81c7062c0c380e327d1077e0ef9443171607ec58948bf893e0492458c055009e06e2451c32103fe29da44ec1a91df9154e3248ce50aa51e863d08d2e90df185c4374897878218bc35a43e3911a469c1f14895880242a43cd488d884a0fec3bb41fd8f361bfc8cc8de103fa386a43fc125024e0064057806c856f02ec05782b6817f02fc89f40b7816e02b49588bad056d1b26364887a8d971b2c05d887d81b60ada437c5b3212d10de3168646886b10dc21a907a8faf0b2487545eb8c0617aa377c5cf0a261bbc3eb4841a766121a283c4430a0d20de82c843320c120d6955913922e520c62558267045920be3bc860d1c1d202612984ae8fab399c8028e671ef23eca3e3c5b503711df62da93e48ef749d41ae47798b6a1554105856c8c1b183493b908e8eb3005425946a19fe606c2318c6a106b917962f285a28af718c42bd42238c92088a121cbe503fe1d62100c201048628da100c1fd040229323b0c611058e0b24809848707d604323accbe5040228d2350c19d0d4116a62d4889503fe228a3a0c22521ce048a111c2c5067a088c99e4737853a22c238cd20b07e91b0626683eb0d67042c1ce94088d43327409145eb8c1a184449a45e9933a2df419489c08ba7174c571831d16f9174e19386a08b97331c1908be68b8333d41c28d228b7f4524a1545a98402225a2bdc0e121ed154e162852a83bf15740ef4545a84a3d02047c08f124d112619e928e87d7422c9eb434d81e6018a113c779273103d61e5859481e703cc1a6839701ea) (ReplayFast.packedGroup 6 0xfe41398299a2ce3cc2139c065006a508433786e31e8224d20e3c1c70902415c82e8065000e1334484892b0802111c7cb89330096026c15488f50642230a0e3c48120ae41742368065079641641b08273051a3cc401a81c728410a36003916684e7120482b800708023e5c20e804b07d240a40ae8175202209cc0368f3084e7063c067848f00ca508433986ad037e148c12cd12b20c1092ea1083fb06c6071e91f866e82ff01942898d0320c105261b18388813b350c599407d82220434073848480cb417403e806507ee3cc2032c09d029201f40329029000e05fc0e8853109de417c1f488f8813b001c0a48065205205fc04e81ce82ff01940ce902882fb135c088409d82fe14740a4817d20b2109c03e8065205239bc73881c7033e3cc4066824b013a4d741fc8019009e112c82b871f06c2048c8bd848f0761092e7388e6f00fa09e432a419f9bf642c48c1417f80ca40a400390b7029305f482c842700ba01f40329029000e39bc738815d02f605c40bf8fd52022037c1258f31019a04bc82f819d033e0754139825920ae0d8413690611bae41540a483b1091e049c2f586310916137a0a4c0730dfe45ec8a7917f0cca052413f906309c238ac21e905a84e7065c830826d893a144a12cce6f1ce2096432a419f80fa0194814817f1cde39c432a819f20ae096602784151da5067e03e8065205205c4808817b1faa092c798812f20be14bc830851d033e416c27083e2833f39c4032902900fa05fc737865504963cc4066817b1faa05c480880df02ba05f482c842700ba09cc8298db7033e4152125c3f700f905f603e83f700fa0194814817d1faa012c8fa417d9e6204bc1e5905e80fb05f4125807d1e61092e0328195a05206740918019029501f6032902902fa44e47ea807d20ae04bc498417d80ca40a40ce807d20ae05f489b8fd5032a127c82f812f123506567cb8065205206740be8121003e07bc064905900ba0194814819d226e3f5401b87df2022058c09080dd004e0064012825920aa06546db9053051a2cc41254259833a048400f83590ff6384212bc293087a19620becf9700fa415c0be825702ba3f5401b848f019201c403290291cde0f547988059025e417c24f8499093a41648308837248a416c03f836b04b2067c82a86f103320a0c02a870904ca3baa12cc15d1f2e3f5401b863300ca40a47378e71051a452412c826d06b20c34648426da0aa4a3c0cc824a84b30a340ae8f971faa00dc0329029202206240cb84f11bae4154947824a84af3f5408e82d700ca40a40ce8007039e0d3c1ac844920aa1bec9e882c72022058c3759053051a48b20bec11d091e0194814807d20ae3e5c737805307aa08c40be807f20b61ea479880c9214e19f48bd83c7278a4162118cf31005e014c247836b06d2416c82c8d13219d05f6029819f0de105ce0708ecc814b03248e5808680fb3e5c200837d00ca40a47378257014a067c03e40a580ca40a40f78f3100b210040648e6f033e02941308de10d021c2c3bb844d0a3a176c365829900ca40a41308de10cf241540f78e6f1ce2070c9cf823105060a2c13690630caa05f49c8843d02e63f54830905b0d0a4042118d055019201c403290290e12065480880e90fbe1bec162934a814b01948148e6f033e41540f78f3100b210040648071000e02940ae88550cf21a04385844d0bb60acc855827f051a1c240ca901101d208c43ef40a580ca40a4737819f20aa07bc798805908020324038800704b21c6c1c682b304fe1c24052819520c24f04808438d83de032403885e320c60a2c384819506134b748084299833a49d212cc777089a14742ed866a80fb415403d807d00fe4e14808905308320c2440942579f2e0f5c1e7905f1cfa41620f7c42b0852418c9c890608297001c03640f588021762032c0651e62001c1eb905f025a459c7ea40e5800e364c1e9905720223f540af920520c20f3482e8837019e148c341806987ee3e5a032c1af00be04ac0988fd520be038444d906101ca019424f88bf02464aac2bd80bd20221e9c9f3905720b6138440c905c80cb039402f81af0262417c44d812b1faa0384065905900ca404407a8069022211b4240905706c204340258f9702c2176408bc40120b901a60d4831102ba02f405d901120c2064c07080cb035e3b3482b8035022e049416b82f30c5a01a497f93a109be3e5c8b981d70a5a0fc482d4069a02220dc83081af08fe061c0ae81a920aa02ec0c980cb00b201a40a5826b1b5101a6236905906c200d482a8193019601644eb88db09ae1bfc8fe88711c721b8c33b81e3071a01a40ff9044822f4154808883700b239bc738848f0932128446d91490b1903d6032805f035e04c482f889b02563f54070812301ea3e5c26693a081eb404441b905902c20384091848f01e9019602f81af0262417c44d883702563f540d180651f2e045c0ae92dc822f4164955848f01c203d6766905713ae1bfc8cc885520b9039602f81af0262417c44d9061032604ac7ea80e1019601647378e710c22181430780e51f2e01c401781ef05ae0bac16282c720aa3b3482b80f520b220dc12b81171322404208bd0610326032c0b0811684af02ec13f822522fe123c8bd89d6822f04e482a802f20c2016408b824b0297414c141814a849701c412b829904c2418c042828b23e5)) (q (ReplayFast.packedGroup 6 0x41607a807b1f2e0f6c82e804920be147c27c802f1faa37ec206840f20ae3f0c238853313c903d682e807b1f2e05741ed80491bf6103c8c185b701a1012679880cd0091029e290802f1faa01941af836b06e2415c82c84710922029a052c167002101ee0178fd502da0042024d05f20b600bc7ea8f3100620164032905d0a3e10a4917844f0cda19cc33b914d0dea1c2c22583f9010e01ec02440878e964534214851f20b6019421c843d20b2418c2488e190ae63b9c26385c30c7614141b3879121e901ee82f905d0a3e3cc42148065005e3f54018922f0cee1c2c4a04049a0ae2c441f79058806f350c9174011814a05ec1308f31002203d402a802f1faa041406f901100f6002406e804920ba032401b8065000e094459983f907fa19c482d836b242216b40f1906120a610a4043902904ae0ad483190550332171a07ac0a5009203d40bdcf3100ca1db2082c011009200bc7ea803700ca0294798825116661db41fc866f04c21a3c083846d01ea15ac10b40f584c202040038adf04c902961ea8011a0ba415c42a867d0d2245ec0328da31e6200bc7ea8037014a417c008846f01ea04140b588550cfa1bdc8bd8679080201c402e836117521e6c1c586570c4607e415f8ebe81eb00bc7ea80df20221fb4955851520b1004642a867d0d22032401b80f50022041a052c8550cfa1a4406484710f86004407a4049a0ba03240178fd5006e01940bd905f0092415c238885501ea19f400882128093176c82e802f1faa00dc024905b07fa109405240498092246c0178fd5006e01946ee8250809305ec2ed905d005e3f5401b9059084e02941fc83fd20b60dac2d6905d20b2109c82f85db00ca001c830851f089e0124798417b82f605ac2ed905d005e3f5401b842702fa415c20080a482fb0f4c0bdd05d00ca3cc46d18914810f00bc7ea81670a46021a0a5cb1125061f0a04ec3c70796027208bd42124c2223204ec09d033a1a2c0ce905720ba14740328e6f1ce23cc4a1086770e16223482d93e70b0e15f4112409d92f240a482b905f005e3f54238802f1faa0194955888102be4042017c149005e045c04e905701c241741d8817d21663cc40bd814a82fb13b4251414b9b6a3e5a08ac0350b99027682e83c720b200bc0328007013a1c7c338817d20b604547cb8b330531045620683e8813b0f1c82c809d022a045c82f842700a600bc0a4851d00ca0a3479880cd0296063c2258f9720b60fe459983a90ce61bd42b5850f098e12441b44115805e04520c7c1490a3a03340a581a1089505f608b905f22f6071c9e2409d822e00bc003809d004e0dac231905b1c423e5c1fe817b07aa3cc204ec46d20b200bc032800702fa0f54798809d0e3e19c45998f97072e0fa204ec0cd022e417c21381490a3a052c2258f9707f202720bec47d08da416408b905f084e052428e8065091e130c39c873d229a1c7c9e2905b02fa4a2c29c417d887616b490d83f91f2e0324225417b80ca2ccc33b870b0ce61ab4062802f029214742258429084a418482d8d9500fe404441081ef2051052e017905d000e0fa40a4851d019a035a08bc14902fa00be0a4851d00ca05740178f97009605ec0ba90292022063c08b905720ba033c0df86ab0ce250840a58f30822f00bc7cb817b205205d4808818f02ba052428e806520ba033c0df86ab0d5e19c4385828d1e62500c06b804d2089035e1fc840d01ae112a017c14902ba147408b9057051a3cc4017902920ba021e06280651666021c33990610d5a3b52017c28d1e6200bc08b905702ba019489c905d046209441fc83fd0719045e0ae811700760194003829904a32ccc0628d9e838f123c12c417384fe03020a4c14902e6510482b41a187fa3e5a043c0cf00ca00bc599866f2332021c85383f9128505ce0b9905f20ba019400381c720c2147c21481a12052459c798942104a219dc0ae870b07621dda0d0c1a120b9071e1be8173000e06ac8b383d9087e432a0b9d05d000e05cc14c8273038d0ec600383f908020fa47cb427380ca0f4482b94210ce61ab481480cf02ba368c7cb81752022063c0df8523240e41820b9d05d034205cc82b41a18342473c79841a182920444032815d02f606820e3c149022106866d18f968293071c82f905d08da05241d8905707c6416412c827303423e5a1f1c065079e3cc4a1086770e160f8c446905b27ce0fbc2c183f920c610ac3bb41a1838e0ec482b814920be41742368065034241641e78f31284219cc37a84c307c7149428f902920c210fc85d41a18762415c0e3905f20ba11b403283ab17520f6438186f50986149428f902920c206840bd9416876305240e3905f20ba11b40328397071e0f541e38f3120b202747cb841d2052149412c892a813b019459986770e1602742489061227240a463283fd0b5a416a04ec065166619cc37a809d0986416c28f83698b5a41820a4c1c720be41742368065091e319c0a4905906d23a1c1ea838f1e62445c37a84c30a4a40a420e8f97013a0e361fa905a86d3071c0a4905918ce123c82f905d08da019400383e91f2e09cc82b83d51e62445c37a84c30a4a147c814906103420742139cba9007610042a2414998ce41742368065000e0f3c1e38f3120ae3a1c01a942107de0fa4337905b1e021b8c0a44259892209620e3d05d08da001c2409057038e) (q (ReplayFast.packedGroup 6 0x8fc788403788aa0cca017c8e101f203fc4d68e99182100461b984a8801f30e461985bd186d00362138894801722bc46481fb113d002634b835c800f187431d818d0efd001600388f30016417c0178fd500123cc4018800520b60194238824b20b9002e1e5800680130f3c003c00b001240a40ae80111f2e417400380cd0019001e002905b000e41649e291fd0cee002c004902902ba00447cb802f1faa019485e800d84b63cc2005c00720b20024814800520b600bc7ea806520ba002c85c8f310062033401b400ba0ba001c82c800520b639bc738851d001600347cb80c907fa508a006cdfb033e104c729400ba0ba001482d9059085a010c7984007801240a40ce800700160744006800b091e0024814819d1cde39c409385eb001d010e0049029000a416c0178fd500ca00c40668117245e415c33b870b08960fe41fe890b1f2d003e017927f20be0024814819d1faa019400381cf024e4aac99e91012022234409b8827028223aa006c00b091e0024814819d000a416c0178fd500ca001c03d824903a2404483084e1110a135c12e400b891e0024814800520b600bc7ea806502ba002c7988031001a029c03d901102fe14bc830905d032e13840669370801b123c82c905f0922418400680191d150036005848f02fe05740049029033a00bc7378e7109e2049c091801107b217ac0138f971082034c1b784150751002e24781950013002482e8523019e001482d842f005e3f54032800b20b2003482b803f06c60fec08b844b1e621c7c1e686f7227a417a006c13b001701247cb800920ba148c0678193000a416c032800706ca002c82b83d120be1244773870322f61ab438f80691039002e002905b06ca002482e8523019e10bc03283fb022e112c798871f001645ec773400b801200bc248892701ca417a004c00520b60024212905c8013003c831800d20aa0644005905f20c2001482d8077005e3f5400380091e6200c4065804d00fd0026830800f20c6001c006905500860024040804d850606ac3f040098016417c002905b005e3f54004805d20b241741e4905708e20fec0264081a0c2003c8318443001a4154005905f005e3f5400380491f2e01e4040815f2022069c0f540818322001482d80770e121a9c032881d20b9003e00780491f2d01fe02c807e801f003482a828b0322002c82f800520b601dc0178fd5001e3cc402c8031019601fe88e85cc801f003c82b800d20aa0a2c005905f0792416402e905d0322001482d807700ca001c06785251ffe1f34385806982ba035c710400f8016417c002905b005e3f54238800f001201341fd905c809b001482d8363005e3f5401f806507121be40ad810702ba057c184400f8016417c0069055001e010e067905c801f001482d807703220a2c0268f3106c600bc7ea8471007e01948bf91ef0d221bdc8c6838907f20ffc7cb80431bf64e040ae82610f86003c88c82f520a5013602c80cb223a0452006c00b20be4184002905b005e3f54032800720ba012406785251f2e01e44ba9063001a3cc401881170b9a415c3368677009e1b1438580d701364464026826120a641140ee82f4801b01247cb800b20be4174830800520b600bc7ea806920b20f5482b83fb001a0fec8d04069800e01e40d6843f05220302005d06104da0f4482b800520b6019428e905d022e0f5c798400580163e5c0029029009300bc0528fd48017021c0029029005e3f54032800720ba033c6dd80bd0876418400581930a4606fc0ae815f01320554808400b8092415c00580650d5619c4a108f3102d6019402490570d5619c4a108f3122f60014814800b005e2ea449380e4800b002c82e893500ca012482b80691e62508433b870b0cda453433880cd00b202740408f9700161e6c3f9807b033a0064808807300fe065c002906080ff109c03f800722fe09fc060843d20c6171c2e190530bde0fe488c40a781ba1fca04ec04920ae019404e866d284201a4798409d891e012482b800b229a2ea424f905880d301a4040c04920ae00bc7ea809d091e0204053905920ba004406484011752109c0ae816322f6404438f92730335029e04083cd0015020604e808100163cc4062849f1e62123c0249057001600bc0329059119619b48a689d7093a20da04ec02f1faa01ec8088163002101ee07487f280930f44005c04901ea002c1e49056801702740ae8049001640440539061032e00bc7ea80df00f63e5c82f905d0ac2034204ec0f500f63e5c0248043014e4184005901120be00bc7ea8065000e02642068fc320ba415c28f8471020a130c264848f0c6e02746bd90b902be40a2082c02f1faa037c032873b0d1e1f0c0af80d081eb01ec7cb80490086029c830905f005e3f540039059092203d404c83f9081a417482b8ba9284a468207ac0a720c2417c82c8049005e3f54005901101be01940ae814b10dd0126053906107b6012482e40d184b640a2053d35f00f63e5c043c411081e0342005c00b20c2069c21d807f000e03a44c88d99058a0d0c3c4400d8dee1c7c632400ba0ba01ec7cb905f07b6019428f80f5020a05c48148193014e033c0df86ab0d4e1abc39e870b0346002c82b840d0ee20fc421c8441010d002e067851f00ca064c0df86af0e161aac39e86910d4e01fc1ed802f1faa001c2e487710012002c04381730019) (ReplayFast.packedGroup 6 0x50dc84f86890db209ba0f5c1eb03c307fc60a8625057a08840f041eb83fe14fc0f588e7181603fc7629187032907ae4a98221057a18940ff80ff066a1b6c170400fa202035c0ec81a70b3e190c2d08149001e07440f981eb03dd07ce11082bd0c4a0cbc16e81f30db907be6748d41129234540f784f90e0e354c3d8872b03e71cfc9b38d6683df11546ea8d6683d7440430a9437213e1b64001400fa20230bc2b791010a7e4a343ae871103d608ac61b8c1f181e003c09b41eb83fe14fc946875f0f0644040a585df03c714fc94687650e5a16f44728c1901fe12ec23a85f10da907662cf81d883c3198c76241d9a202306c0a48d2f03a3088415e86250a7e198c94641c7804a006487390fc829316840a441bf86aa035a0a4c1491785069e31581a6829305245f241ad878e072a0c6d10109e207343ef8184829305242b785cf01fa44040c681ad20e106368808267031906b61108b66831b234c5e984bb0319069e9d884611a4e06761e3819a831b05242a38be916ce2edc2d78c67174905262de8be881fb440473540d781ae03f48808b6681fb03f406b81a681cb167c5ed40d78b42039407e9101158e035c1108c3881f30ca44b040e581fa167c88085dd01f2039455e853f22b62aa415e88a10682099c55b819d155903e62cf9101185e03f429f814906fa157c8ad9101183603e40d6818d185506b63af87830eca1cb47618c19072e20b20a4c0fd01f2191c301915b2202052460d859f185e14fc52e928d0eca1cb40c68c2b1d86306424284f50c7106361338638829303f42ee910101ca0d0488085dd0c8e03f42cf80e50c0605242ff915b244e2af430a818d162a0686a1b8a26831b2aa454687af1539052607e85dd2202039455b8267068103f62cf80fd0bba2b0207ec5dd220230cc0c680fd01f217740d081ff26261b4c39187ff1aaa03f40d081ff01f24c4c36987230ffe17740a481ad096a253a0d6c5dd22b634c20a4d0471bfe03e47f480510292191c301922a834317746b24149829203f407c85dd2202167c1be8327167e2bcc51982bd01e9052632385ff0c2a05242cf81a125fe4604a1b81108343063407c85dd22b606b20a4c5dd1582177432383d5220239ac0c680f90c06456c0df84870a261cc40d08149209208fc79f41bf890606b628987311fd5068632385ff04ee1f4a0c6c18d0b3e099c07e80f90c8e17748ad81ad0eca1cb40df81a106520c9c4fb897b08a60eec23b89da837f099c07e85dd266506b613380fd0bba4ccc13380fd0c8e17740d0826706520c9c4bd83bb13b6441450c41a181fa1774976418da2b644048b7417d870a4e9423b40fd8bba2f7a07cc5dd02fa2f7c07c817d0bba253c07f8d1881f316840be85dd17be03c4323860302fa177426c915b0e62209469381a101fa063407c894e831b28244ed89ff1436222c2238459031906860be864701e2180c2ee915b177a068467e8d27065227da0d0d15b0bba05f45de80ff125d05f607e91010bba39ac002822120ea05f407e864701e2180c0d68d2703422a720d6c0fd0bba4404072896a82fb05f407e81a794a2068611080d78bba440406b417d81fa177488080ff01ca228207ed10116ce18e432380f122022d9c3018d272282306203ec6ed034201f41208bb9095605f41cd8637064e0ca418d888301fa221c105820d09ea0faca1c848480fb1bb40d3807d095613b48888e9a80fb12ac0be807d035a12dc5e183270642099c58641ad91a60c9c45b41a78aee06860d086ed034e12dc4a841a783c22f941a6832706520c6c59789f9072231820d0c1a70dda15041a681ad17860ca418d832113fa318c1c881a0835b12dc30f88d3127218ec84d84591eb1069e0d386ed126e13b42ed855d0c3205942dc91e31675069e49b85410dda12ac27681a7166a18ec84d87970f2a1d7c16082cf17d1069e37681a721ae166457741a786fa12320d0c905096e327a0cfc4fb1409067639a80c109c60ae20cdc4610d6903268138f19025e3eda062c0c5019a032477b40c59e4a03147c441979f063e241fd8f868297064c0a58d0f032e166c611419798060e142b287670dae14fc0ca80ff11bd065616a85f110b5064e30a87990275052e0a581d917a603cc6148a590b3607fc61189010c3230943ff875d0e220c6c6358f770a96309c60185bd026e30720c7d1c91315063625a852682ff194c203417d9b16004a0bdc78101f603fc4ac41738c3e38fa0b8c39b105d055e1ea88b4813703ac04d40998bee055c325864d0f26083c13a91d9034a475c10a8099262d05b62ac81f282d7133484e4167839a3b441c8910f04aa233c15941638e0e057e88093f882b711548cb936482ab04ec5e9414b86422fca09dc31b18d504de2a387c4822f15044638700806f1c9c3a18036822b11843604107873616d430b86491d761de42b692690c1e401c17d81058dde2c1c22487da81eb07fc2b2918705a903a67f386451fed039611080d79cd60012069c0c90d0503467708be6819f236400a85d2818342348ed40a79d1e004a052c31f11250276277870480fb0e6c2768c6f09ae014403e409b85c6049204cc09f1d35021e30b86cc81034d4c55e8b4703f62f6a005c5a9001501fe32a85fd061d01ee27a8e9480d3303c2238c3880cb03ec07c8b58809b4e04071404984420012021cfd11fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x150455f4085914244040428a55150a022629f8a810f6211549a68724810b03fc2c88abc807b16842cf9101034e166c54a8a970a7e2b1c53e803b9532229c548401f80022942007c6b1034100062cd91010002167c01c9101001e000400f8ed927be04947b6887f004a08e434d89fc807337fc092401f8002003c00f80d707ee440430a8f5f024a049c00c8027015e02f404b83c3228616dc77a83d8803f00040079101024a0064a0f4001801e00f406180010e3a4404061800f007a00043ef83c50186319c3159101001e00f4000819b078e0a741df83f111ba08e41e7859f0ed2169c236801f00721624044803b204a40842008196807700ec098808511a6222c43d81d1111102268268495209500e606b800f0b3e030c88085a718ce18ac01e800103360f3c1e388dd04720a741df83f1003e1da4230846d007200ec042818f134627640e889da80773e3c77c8f951f223e4c01a803a810b15fc0b08f15201a403c054900b007704c4125403986ee406c06290251ff640848118f7d084a00ec1aa83632126407c1c485d9027a04b4379401f88c211b431b8039010a032400f81b50112031a064cbd303fe3382063c3771e3e3c6c7898f251dee3c8c01d805b03b6424c1b1813f21b9022611f80c720563dfc7fe902d0112129c81840c78262400a042c8d303fe243201cc589047e00cc01c8085026249042e64085a0563dfc1ff902c8073419c24a906c803f063c0ff89d88003319c230859f0c56035c8808615069e1b0c74b864d078e0f541ce93cd0fbe4a4c0e581ab0816007c6ff835b06aa507c34d88b900020ddc064803912ae09849cf8423018e064404240c79f7208fc7834085818e1aa404281bf0cf204b602d93fc81933c247e78fb71f52186c9ff40c3807a167c315800f2202185408881950fbe071c1fb83d5079e0004061821103b203246f593f28187071c1e783d507ee44043ef81950186003c088803d0b3e06b2064c00102ae032409641d98192255a0e3c03d001e0654061910102221854315850327e6071c47881bf03b226ec110887683b32d4c5bb41c7a202044430a862b0a064fcc18d88d3037e2f7c1108204837f3c2c7ef81311f7106b600082611cd607bc0f181eb0442268418d8984832b0d6c06b40c3801e044406181ad077a0f1c1e7859f0b4218ac8808615037e4e140e3819503b106b606b859f06aa18ac8808615270a06b20f5c05f1426265c0ff83350d7e09120f1cf0510ea36c43ea40c381ae0d54061412d8422255c4458fcf1f963f2473e8fcc819308447828e491f7a21d43ea8e7d0015030e880812d270a167c10881112202168431586150192030a0ecc0c304a62d8c29e41ad88ce071c0e586110ec5065633d80c282af000410881571f8a3f3c7e68e491f923f2c73e86c882af255c56582211f5504b63ef83108193184430782cd0596072c1e783c7077a43f45b1805681871f7c189403d801e03c401e8e97117500f600788bb01ae440431583c707aa003c2cf819501e21854236846118ce1b0c1ce92930396194c326840b01ba1f7c9e680c3019200f409782d311a500f61ad941f007a03c434d8377025a055c02e93c506ca076437f81ad1e6d055e79081571e65076602e93c506ca491437f8efb035b076c32d412d9e6a055c79140c9807a0d6ca0f8f7b019208fc7818f451e9249147a540c9a0da41a483592451f31030e00780d72202030c797900f06b6106c81340c381e2185431b80c31e523cb47958f15278a1bfc38191990dea377c2628ef9025a242c06440c3825e00c426286f50ce642f42e680c3019a145c812419581e237fc45d8461035a3a5a032cd1d00ca269407f898482af04b43644145862a0514189414b91a6039e18d88f081570ca4364402f9e7204b47b68f1a801f16842cd800f005e167c07380ab1aca44040d381ff0296238c6098c0701fe0e1407ac17d0be203d20a5d101034e34640a580ff129d052e15e81ff01ea4c4c1c286d30e46442a0a4cc31129a358c68b81ff01fe19d43ec40ab8c5644040d380ab01fb13dc1fb83cf02ae038c23390c306a102ae31591010c2a23dc89694371cd6182405540e78c56440430a859b01fa167c5ea80e7162a2ddc18e8add286e427c3f180ab8db202aa073c59b2202069c5d7859f17aa2f744698b9f01ce12ec5e980e98e0e0634288913681cf4dbc3c18a9304ce2f4a017c00f0b3634ca007c5a102924404007859f005e069c19380e715ea2c945a188b3044203fc100931302961b3a073c1490b3e003c880802f034e0c9c30a80e701d22bc40ca86d30e7e4d9c5a04195a202069c2cf8327164203fc57880812625052e15e86250cbd03a629f81ff251a07443b38aeb0dae03fc18d819515ce2c5457440e7914a0744457402f864e2bb40e88b2c801f07642b79101001e0fdc73582610b420524315859f034e0f541e787e304ce07ac073802f0a7e07fc94681d10eca1d7c0a5872d0f06078c1d18bff11ae1ec4600402f87aa0fdc0178c11123a07dc1108fdd20da04b419d902e805f07cc11088e1180a308401784bb088e03a20f9c1ef01fe243449d844720ca11c483641ef9fba00047ed8db11fb1039e9f480e70d6907ae13081eb1a22251c6168d4f044212ec833906d1f3236c4834400f8b42052406b91010c2a190c2cf81d9034e003c6b481ff03d6) (ReplayFast.packedGroup 6 0xbca1788ad1c964524900830f1895026e042804f0c66118430c86530c9a13cc27a8e1d06da166c049c55b03ca022600d85be810b133c027846126ea4ec43728e970ca619343748e1d11ba079c12f92011289013e042804f05920b1c16284cd1f7e3a1c054810c810b013c04282c9058e0b140499251021a026c7c6404f809e0b1c164900907360b1c164804f010a1e3c08680c52795013e04282c7058a024c0298055009e22c40548653099e062c0444085858a0b1c0428093099a02a2049c4610b6e024c1828051037102a623090130ca613d44588e970d8e097a042c0a9010a132c2768760810b0b1c0548085022a074a042c08501520b1c08a40a98c1602d405480c31dca49d2061c0a9058e030c062c653042a0cc2061c4cd017202d4230937b0a3202be1e391b88153182c1648619230a13b432a85b1115a3d5c086409b85920b1408f910c8113143c2f44085823e0bac171877a80870e3c7df403d8a1e074c17f803d000a40cc80e8f1d206e3e0411f83ff151500f60d981b6807318bc1e0801b02da155c2cc8de6805337c46f98654803f343469c40018b364404000848f10fe167c06b86430b4200bc0428029003e00048808615007a00e446980890d62026c0218bd716be2f540548b9c81372d645d78b9701522eca021c03917be000401c88d3010a00bc04480290a7e1c045d24039a202000400f8029010a00bc021809b00720004042802f2202007c01485a1007a010c04d80af0a7e07fc0f0928d0eca1d9c3a786d719ae0004042802f01124404223943d1e9630640959312815f00e4919890712461d7c3c18a9281372524021910101ae000400f8029010a00bc2d0803d0c86185404486b1013630446678d110153088422393f320d9026e2d08d690002021401791770e56199c880801f005200f45498ce8808735948808001003e00a4042802f0b4200f40a481ff0086247c4878457095a0e141948f4b16721022021d10101ae000400f8029010a00bc2d0803d029207fc18d848f0112010c6688c57088e413476c8127028a09a4855404383fe114c07f86d502fa0af4603403d97a6343c229803d1a9a338c49e81ff01fe05f201ec623007224ec6109177057a088444840398c46114c24781ff24661d94396917710020af475f402f805e4404000848f09ea2732017d1010002123c01c802f0002123c880803d24721222017c0850052035c04d801f000244041ea835b0152166c1ce941f091e3b649ef869b008600bc4494043833e2842017c48f1e2e010c25a812f27ea00ba04dc001091e057a042c001091e44049fc81950a7100e62cf803880cb07fc4a440298002123c88080650002123c2898001091e440443f80010052234c5e984b5010a007c2479101024a049c0128e27017638e411a8f16810b02bc06b809b09ee13cc08880010052234c0428bd3096a0d6c45d9202815f02143c280008137000401488d3010a2f4c25a848f1eb638e42898eec810b16dc27792f30002123c06b85330a76376c28d83570876000a014d1010002123c014806589de3db49fc85348053000424780290b3e37fc880812480530004247910110fe021401e80290002123c289859f003e0004247910100ca026c0ff87a1008602a62cd8e6a813700042478fd11f9e340c044c4b1096a343a032c48f13ce019446681ff0c4e0af42a087ff06521d7444786e0810b440400084f7091e273201ec001091e44049ef40298002123c88093df0439007e52883411142000400f84b1153a0004450801f096a440427a859f0b36021401484871d3211441be818d155e29645e98ab10a7e142a014c001091e228400f859b096a00a40b18ab08053440406b80010216228400f84b5007a0d5c0e6816f22c22f4c1f58029166204ea01ec03d22020004450801f0b3602142cf84b50f1e39ac0448bd301361164555409b955e0af429f810b0152026c89740a9857a11447b081f5145e0c6c8d18c6a81370df491340898002123c0b1401f8b3e007a042c6230c4e296a00fc01f01ae00042479101010a29047af8ed901360c441d740858b42065400f88a10002123c8808ac724723b649ef8125024e27349fc887f1a4e060c01380bb017a13c41f98b6307e217547b580851e961694390408582563ed47fc8fef1fea19a47fb403da202297200fc6150b3e007ca1b8a27162a28c200fc64b0d62452c1ea8b1b00d90006000800f010a0004007803d003e291430a8b15011100f6000800f007a02162cf8aa0807b003c0008a7f148a228401e8a8f2202295c5528085057a0e1407f85410c4a056c54f40858b362a8a01ec001001e29148808a57057a007c2d08ac70b36167c5518aa10c4a00f453f8aa50a7e16f4042922706fa3a9c54f408986362992042c4510eb62a7c3ba8136807b0004007801f148a1b7c84f83271459007e000800f01f22912007c001003e003c1a0403b860e17b423b400f803e0004007803b220203a4450803d15062acc07f8aab08aa126c2cf8aae807b44040d38a9c8077003c00f88f70325003e00f862b0002228488086150a3a069c01d879901fa298c25d800e807716845639101034e167c2cd88a1007a12ec54b8a9514fa14fc223803a807b16842cf8ac72202069c2cd88a1007a111c53e8a55150a0224543403d8b3e166c450803d01fe021455c8a871b4e)) (q (ReplayFast.packedGroup 6 0x21c6a0808919be34142da86170c92351c4948d3f097218fc3ce86670b3a352422385490b2e3512044c0871a8221642cb81710022351469f8d250ba21e74333808519be16746a491c71a8d021e176930501e6021c3cb863f0c760abc67f84b900063412043c75f0ffe351a042d311259101de000930480eb0c6c6348223260901ce0098091083e029a038ceef0c3220a2037c0471be1013e9d18110809702ec19f814f030a061c8769121062500e604a8e068057013c01580390c76202c015862110220c6c015861d10d200e431f806f10461924162804b0f82219c25e84d3109901be03e802a80a301f431f404b8fce21b40ff8050807320cc3cb87730096022c43187970e8600ac0398077007201c4037807501e6021442840758cf63b42038c7970e861dcc015807500e203ca03ac07300ea21440438861264620ec84a85ed22e901c601c81f50ee61d7c727829701120c9c9c587f080731dcc3a180390126021a037c74300e601dc037809b063601c204dc743102a0c6c0374039805601cc03b86490072393c42981811c621e9442440398c9200ac039807710a238c442387a50072143a045c7970ee6167403b807510d616ac2a3932a80e338c440b406f80e601dc045404b906601bc3cb80a9005603cc430802b01e6026c130879701521f3c5f28617009601c449487d080e31e5c389807700e2217472187d1262220fa054c77300ee01d42d585ed0e8601cc03b84eb10ad026e3fb83271015022e3fe8e31100501be3cb8773106601bc72783370f2e1dcc419806f1c9e1d0c03980770fe2022c04d88531c620e44424409b8f2e01bc3b980939c9e0222045c8330f2e01bc3b98e4f100d01be3cb886710da1d0c015806f00e601dc03a8dc910d2202c18d832710461fdc32482c51da2094c76d860d109a38c442b40518ffe3a84727402b80560142044d1bf103d021e40d831b10090216718884680a320cc027c3211015012e89181588087107429d402b805621cc017c4dd000100ae42f887300561d24017804300961edc18d87b302a60ca43d5404b805e010c18d800100ee136c26a88151086088c060880c8087000426d87fc805f202c03b80731c621d1c38b87450e5200042558e810c2a01c43d8810106361ecc3d587990f6a1f7472187bd0b3a1efa015c00100561354427402b900600ac40187bb005e211432483290f9600e63a48dc2805f0004255861500ee01c407f917706361cac39788170e2e1a641118329101e1f2c87787990266101441c402b8636205a011c17b114100861958021064e267a010c261002a098459d401d976a12c45e04011803a319c001801118ba1c3457f84cd08c2225c83f8e2122fa046c28c90c90b361f7c1cd8dff0a1e0bec5278a24802300441548021003a0e6c2d140118022008c8c9802100060bf400e84cd18ce11b428e848f00c6171437e85cf09821ce48a6931f21064f141e3907c804700741cd802323220084001839d071e00ac017811518924dfc12982a3069500be01092950057000c0314023804200741cd837d18ce000c011832117a600ac0318bd880572fa40318d6f1746111c068821e8047000c00e839b00420df46338063198635bc2e58c811976329c2de8ea680431334001802f161d00767df84cd003a014423080e1245500760018023161e000c0b5937b0ca6319c7df8e87021e09f411e8023099a0a7401083f1003a0f82010c10f0a1e0082011ce8718ce143c001816b1f7e1334247800f05520a9c1f485a30ef2041c3e3402185f235bc7808a8b0092303200ec0b322cd004626680030c9a4dec2ff84610c16181c0ce90728007118400184cd0022007402a8633023a4354044401d8006186401e80110c6611847b240119f7e3a1c0289014800700f4027863308c2186400e8003004201e401183dd0c25000e00e80111d0e0e3c23086b30086042402580850c661864015800322a607b417f864b20de093a001c46100223a1c26680af18ce004474393e308c21acc1c78043021200ac00e804b099a00f4042804f0c66186408f8003229218cc60b9131062a05d42f2827c8007192404480030692459a00ec0111d0e0e3c23086b300860424027870d023e007401582330071007602580b68023010c26684610022404c80a401180861334633803d009e18cc23086190ca6193427684831c3a021c04580930ab600741ba801120fe4af2049c4cd07824fac1ec4043899a319c01e804f0c66118430c93cb00863efc8518d270ca619341ce811d06622594049404b809600f415480850b45012e2668c67009e18cc230870d023a026c303907326be012c06c916681371334230811d18ce013c31986191dba244c04d80a9022a14ac96e9013267a194c04340a9823e0474386801701720434172851881374f2c7df8653073a0cc4015408980960dac1d240878112097a025c24f224e000a01ecb0707363a1c6cd839b1d0e2c1c633803d009e026c70e85550b6a021412f90c5128900f6027809b1c3a155423080870b6a02146338b070736383c7438379023a4fac08685670efa1674025801304be041401e409b8c9a3a52042c0850736026c36184cf08c2404c042804f0c66405405486070dd202d41c98095074a4d545fc40b588c2186498f88ec8153013c23086190c660214267809b20261b0c80a836d0dd2) (q (ReplayFast.packedGroup 6 0x6426f822d1c8a04ac70240198ca21864088853b079614dc927800d0c2e185432781ab1d1600cc01280191c120bfc0268293088647ac9cf80d503ae0604468809a809b186408886170bf217d430a864f0b2a168c15582ad012e075c0c080c68097194430c92ab0585011e6c68e2f0ca21864327812b034600a4070804e806738bc328864f1b1a04ac77e8028805707344188208804f389430a82fb0ca218640958de903460464027401782563bf46f4400d804e00ac2b7848f0bea17f430c804b05ae015408e800d05e60d6c00b8047093e12741e880590196013411480331cf23a1473b8e7f1c1a10cc70181fd025636e49d08dec80b301647148e3b1c66391c7208e37050e066421980cd076a47f4048404d808e185c013804b0bfa01542fa800d05e61854015849f07a2127400b805906b6047408f856f091e19442fb86190c9e17ec026916b0146150c108938b00e201b499f8261084637dc80c806f00b637b409580be80df3b1c75e8ec11b62371202dc0cb00b20a1c053808b0cda45ec46583b7025637f2026ce4d1cca396472a8e571cbe10cc143806f0769011e00b8027009617f402a85f5001a0bcc1ad811d023e0b5c1a7802b0ade123c32885f90c2a186432785fb00b64bbc283806d009a011c03f8e251bd204c49d08cf712aa10840c0407f808e1864019807f1c5237b47398131022206440ae81bc80ff076c11f82290142032c4908e3a809b39147418ecb1cc6032c143804c80db185c8b5939f0421016e1e0802a802f00ac1e0805b009601542fa811f005617e42fd932525de0a4c283807f01b201b400b90b480ff012c08e848f0c3236840238d7919ee0f6202dc027009617f402a85f5001a0bcc1ad802b0ade123c24f849d07ae36946c38d7f1b2e3644219805b050e0edc6ce806fa3fa024a006c027091e0d540068d8d01b2459c03f400d8096009c19e835906aa0474006848f0ca21864037811127420bc2006c02706aa127475a849f1d4a0d6471780cb00aa001402582d7005615bc2fb864f07a208a47518ead1ca2148c051800d1b810156015858b0096123c30b85f70c9e0ba475280c11ca2028c18182111b8201541308ea31b623ab2060c1f500960bbc01382e906ba036c015858b1d4a161475c8e9f023e0a3c16b834f0ade123c30a86190c9e166470c82b30e060cc490a91f906723ad424e874d1d6102fe4aa88a118ea008203fc3d700dd012e01380bf0056185c2fc807f01e635a461786210096444c2dd93628097009c3f480c1005601fc079861700964e7c5ed8329142e17e40c08f55052a4d8c21e814c8097185c5ed8329142e19440e1804b1f5901fe32886170c2a18643278beb1a462b246b581ff00fe39446ff89551dde03fc01440c1804e18545e3861701e63a3205fc599005501fe30a82fa804f01fc06180c10556193c062861505f200ac2fc85f705223d9c0f49363004e048203fc0c301820aac05f802b0c2a0be474f86510bf217dc327806321c601fc14a91ed26c5030630a82f90c2e084406040c38186031682082b6818717d42fe861501860a441478c168187030c155929d21e64ac485a86170422194430a82ff2892374471781df018a002a061c87d00560ac47b382610ade123c30a861907820bfc6e68e2f1d5a3a942138db1076e3a8c37f811d233233dc7058bd08057185c30a802b0b4501360ed823f1b5e163a015c02b01b2030c155848f0ca2185c30a861907aa178c10883d7079e459c03783f705fe4f0c1ad8203009a031e6b7875511a23f4a04dc7551bd100ae061802b0c2a0aac328861704223744a2482ff0eaa002c0ef809b01b638bc062c13103763ac448b849d0a6d026e2fa85fd1dd20bcc031402b8c2a185c1558211054a030c2ed802b12aa1d546c18e4d1ca2016489d83551c4a395409882871cc61274732809b1cbd00ae15580c30c2e084415285db04060fe40628d831c9a397c72880590bc6033489d83551cd2389472a8289005503161558617010100ae0c8802a81871e1c147823b0556185c17480c18102394205dc4f1233502e603a8d5d1ab204dc67340b780421b9a05ac63916cd02be1058808814b184415d87eb091501463ac8b3a8043014431d861d014a000c5a480a5004227b40018461023a18642a98b3a804302940018b3d014a000c31f84bf004222da052c0a50c7e02bc25e8b26815f2edc98480a5815e18fc31d861d1d92165c31f8075014a12ac1339007117a044445d80a90282084404089911f51029631f80b504564b7499e80a4816b18fc2558181271602a418f82671179029605480a5097a0c7c4f840af844e18fa054cc59097a23c2015c02b1b11029e015812c813f00ac1c3409b805610c2049c02b1ffd02460159278811700ac8bf408980561972013c0eb01da123c0708089093a009a044c58100df01bc7584027804e449407693450782047401580ed01d6037400c802507ae164c2c080051d4a3ab46c68ea91c1239440668ad2810f27b480a4085870a07fc07a40778b6a027c2a84075979202146a5807700562f2403a8c1f057a02146a584ab09aa137426d8d251a7e24e468292370c4e114c07f90ef0a1a1cbc396850109fe1a5436d87330dae17cc099813505c245e424b82d501960a1c2b8929e80eb2f2404280751a9502165e49343010e350404292c92632) (ReplayFast.packedGroup 6 0x2542d8834d00421e5c3b9874300ea1144035855d0c6e02446bb8541212a45d409c8247062a023c2d184af211d025603786091b8600ea03bc07d00ed024e037803b08c201f427a834d00421e7c3a787970e861d7c03a84510ffe159414b837d066a0c840788e13012201de64f8caf09f600d2037c34d00ee00843cb875f0076002c04a850f012e042c0848093244e0df48e2924900dd024e03b8093013207fc82140998076019c001800b012a143c04b81091d9a00843cb874300d62f947078bd3232a01d204bc0930076002c04a850f00ee00843cb875f28120df48e288a317c902560fa809380421e5c3af856506fa00ec3ff8077052e0cd47ce91fe80ef00843cb875f0076002c0c081f50aca0df403b9409052e03c419a407780421e5c3af800b030207d43ff8067271626f2037cbe5188a0c840378cbe80d701ac04980f280d7002c654404180361dba01dc34d0016010401d806b1c3e01da035c0210f2e1d7c18385e700d500ee02080210f2e1c9c3af809300760e1418381290bce0b4c77840938016060400580210f2e1d7c0fa87ff19e10246005818080ef01040058c831e9a2412035c0210f2e0e141038ef0808301040058cd6808301d466a82c5060200843cb87730e861d7c033826100d6212c68f8541238a0f7c8ba80410702091c0f8831508be4de2035c0210f2e1d7c3ff8d1e8017019c035805500160d34010879700ce01ac18d88f100561dcc3af8c59015203fc16c832518ed01ae005834d00421e5c03b833503fe00ac035806709de16dc01881c480ef00ac45d406b9176002c1a680210f2e0cd40ff88ff00160d340108797066a07fc8b2834d00421e5c393891900e900de25c803680170d3401087970ebe0a5c0fa877317ca019c2a091c506fa281c2db899f00d613bc18f800a80d700845f280670f2e1d7c8e2837d052e07d43b98541140e2f4c0158bb700421e5c393807511762462033c06b066e01ac9b0806701e600843cb855d04062f94121831b066a2c0c991805908b901ae9b080f300421e5c3af806a80cf4d8407980210f2e1d7c033806ba6a61ffa033d36100ce03cc5f2831b1332005c5814067a6c203cc0108797064e1d7c1a2405d82165022022c7e50171006e3258045054e192402e81b900ee006c994405d85520a840228019012a0fdc135868d0a120fdc049868922461a1c35b81dd00ea19241f3806709c236ec03592d507ea1af4211869d07721a4c35d835f00ba148c0208285028631aa03bc64d0c9619240dc8793030d01161d6824f0c9a0d6c13a8099030d006600c931109e23a6c2ce802f008a165c009829f00ed011600c87c902e20e0a00cc4f100320fdc5f18e0721b201140894019803202449488093a6be240a048c26709e2007413c8e0709a220d2045c4d5000102066178ce90c4223ec25f894880ff2f6c236807f0116000c04082232629022e04582230d71022e0018d53010335ac6978ce900fa187c22387a121b501fe3008d1480e316d4162820b04a64df4768822e8017002c126406f8016154a036c00b0e31019600587d680bf002c3a0405b8016079202cc00b16290156005854a809f002ca1b404d80164ee2025c00b26e5011e005861280730cb44db80ff130d00d62738b1f0a5100ce0058798805700cc1cb84f305b620ac633873722b202f4015403382ca0142018c00b23c500ae77e812308ca122a014c01100f9009e07f802585b2434a00ec00b0ca9006600584f1039a16dc0068039286e02547c6918b0f2608540dc4017867a00547448a49058a3b4499e88c116c605440b38a6e801b0274005c7e90ca21864327800b001a044400b835b117600a200bc0db018a073a006c00b0032005c0ae80db001a185406282ff289207541f68eb9004a37043d68dd1003a3ac41e58ea51d5a03343528005051e43cc155887c803b185c30a8619003a255446988a103fe24b2012c61505fe18640128eb1082e007422d40258a3a0f2c1e8852f086a3ab40698ea2803b1944327812f227200a200cc00d0c2a18641ad802a802f003432891cf07ee4aac0c4400b8ca2186400c800b07ee038a005c019006605740068615004a0bfc1a78355001638946c18e550322005c0de8031009637a200bce25004e005a005c0190c2a00cc01282ff001a18640058047006a01340278055003900d600c86150066009417f8617008e1d54006800b006a1854006804f0c3201545da8bc1174615e438040558c2a18640ff8a9b154e2a2c07f845309362b0a027c6170c2a35aa023c00d0066185401282ff0c2e011c0c0404d8c2a186425587f9046d011e040803580963b3a005c15d0c2e185430c895511a62284005818103fe07ec1a98095125a0d1a012c00d0c2e009446988a100ca3942019c6510c321eb499f4025808e00ca00cc0190c32044445d800d0ca2185430c8d7907ae45c470240198c32044430b86150032086c01288d3114200d423489e703fe02fa01ac6150ca2193c01a40258c32044432886150c9e009401ac02905d20bea012c6170c2a1864234812b05d238ba00cc6190222194430a864f0032009428e924f009a37940148df9019600d491782ff0ce60d3c1aa86ad038206446fa404d8c3222ea012c6190c2a234c088800d0c2e137c1168eb11c0a11a417f835506363e94478401980be1864088800d0c2a)))) (q (q (ReplayFast.packedGroup 6 0x842cb80670096151c01a84e508aa009a01bc6491d3600e42ce8649006e4cf419e82c519ca01c418b814f02f205dc7d28479273e4e2c46a83bf0432015c1eb92de806f16740109311006a00dc01f876b005101f601b8447005500e62cb8066803b00e44784009803a035413c800880f3136c0004077805613ec016407380a64052038c0af00e1003e247800e804704440118fe280df0aa4036c013064200ea012c3290049001e0038d6a80d7001c0674069800e255200fc007003d019e0038d6e80c7001c2e04051800e174a026c00711b1012e00386fc808f001c8504045800e2c62020c007172500fe0038ac8807b001c5a8403b800e332a01bc0071ae900d60038cf48063001c63d402d800e34e2015c0071ac100a60038c3a804f001c6914025800e2892010c0071ae5004e0038bea80170a5411c829b272d001e00585970016167403a8013001600940138073005a00843cb803102aa13d43cf874f0e8600ac252805104164c4401480070eae124c22c817309f606bc1d5803507b61e2c08483eb0d420dea015c0750026002c012802d00421e5c01881550e8604e48f0802b000f055401f831b064e318c01e8007160100c60058025004e13d401692fd0029009e97a8013200e00c2009c025006200b4005803b0c6e0e6c015801303ea012c026859d0022009c31a80b70f2e1b4401b8329144228740338a22806f006c27a80a522c21de40d8860d008d00960258025008228a40208037004a002c988893e808300dc0128041001600ec022859d262226fc03389bc808b1d4c2ce8045169a3b7c5a74045808a0c7463b40458ea63b7c18e8c78806f0094020802d001600ec2ce8027063631ac05b879d0cce00dc0228be115263142022c06918f100de6388a93189d009e05b879d0cce2f4c5f48be5008a01a45cf4025806e002c0359311002607d4016859d016e1e5c3688063008200ec0138be500da4c4c0b4802480db00b40208063001600dc2ce806b2622004c0fa803b004e35c4016804100c6002c01b859d016e01ac988801303ea00ec0138be500da1d4c168879700ee1e3407b81031aba02dc3cb8727097211cc477883d013d01b66b68ceb11de3552013c0b70f3a1cfc3cb875300da2fa403784b9004e434c16880771eea253203bc45500e901be6ab8d5b118a309a036c06d1ab21c3c615406d816e1e743338069016e1e743338a9319dd01a638780690a9101ae005859d008200ec96092e31132019e38780b4806f01040168015006e1d4c89689991dbe25fa031c02d00c6005443c4063805a02dc3ce86670e7e343c020800b007616743fa8c1900c64c4403383a31a36231468b406799a2231466940638076010460c87f5016e1e7439f9259118a4cd2020c03100c64cf402092dc80c74bd4020c02d006e00c4005806300a20104988801303ea052c2cb80210f2e055466a8027007f00843ce866717d22f9401f8045a7560e8a020c0210f2e1dcc3a18649002a0b14768933d256a4c442cb807504a604e40a88013041a2354020804480c700b4113404d805a0142025c597001501068f0919d1a6900c601880378b3a002a018c02d001600c45a592a32622165c03180210f3a199c3cb8773008a2a4c01f403196ea00b601b802d09de002c2d98031167500de0168399001500b6005859d007600b401b804117d22d9c4558be48083002c2ce8063003200ec1948a23144226d438792e6806f002c01680750b3a00843cb8773006e165c01f804117d22f947558bde808301d401087970ee61d0c18d8321008233246b8916918f239b484a40418652010400c8cc11d563312020ca211d56287201fccf119e63b8c67740378016004c016820d041600dc951900725e900de005803d003202ec6258649058a047446a402d80161674259802d002f4d8400b8b3a805b12cc278800b0026018c47483ad0ad209bc00e400b806e002c016403780ee00fc0058d6917b6010400c8d5300ea012c6178f710f2e013401b802b1a29013600580811aa5012e00580191aa601d46b48d6700421e5c18d874318da4cf403f81391a2a4e6c01b8ce88083002c746403f801601042a68041001600fc00c8ada808300fc278804b009a002c10190fa807f0574005806704c201ac180806d009a01bc031834f008201d461788651ace33a468a86210972115431e87970e4e1d0c48c91dd0f724e6c06f803f06fe13f40a3869f0d460224330854f1f0901be033806b009a01bc03bc00b275d01be9c5818080db002c6a9406b80163f02033c00b188100ee9e3806b00ce1674563803b153a294425c83410c7e4c444778a8c80d7019c2ce8ac700761474015801100d61c845528f2700e901ae033859d158e00ec2cb802b002201f431f879d0cce2a3422385491581019e0058abc807741d44b5800b157a2adc01d859d209e006400b8a268077294419483271476018c4b58019156d002e1a680210f2e1d7c005803b0a1e07d43ff92bf052d00ee1a680210f3e1d3c3cb87430ebe00ec037807508c21194228806709ea025403587ff0aca0df414b8335064203c4709809300ee09c413d8ed11e8d01ae00581f5030200ec037806709ea023c6e3847b00f20d346728611012a16c43048603001601b4230807d00421e7433387970ebe01ac6bb91c5092a1784454408f80de184401d81f500ce) (ReplayFast.packedGroup 5 0x9c19480110116001c4fe4017844639ac0558004802b088c0e2400f800e009c01292ba80130094003802706360072003c0110012088c003808b1ed90026013831b004a31640088009000e0734013831b18d623c407f808b0b36167c0078c5318da1ebc639400f989a317c0428a648013002400f802b002d002601380e700220094013831b18b22fb4010808b18c5001e0088009000e022c1ae8291003e0acc06a889d03050026008859f0002190400d859b01160d740d4805e800f00442cd808b06ba009400080290c920c2c18680150c82167c003817f0a86003c02d40078022000400a83cb06ba06943c7939f011600bc01280290a2619242cd8007003e00242e7818b088a4bfc1fa4015802200a40178014805300441ae8291000246dc1eb824f0b36167c0d280110c5a44340778064800f00441ae8291003e00ac01780330052069415991f7000d00a61ae82910056007c872402780522e9400880e5004a2edc0088be5004e00bc08b4027802216840088025004e2e9c0148b99005a0e142cf8bba805b00440178bd3004e00a45cc8bbf088e000400884ab07a22ec2014c011005200ac017801f073e00a40158ae5002200bc014859f005600cc56d8011005e00a40198be504c60c742cd8b768057006c02740298022234c0178bd3004e00042558029133e2f0c07d81b5235e1cbc34c8132805300945db402781160042012c079002100860088627057a000425580ff0a1a1a5436d81331c7a0b7a00fc5a1002100662cd80108027167c008c013004a004400c831b006100460138050801f03bc2354007816602c4056801f0119000e008800f0006001a007c003002201ec0264007800e0142001c4cf001e000c17b86e8800700a42cf800300d600a401083a10056461427684cb00e6010c08487c9039a2fe41ca40219f7e00b40109014805b2494001801500a100860148461074e0174010402b8006011a014c003005613d401484cf001e25c2015c003005600a4267800f16e900ae9e5802926ea014c267800f0006467c043838f249e05bc9008b310f4500a600180510006001e003804c8043000c0264007800e0082013c327004d001e00c8007010612ac1338045004e0c8c0204027803200f2010c0190029007e0e181c88033007c00c806c803f01bc03a802b006600d403e8037000e00842a083df007200ec99e802900260af400f8011004e018c22a84030e2a1d4439493d30ac5007e03b802d003e36ca015c075027200cc01a8037000e00841ef807d00d200ac00880270e9a385a015c02b00ee00b425a84e880730c84009403780da01d400c80370a26004498884f90b3a)) (q (ReplayFast.packedGroup 4 0x2e9400a805500850006002800300863e941738000800b001c000c019000a005c00f800b0002048a005c00b000a00f41eb80110aba093c076806480470c84017401180260112005c0190012001401c8017001600d40198027005a00bc15e86270a1a1b6c17082210045002e140832117be012418c800b16fd0016014804700120014008803f27e10016002822100222d9c1908026805300ec014404797be0c840114045a75a0092000c001056d004621b801080870004625404180024c3a01fd15b002100f63168010807718a4008403989b6004201bc001190500d60008c9e806700046494031800231fa017c001120900b60008b948057000447e40298c8e0042013c00117f900960008cbc804700046604021800232ca00ec0011885006e0009308802f1354008401580024a8a007c00126c10026000904e800f0bdc000c0110002191400880070052088c00440078022005400e8005001e006c2478007004a044400c80010b420f5c1e583d11fce3c347f28023084e00841b080610cda45341d985751fda175c05e8126802b00440078007002a009a007c0110036001c01380010956003c2298017005e11d418d872f0d3204cc014822318d606d44e140298036123c8b64021891e4fba00ec0191cd5005e0088019000e009c00b814a8037) (q (ReplayFast.packedGroup 2 0x640048031010a03fc0154005800e004c0028024800f0c8400140058002000c00d8003000a03fc01140058006008c0018009000a12ec04283210082010c010800d006d00160ff92330eca1d9c39686d7218d000e001801317b5000e0078003003e00645f48bdf24921d7c3c18ee10bbd000e0008bb7070a) (ReplayFast.packedGroup 1 0x1300060c8400180250002001418d8019003a016444c4001804a000401980050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34220 : (runProg 6 (evenMask 217) (s34220,get4 s34220 0) p34220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h63 h64 h75 h76 h84 h88 h90 h100 h104 h109 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s34220 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4280 u90 90),Z7299,(R u1 Z4 1)⟩,⟨Z882,(R (R Z5032 u109 109) u117 117),Z882,Z882⟩,⟨Z1937,(R Z5456 u109 109),Z1937,Z1937⟩,⟨(R u121 Z2955 121),(R Z6150 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R Z4741 u76 76),(R Z7755 u28 28),Z247⟩,⟨(R u7 Z1141 7),(R (R Z5140 u84 84) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z5606,Z2177,Z2177⟩,⟨Z3380,(R Z6432 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z459,(R Z4835 u76 76),Z459,Z459⟩,⟨Z1447,Z5230,Z1447,Z1447⟩,⟨Z2408,(R (R Z5760 u63 63) u127 127),Z2408,Z2408⟩,⟨Z3645,(R Z6726 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z696,Z4935,Z696,Z696⟩,⟨Z1718,(R Z5341 u90 90),Z1718,Z1718⟩,⟨(R u116 Z2644 116),Z5972,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3825,(R Z6936 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4408 u117 117),Z7403,(R u65 Z29 65)⟩,⟨Z926,(R (R (R Z5053 u63 63) u117 117) u127 127),Z926,Z926⟩,⟨(R Z1976 u104 104),Z5488,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3022 57),Z6284,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R (R Z4767 u63 63) u76 76) u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u88 Z1210 88),(R Z5159 u84 84),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u75 Z2225 75),(R Z5626 u109 109),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3446,(R Z6536 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R Z4864 u76 76) u117 117),(R (R u75 (R Z540 u67 67) 75) u76 76),(R (R u75 (R Z540 u67 67) 75) u76 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5271,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2461,(R (R Z5787 u63 63) u127 127),Z2461,Z2461⟩,⟨Z3694,Z6786,Z3694,Z3694⟩⟩,⟨⟨(R u71 Z740 71),Z4952,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5370 u90 90),Z1755,Z1755⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6014,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,⟨Z3864,(R (R Z6996 u28 28) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4552 u63 63) u127 127),Z7475,(R u1 Z45 1)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5077 u84 84) u90 90),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z5515,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3105 116),(R Z6330 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4789 u76 76) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2263 u36 36),(R (R Z5646 u63 63) u127 127),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3512,Z6574,Z3512,Z3512⟩⟩,⟨⟨Z609,(R Z4886 u76 76),Z609,Z609⟩,⟨Z1590,(R Z5299 u117 117),Z1590,Z1590⟩,⟨(R u57 Z2512 57),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3733,Z6857,Z3733,Z3733⟩⟩,⟨⟨Z783,Z4977,Z783,Z783⟩,⟨(R u100 Z1799 100),(R Z5388 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2829,(R Z6062 u28 28),Z2829,Z2829⟩,⟨(R (R (R Z4047 u63 63) u76 76) u127 127),(R Z7077 u104 104),(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨Z153,(R Z4679 u117 117),(R Z7594 u28 28),Z153⟩,⟨Z1076,(R Z5104 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2112 121),(R Z5555 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3323,(R Z6384 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z4807 u76 76),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5205 u90 90),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2310,Z5732,Z2310,Z2310⟩,⟨Z3602,Z6652,Z3602,Z3602⟩⟩,⟨⟨Z654,(R Z4912 u84 84),Z654,Z654⟩,⟨(R u1 Z1663 1),(R Z5322 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5852 u63 63) u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3778,Z6894,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z840 65),Z5012,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1888,(R (R Z5412 u90 90) u117 117),Z1888,Z1888⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z6100,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R Z4167 u84 84),Z7104,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4309 u63 63) u90 90) u127 127),Z7312,(R u1 Z9 1)⟩,⟨Z889,Z5037,Z889,Z889⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5460 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z6168,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z270,(R Z4745 u76 76),(R Z7767 u28 28),Z270⟩,⟨(R u7 Z1148 7),(R (R Z5144 u84 84) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2186,Z5611,Z2186,Z2186⟩,⟨Z3386,Z6448,Z3386,Z3386⟩⟩,⟨⟨Z473,(R Z4850 u76 76),Z473,Z473⟩,⟨Z1461,(R (R Z5234 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2425 u63 63),Z5769,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3661,Z6734,Z3661,Z3661⟩⟩,⟨⟨(R Z703 u94 94),(R Z4939 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5345 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2648 116),Z5980,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3830,(R Z6941 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4439 u109 109),(R Z7413 u28 28),(R u65 Z33 65)⟩,⟨Z941,(R Z5059 u84 84),Z941,Z941⟩,⟨(R u7 Z1986 7),Z5492,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3046 121),Z6298,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4774 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u88 Z1223 88),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2236,(R (R (R Z5631 u63 63) u109 109) u127 127),Z2236,Z2236⟩,⟨Z3470,(R Z6546 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z4868 u76 76) u109 109),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5276 u63 63) u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5798 u117 117),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3710,Z6799,Z3710,Z3710⟩⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R Z4958 u109 109),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1763,(R (R Z5374 u90 90) u109 109),Z1763,Z1763⟩,⟨(R (R Z2741 u54 54) u61 61),Z6028,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3881,Z7054,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4575 u117 117),(R Z7528 u28 28),(R u65 Z65 65)⟩,⟨Z1032,(R (R Z5082 u84 84) u90 90),Z1032,Z1032⟩,⟨Z2050,Z5519,Z2050,Z2050⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6340,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4793 u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2268 u36 36),(R (R Z5651 u63 63) u127 127),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3521,(R Z6584 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z621,(R (R (R Z4893 u63 63) u76 76) u127 127),Z621,Z621⟩,⟨(R Z1603 u127 127),(R (R Z5306 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2521 57),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3739,Z6870,Z3739,Z3739⟩⟩,⟨⟨Z798,Z4984,Z798,Z798⟩,⟨(R u100 Z1848 100),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2848,Z6070,Z2848,Z2848⟩,⟨Z4084,Z7087,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4707 u63 63) u127 127),Z7614,(R Z164 u36 36)⟩,⟨(R u88 Z1103 88),(R Z5116 u84 84),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u121 Z2125 121),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,Z6398,Z3337,Z3337⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u75 Z1375 75),Z5211,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5742 u63 63) u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3610,(R Z6680 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u30 Z664 30),(R Z4918 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1689 65),(R Z5327 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2599 116),(R (R Z5861 u63 63) u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3784,Z6898,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R (R (R Z5416 u63 63) u90 90) u127 127),Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z6114,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4192 u90 90),(R Z7133 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4367 u63 63) u127 127),(R Z7322 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5041 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1960,Z5467,Z1960,Z1960⟩,⟨(R u121 Z2963 121),Z6248,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z291,(R Z4749 u76 76),Z291,Z291⟩,⟨(R u88 (R u71 Z1163 71) 88),(R (R Z5149 u84 84) u109 109),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨Z2194,Z5615,Z2194,Z2194⟩,⟨Z3415,Z6464,Z3415,Z3415⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4855 u76 76) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1496 u94 94),Z5240,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2434,Z5776,Z2434,Z2434⟩,⟨Z3670,Z6745,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4944 u90 90) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1741 100),(R Z5349 u90 90),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2657,Z5994,Z2657,Z2657⟩,⟨Z3840,Z6953,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4455 u117 117),Z7420,(R u1 Z37 1)⟩,⟨Z956,(R Z5067 u84 84),Z956,Z956⟩,⟨(R u7 Z1993 7),Z5500,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z6312 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4779 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5173 u84 84),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨Z2246,Z5636,Z2246,Z2246⟩,⟨Z3488,(R Z6554 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z564,(R (R Z4872 u76 76) u117 117),Z564,Z564⟩,⟨Z1554,Z5283,Z1554,Z1554⟩,⟨Z2493,(R Z5807 u117 117),Z2493,Z2493⟩,⟨Z3716,(R Z6808 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z765,(R Z4962 u117 117),Z765,Z765⟩,⟨(R Z1787 u36 36),(R (R Z5378 u90 90) u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2813 126),Z6042,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7061,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4627 u109 109),Z7563,(R u65 Z69 65)⟩,⟨Z1049,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z1049,Z1049⟩,⟨Z2083,(R Z5538 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R Z6362 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4797 u76 76) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1294 30),(R Z5197 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u100 Z2273 100),Z5712,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3564,Z6600,Z3564,Z3564⟩⟩,⟨⟨Z631,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z631,Z631⟩,⟨(R u30 Z1609 30),(R (R Z5312 u63 63) u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u121 Z2535 121),Z5841,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,Z6885,Z3756,Z3756⟩⟩,⟨⟨(R Z806 u76 76),Z4988,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5401 u90 90),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6078,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4107 u117 117),Z7092,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4727 u63 63) u127 127),Z7629,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,(R Z5120 u84 84),Z1109,Z1109⟩,⟨Z2151,Z5578,Z2151,Z2151⟩,⟨Z3353,(R Z6412 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z440,(R (R (R Z4825 u63 63) u76 76) u127 127),Z440,Z440⟩,⟨(R u75 Z1387 75),Z5216,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R u126 Z2390 126),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,Z6708,Z3620,Z3620⟩⟩,⟨⟨Z680,Z4924,Z680,Z680⟩,⟨(R u65 Z1698 65),(R (R Z5332 u90 90) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2629,Z2629⟩,⟨Z3801,(R Z6922 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5020 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z5434,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6130 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4239 u117 117),Z7154,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4392 u109 109),Z7367,(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5047 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1972 u104 104),(R (R Z5472 u63 63) u127 127),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6264,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z295,(R (R Z4755 u76 76) u84 84),Z295,Z295⟩,⟨(R u71 Z1171 71),(R (R Z5153 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u75 Z2219 75),Z5620,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3439,Z6480,Z3439,Z3439⟩⟩,⟨⟨(R u75 Z531 75),(R (R Z4860 u76 76) u109 109),(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5245,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z5782 u63 63) u127 127),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3677,Z6779,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4948 u90 90) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1750 100),(R Z5364 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6004,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,⟨Z3860,Z6967,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4523 u109 109),(R (R Z7448 u28 28) u104 104),(R u1 Z41 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5071 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u71 Z2016 71),(R (R Z5507 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6320,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4784 u76 76) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R Z5178 u84 84),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨Z2254,Z5640,Z2254,Z2254⟩,⟨Z3500,(R Z6566 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z599,(R (R (R (R Z4882 u63 63) u76 76) u109 109) u127 127),Z599,Z599⟩,⟨(R Z1578 u63 63),Z5292,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z5816 u63 63) u127 127),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3725,Z6814,Z3725,Z3725⟩⟩,⟨⟨Z776,(R Z4971 u109 109),Z776,Z776⟩,⟨Z1791,(R Z5383 u90 90),Z1791,Z1791⟩,⟨(R Z2821 u117 117),Z6050,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R Z4012 u76 76),Z7069,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4648 u63 63) u109 109) u127 127),(R Z7590 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5095 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2095 57),(R (R Z5550 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z6374,Z3318,Z3318⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R Z4803 u76 76),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1352,(R Z5201 u90 90),Z1352,Z1352⟩,⟨Z2280,(R (R Z5724 u63 63) u127 127),Z2280,Z2280⟩,⟨Z3572,Z6628,Z3572,Z3572⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4905 u84 84) u90 90),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u88 Z1640 88),(R Z5317 u90 90),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R u121 Z2548 121),(R (R Z5846 u63 63) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3762,Z6889,Z3762,Z3762⟩⟩,⟨⟨Z811,Z5006,Z811,Z811⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5406 u90 90),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6086,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4137 u84 84),Z7099,(R Z4137 u84 84),(R Z4137 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4735 u76 76) u90 90),(R Z7747 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u88 Z1118 88),(R Z5124 u84 84),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5585 u63 63) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3372,Z6422,Z3372,Z3372⟩⟩,⟨⟨Z452,(R Z4831 u76 76),Z452,Z452⟩,⟨(R (R Z1442 u84 84) u90 90),Z5222,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2401,Z5754,Z2401,Z2401⟩,⟨Z3637,Z6717,Z3637,Z3637⟩⟩,⟨⟨Z687,Z4931,Z687,Z687⟩,⟨(R u65 Z1704 65),(R (R Z5336 u90 90) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z5958,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3808,(R Z6927 u104 104),Z3808,Z3808⟩⟩,⟨⟨Z873,(R Z5025 u117 117),Z873,Z873⟩,⟨Z1924,(R Z5439 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z6138,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4260 u90 90),Z7167,(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4283 u90 90) u109 109),Z7300,(R u1 Z5 1)⟩,⟨Z884,(R Z5033 u109 109),Z884,Z884⟩,⟨(R (R Z1945 u46 46) u54 54),Z5457,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R Z6152 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z267,(R Z4742 u76 76),(R Z7758 u28 28),Z267⟩,⟨(R u7 Z1143 7),(R Z5141 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2180,(R (R Z5607 u63 63) u127 127),Z2180,Z2180⟩,⟨Z3382,Z6434,Z3382,Z3382⟩⟩,⟨⟨Z460,(R Z4836 u76 76),Z460,Z460⟩,⟨(R u30 Z1449 30),(R Z5231 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2412,(R Z5766 u109 109),Z2412,Z2412⟩,⟨Z3647,Z6727,Z3647,Z3647⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4936 u63 63) u127 127),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1720,(R Z5342 u90 90),Z1720,Z1720⟩,⟨(R u116 Z2645 116),Z5974,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3827,Z6938,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4419 u63 63) u127 127),Z7405,(R u65 Z30 65)⟩,⟨Z935,(R (R Z5055 u63 63) u127 127),Z935,Z935⟩,⟨Z1977,Z5489,Z1977,Z1977⟩,⟨(R u57 Z3032 57),Z6292,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4768 u76 76) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u88 Z1212 88),(R Z5160 u84 84),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2226,(R (R Z5628 u109 109) u117 117),Z2226,Z2226⟩,⟨Z3447,(R Z6538 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u76 76),(R Z4865 u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76),(R (R u75 (R Z541 u67 67) 75) u76 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5273 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2463,(R (R Z5788 u63 63) u127 127),Z2463,Z2463⟩,⟨Z3696,Z6787,Z3696,Z3696⟩⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z4955,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨Z1756,(R Z5371 u90 90),Z1756,Z1756⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6016,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3866,(R Z6997 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4555,(R Z7479 u104 104),(R u65 Z62 65)⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R Z5078 u84 84) u90 90),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z5516,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z3106 116),(R Z6332 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z334,(R (R Z4790 u76 76) u90 90),Z334,Z334⟩,⟨(R u57 Z1250 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2264 u36 36),(R Z5648 u117 117),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3515,Z6576,Z3515,Z3515⟩⟩,⟨⟨Z615,(R Z4887 u76 76),Z615,Z615⟩,⟨Z1591,Z5300,Z1591,Z1591⟩,⟨(R u57 Z2515 57),(R (R Z5828 u109 109) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3735,(R Z6858 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z787,(R (R Z4978 u63 63) u127 127),Z787,Z787⟩,⟨(R Z1817 u67 67),(R (R (R Z5389 u63 63) u90 90) u127 127),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2832,(R Z6064 u28 28),Z2832,Z2832⟩,⟨Z4056,Z7078,Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z158,Z4683,(R Z7596 u28 28),Z158⟩,⟨(R u30 Z1081 30),(R Z5105 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2117 121),(R (R Z5558 u63 63) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,Z6386,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z418 65),(R Z4808 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u75 Z1370 75),(R Z5206 u90 90),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨Z2313,Z5733,Z2313,Z2313⟩,⟨Z3603,(R Z6656 u104 104),Z3603,Z3603⟩⟩,⟨⟨Z657,(R Z4914 u84 84),Z657,Z657⟩,⟨(R u1 Z1666 1),(R (R Z5323 u90 90) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5854,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3780,Z6895,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z843 65),(R Z5013 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,(R (R Z5413 u90 90) u117 117),Z1893,Z1893⟩,⟨(R u116 (R u88 Z2911 88) 116),Z6108,(R u116 (R u88 Z2911 88) 116),(R u116 (R u88 Z2911 88) 116)⟩,⟨(R Z4172 u84 84),(R Z7129 u28 28),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7314,(R u1 Z12 1)⟩,⟨Z897,(R Z5038 u117 117),Z897,Z897⟩,⟨Z1955,Z5461,Z1955,Z1955⟩,⟨(R u121 Z2960 121),Z6236,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z287,(R Z4746 u76 76),(R Z7808 u104 104),Z287⟩,⟨(R u7 Z1149 7),(R Z5146 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,Z5612,Z2187,Z2187⟩,⟨Z3388,(R Z6454 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z484,(R Z4852 u76 76),Z484,Z484⟩,⟨Z1485,Z5237,Z1485,Z1485⟩,⟨(R Z2426 u63 63),Z5771,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3663,Z6735,Z3663,Z3663⟩⟩,⟨⟨(R Z704 u94 94),(R Z4941 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1735 u36 36),(R Z5346 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2649 116),Z5984,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3833,Z6942,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4443,Z7415,(R (R u65 Z34 65) u67 67)⟩,⟨Z942,(R Z5060 u84 84),Z942,Z942⟩,⟨(R u7 Z1987 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3047 121),Z6300,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4775 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u88 Z1224 88),(R (R Z5165 u84 84) u109 109),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2242,Z5632,Z2242,Z2242⟩,⟨Z3471,(R Z6548 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z557,(R Z4869 u76 76),Z557,Z557⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5278,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5800,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3712,Z6800,Z3712,Z3712⟩⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z4959,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1765,(R Z5375 u90 90),Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),Z6030,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3975 u76 76),Z7055,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4585 u63 63) u127 127),Z7542,(R u65 Z66 65)⟩,⟨Z1044,(R (R Z5083 u84 84) u90 90),Z1044,Z1044⟩,⟨(R Z2052 u36 36),(R (R Z5520 u63 63) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3197 126),Z6348,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4794 u76 76) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R Z5193 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2269,(R (R Z5652 u63 63) u127 127),Z2269,Z2269⟩,⟨Z3524,Z6586,Z3524,Z3524⟩⟩,⟨⟨Z623,(R (R Z4894 u76 76) u117 117),Z623,Z623⟩,⟨(R Z1604 u127 127),(R Z5308 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2522 57),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3750,(R Z6874 u104 104),Z3750,Z3750⟩⟩,⟨⟨Z799,Z4985,Z799,Z799⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5397 u90 90),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2850 u63 63),Z6072,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4091 u109 109),Z7088,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4711 u117 117),Z7619,(R Z166 u36 36)⟩,⟨(R u88 Z1105 88),(R Z5117 u84 84),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R Z2131 u109 109),(R (R Z5571 u63 63) u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3339,Z6400,Z3339,Z3339⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4816 u76 76),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u75 Z1379 75),Z5212,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5743 u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3611,(R Z6688 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1692 65),(R Z5329 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),(R (R Z5862 u63 63) u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3786,Z6900,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z851 65),(R Z5017 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1898,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1898,Z1898⟩,⟨(R u57 Z2941 57),Z6116,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4200,(R Z7134 u28 28),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4380,Z7324,(R u1 Z17 1)⟩,⟨(R Z913 u84 84),Z5042,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1968,Z5468,Z1968,Z1968⟩,⟨(R u121 Z2964 121),(R Z6254 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z292,(R (R (R Z4750 u63 63) u76 76) u127 127),Z292,Z292⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5150 u84 84),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2210,(R (R Z5616 u63 63) u127 127),Z2210,Z2210⟩,⟨Z3417,Z6468,Z3417,Z3417⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4857 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1497 u94 94),Z5241,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z5777,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3672,Z6764,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z714 7),(R Z4945 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1743,(R Z5350 u90 90),Z1743,Z1743⟩,⟨Z2658,Z5996,Z2658,Z2658⟩,⟨Z3854,(R Z6954 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4467 u63 63) u127 127),(R Z7445 u28 28),(R u1 Z38 1)⟩,⟨Z958,(R Z5068 u84 84),Z958,Z958⟩,⟨(R u7 Z1995 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3060 121),Z6314,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4781 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5174 u84 84) u117 117),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2248,(R (R Z5637 u63 63) u127 127),Z2248,Z2248⟩,⟨Z3493,(R Z6556 u28 28),Z3493,Z3493⟩⟩,⟨⟨(R (R Z569 u11 11) u28 28),(R Z4873 u76 76),(R (R Z569 u11 11) u28 28),(R (R Z569 u11 11) u28 28)⟩,⟨Z1559,(R (R Z5284 u63 63) u127 127),Z1559,Z1559⟩,⟨(R (R Z2501 u104 104) u128 128),(R (R Z5810 u63 63) u127 127),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3718,Z6811,Z3718,Z3718⟩⟩,⟨⟨Z770,Z4963,Z770,Z770⟩,⟨(R Z1788 u36 36),(R Z5379 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2815 126),Z6044,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3995 u76 76),(R Z7063 u104 104),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4635 u109 109) u117 117),(R Z7568 u28 28),(R u65 Z70 65)⟩,⟨Z1054,(R Z5089 u84 84),Z1054,Z1054⟩,⟨(R u57 Z2086 57),(R (R Z5541 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),(R Z6364 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u30 Z1305 30),(R Z5198 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2274,(R Z5713 u117 117),Z2274,Z2274⟩,⟨Z3568,Z6604,Z3568,Z3568⟩⟩,⟨⟨Z646,(R (R (R Z4902 u63 63) u76 76) u127 127),Z646,Z646⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),(R Z5313 u90 90),(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z5842 u63 63) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3758,Z6886,Z3758,Z3758⟩⟩,⟨⟨(R Z807 u76 76),Z4989,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u100 Z1859 100),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2874 u117 117),Z6080,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨(R Z4108 u117 117),Z7094,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4731 u63 63) u127 127),(R Z7742 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z5121 u84 84),Z1112,Z1112⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5580 u63 63) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3355,Z6414,Z3355,Z3355⟩⟩,⟨⟨Z443,(R Z4828 u76 76),Z443,Z443⟩,⟨Z1389,Z5217,Z1389,Z1389⟩,⟨(R u126 Z2391 126),(R (R Z5751 u63 63) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3632,Z6713,Z3632,Z3632⟩⟩,⟨⟨Z682,Z4927,Z682,Z682⟩,⟨(R u65 Z1700 65),(R Z5333 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2630,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2630,Z2630⟩,⟨Z3803,Z6924,Z3803,Z3803⟩⟩,⟨⟨Z859,(R Z5021 u109 109),Z859,Z859⟩,⟨(R (R Z1921 u109 109) u117 117),Z5436,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6132 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4243,(R Z7158 u104 104),Z4243,Z4243⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4399,Z7398,(R u65 Z22 65)⟩,⟨Z917,Z5048,Z917,Z917⟩,⟨(R Z1973 u104 104),(R (R Z5480 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3018,Z6268,Z3018,Z3018⟩⟩,⟨⟨Z296,(R (R Z4758 u76 76) u84 84),Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5155 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2220,(R Z5621 u117 117),Z2220,Z2220⟩,⟨Z3441,Z6484,Z3441,Z3441⟩⟩,⟨⟨(R u75 Z532 75),(R Z4861 u76 76),(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5246 u63 63) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z5783 u117 117),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3689,Z6780,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z733 71),(R Z4949 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1752 100),(R Z5366 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6008,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,⟨Z3861,Z6976,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4531,(R Z7449 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u71 Z2018 71),(R (R Z5508 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6322,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4785 u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,(R Z5181 u84 84),Z1235,Z1235⟩,⟨Z2255,Z5641,Z2255,Z2255⟩,⟨Z3501,(R Z6568 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z602,(R Z4883 u76 76),Z602,Z602⟩,⟨(R Z1579 u63 63),Z5296,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z5818 u109 109),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3726,Z6825,Z3726,Z3726⟩⟩,⟨⟨Z777,Z4974,Z777,Z777⟩,⟨(R u100 Z1792 100),(R Z5384 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2825,Z6052,Z2825,Z2825⟩,⟨(R (R Z4019 u76 76) u109 109),(R Z7072 u28 28),(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4651,(R Z7591 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5097 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2097 57),(R Z5551 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3319,Z6376,Z3319,Z3319⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R Z4804 u76 76),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨Z1359,(R Z5202 u90 90),Z1359,Z1359⟩,⟨(R u100 Z2282 100),(R Z5727 u109 109),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3574,Z6632,Z3574,Z3574⟩⟩,⟨⟨(R Z651 u109 109),(R Z4907 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u88 Z1649 88),(R (R Z5319 u90 90) u109 109),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2556 u117 117),(R Z5847 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3763,(R Z6891 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u1 Z814 1),Z5007,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1871,Z1871⟩,⟨Z2878,Z6090,Z2878,Z2878⟩,⟨(R Z4139 u84 84),Z7100,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4736 u76 76),(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1121,Z1121⟩,⟨Z2166,(R (R Z5586 u63 63) u127 127),Z2166,Z2166⟩,⟨Z3373,Z6424,Z3373,Z3373⟩⟩,⟨⟨Z453,(R Z4832 u76 76),Z453,Z453⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5224,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2402,Z5755,Z2402,Z2402⟩,⟨Z3641,Z6718,Z3641,Z3641⟩⟩,⟨⟨Z689,Z4932,Z689,Z689⟩,⟨Z1706,(R Z5337 u90 90),Z1706,Z1706⟩,⟨(R u116 Z2640 116),Z5960,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3820,Z6928,Z3820,Z3820⟩⟩,⟨⟨Z875,Z5027,Z875,Z875⟩,⟨Z1925,Z5440,Z1925,Z1925⟩,⟨(R u121 Z2952 121),Z6140,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4261 u90 90),Z7293,(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4291 u90 90),(R Z7302 u104 104),(R u1 Z6 1)⟩,⟨Z885,(R (R (R Z5035 u63 63) u109 109) u127 127),Z885,Z885⟩,⟨(R (R Z1948 u46 46) u54 54),Z5458,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),Z6154,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z268,(R (R Z4743 u76 76) u109 109),(R (R Z7759 u28 28) u104 104),Z268⟩,⟨(R u7 Z1145 7),(R Z5142 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2183,Z5608,Z2183,Z2183⟩,⟨Z3384,Z6438,Z3384,Z3384⟩⟩,⟨⟨Z461,(R (R (R Z4837 u63 63) u76 76) u127 127),Z461,Z461⟩,⟨(R u30 Z1450 30),Z5232,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2422 u63 63),(R (R (R Z5767 u63 63) u109 109) u127 127),(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3649,Z6732,Z3649,Z3649⟩⟩,⟨⟨(R Z701 u94 94),(R Z4937 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1729,(R Z5343 u90 90),Z1729,Z1729⟩,⟨(R u116 Z2646 116),Z5976,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3828,Z6939,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4420 u63 63) u127 127),(R Z7406 u104 104),(R u65 Z31 65)⟩,⟨Z938,(R (R Z5056 u63 63) u127 127),Z938,Z938⟩,⟨(R u7 Z1981 7),(R Z5490 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),Z6294,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4769 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u88 Z1217 88),(R (R Z5161 u84 84) u117 117),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u75 Z2230 75),(R Z5629 u109 109),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3449,(R Z6542 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R (R u75 (R Z543 u67 67) 75) u76 76),(R Z4866 u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76),(R (R u75 (R Z543 u67 67) 75) u76 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5274,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2472,(R (R (R Z5795 u63 63) u109 109) u127 127),Z2472,Z2472⟩,⟨Z3707,(R Z6788 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z745 71),Z4956,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1757,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1757,Z1757⟩,⟨Z2735,Z6018,Z2735,Z2735⟩,⟨Z3868,(R Z7017 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4559 u109 109),(R Z7491 u28 28),(R u65 Z63 65)⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R Z5079 u84 84) u90 90),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨(R Z2024 u104 104),(R Z5517 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u116 Z3117 116),Z6334,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2266 u36 36),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨Z3517,Z6580,Z3517,Z3517⟩⟩,⟨⟨Z618,(R (R (R Z4888 u63 63) u76 76) u127 127),Z618,Z618⟩,⟨(R Z1601 u127 127),Z5301,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2516 57),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3737,Z6865,Z3737,Z3737⟩⟩,⟨⟨Z788,Z4981,Z788,Z788⟩,⟨(R u100 Z1846 100),(R (R Z5394 u90 90) u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2837,Z6066,Z2837,Z2837⟩,⟨(R Z4060 u90 90),Z7082,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4689 u63 63) u127 127),(R Z7607 u104 104),Z162⟩,⟨Z1082,(R Z5106 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2119 121),(R Z5559 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,Z6390,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4809 u76 76) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1372,Z1372⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5734 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3606,Z6664,Z3606,Z3606⟩⟩,⟨⟨(R u30 Z658 30),(R Z4915 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1672 1),(R Z5324 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5856 u63 63) u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3782,(R Z6896 u104 104),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z845 65),Z5014,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1894,Z1894⟩,⟨(R u116 (R u88 Z2917 88) 116),Z6110,(R u116 (R u88 Z2917 88) 116),(R u116 (R u88 Z2917 88) 116)⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7130 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4331,(R Z7315 u104 104),(R u1 Z14 1)⟩,⟨Z909,Z5039,Z909,Z909⟩,⟨Z1957,Z5462,Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z6240,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z288,(R (R Z4747 u76 76) u117 117),Z288,Z288⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2188,(R Z5613 u117 117),Z2188,Z2188⟩,⟨Z3390,(R Z6456 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4853 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1487,Z5238,Z1487,Z1487⟩,⟨(R Z2427 u63 63),Z5772,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3665,(R Z6738 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z705,(R Z4942 u90 90),Z705,Z705⟩,⟨(R Z1736 u36 36),(R Z5347 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2651,(R Z5990 u28 28),Z2651,Z2651⟩,⟨Z3835,Z6947,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,Z4447,Z7417,Z35⟩,⟨Z943,(R Z5064 u84 84),Z943,Z943⟩,⟨(R u7 Z1990 7),Z5496,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z6304,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4777 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u88 Z1228 88),(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2243,Z5633,Z2243,Z2243⟩,⟨Z3472,(R (R Z6550 u28 28) u104 104),Z3472,Z3472⟩⟩,⟨⟨Z559,(R Z4870 u76 76),Z559,Z559⟩,⟨(R u30 Z1521 30),Z5279,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2484,(R (R Z5801 u63 63) u127 127),Z2484,Z2484⟩,⟨Z3713,(R Z6801 u104 104),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z751 71),Z4960,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,(R Z5376 u90 90),Z1779,Z1779⟩,⟨(R u126 Z2809 126),Z6032,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z3976 u76 76),(R Z7058 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4587 u63 63) u127 127),(R Z7557 u104 104),(R u65 Z67 65)⟩,⟨Z1046,(R (R Z5085 u84 84) u90 90),Z1046,Z1046⟩,⟨(R Z2053 u36 36),Z5533,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z3198 126),Z6350,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),(R Z5194 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 Z2270 100),Z5710,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3525,Z6588,Z3525,Z3525⟩⟩,⟨⟨Z625,(R Z4895 u76 76),Z625,Z625⟩,⟨(R Z1605 u127 127),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2524 57),Z5838,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3752,Z6878,Z3752,Z3752⟩⟩,⟨⟨Z800,Z4986,Z800,Z800⟩,⟨(R u100 Z1853 100),(R Z5398 u90 90),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2851 u63 63),Z6074,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨(R Z4092 u109 109),(R Z7090 u104 104),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7623 u104 104),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u88 Z1106 88),(R Z5118 u84 84),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2136,(R (R Z5576 u63 63) u127 127),Z2136,Z2136⟩,⟨Z3351,Z6404,Z3351,Z3351⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R Z4817 u76 76),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R u75 Z1381 75),Z5213,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u126 Z2386 126),Z5744,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3613,Z6692,Z3613,Z3613⟩⟩,⟨⟨(R u30 Z669 30),(R Z4921 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1694 65),(R Z5330 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z5863 u117 117),Z2611,Z2611⟩,⟨Z3787,Z6918,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z853 65),Z5018,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1918 u109 109) u117 117),(R (R Z5430 u63 63) u127 127),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6118,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4211,(R Z7136 u28 28),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4383,Z7328,(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5043 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1969,Z5470,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6256 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z293,(R (R Z4751 u76 76) u84 84),Z293,Z293⟩,⟨(R u71 Z1167 71),(R Z5151 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2212 u11 11),Z5618,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3433,Z6472,Z3433,Z3433⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4858 u63 63) u76 76) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1498 u94 94),(R Z5243 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2449 u109 109),(R (R Z5778 u63 63) u127 127),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3674,Z6765,Z3674,Z3674⟩⟩,⟨⟨(R u7 Z719 7),(R Z4946 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1746,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1746,Z1746⟩,⟨Z2665,Z6000,Z2665,Z2665⟩,⟨Z3858,Z6955,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4513,(R Z7446 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5069 u84 84) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u7 Z1996 7),(R Z5503 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3069 u127 127),Z6316,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4782 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u88 Z1232 88),(R Z5176 u84 84),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2249,Z5638,Z2249,Z2249⟩,⟨Z3495,(R Z6558 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R (R Z570 u11 11) u28 28),(R Z4874 u76 76),(R (R Z570 u11 11) u28 28),(R (R Z570 u11 11) u28 28)⟩,⟨Z1574,(R Z5290 u109 109),Z1574,Z1574⟩,⟨(R Z2503 u128 128),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3719,Z6812,Z3719,Z3719⟩⟩,⟨⟨Z771,(R (R Z4965 u63 63) u127 127),Z771,Z771⟩,⟨(R Z1789 u36 36),(R Z5380 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2816 126),Z6046,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4007 u76 76),Z7064,(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4636 u109 109) u117 117),(R Z7588 u28 28),(R u65 Z71 65)⟩,⟨Z1060,(R Z5091 u84 84),Z1060,Z1060⟩,⟨(R u57 Z2089 57),Z5542,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6366,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4800 u76 76),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5199 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u100 Z2276 100),Z5715,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3569,(R Z6610 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z4903 u63 63) u76 76) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u88 Z1637 88),(R Z5314 u90 90),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u121 Z2542 121),(R Z5843 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3759,Z6887,Z3759,Z3759⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4990 u63 63) u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5403 u90 90),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6082 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7097 u28 28),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4733 u76 76) u84 84),(R (R Z7743 u28 28) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1114 88),(R Z5122 u84 84),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5581 u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,Z6416,Z3357,Z3357⟩⟩,⟨⟨Z447,(R Z4829 u76 76),Z447,Z447⟩,⟨Z1427,Z5219,Z1427,Z1427⟩,⟨(R u126 Z2393 126),(R (R Z5752 u63 63) u127 127),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3633,Z6715,Z3633,Z3633⟩⟩,⟨⟨Z683,(R Z4929 u109 109),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5334 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R (R Z5872 u63 63) u127 127),Z2632,Z2632⟩,⟨Z3805,Z6925,Z3805,Z3805⟩⟩,⟨⟨Z864,Z5022,Z864,Z864⟩,⟨(R (R Z1922 u109 109) u117 117),Z5437,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2949 121),Z6134,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4249 u63 63) u127 127),Z7159,(R (R Z4249 u63 63) u127 127),(R (R Z4249 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4405 u117 117),(R Z7401 u28 28),(R u65 Z23 65)⟩,⟨Z922,(R (R Z5050 u63 63) u127 127),Z922,Z922⟩,⟨(R Z1974 u104 104),(R Z5481 u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z3020 57),Z6272,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z297,(R (R Z4761 u76 76) u84 84),Z297,Z297⟩,⟨(R u71 Z1174 71),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u75 Z2222 75),Z5623,(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z3443,Z6492,Z3443,Z3443⟩⟩,⟨⟨(R u75 Z535 75),(R Z4862 u76 76),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5266,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2454,(R Z5784 u117 117),Z2454,Z2454⟩,⟨Z3690,(R Z6783 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u75 (R u71 Z736 71) 75),(R Z4950 u90 90),(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨(R u100 Z1753 100),(R Z5367 u90 90),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6010 u104 104),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,⟨Z3862,(R Z6993 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4537 u117 117),(R Z7450 u28 28),(R u1 Z43 1)⟩,⟨(R Z969 u67 67),(R (R Z5074 u84 84) u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u71 Z2019 71),Z5511,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6324,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4786 u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,(R (R Z5642 u63 63) u127 127),Z2258,Z2258⟩,⟨Z3505,Z6570,Z3505,Z3505⟩⟩,⟨⟨Z603,(R Z4884 u76 76),Z603,Z603⟩,⟨Z1580,(R (R Z5297 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2507,(R (R Z5819 u109 109) u117 117),Z2507,Z2507⟩,⟨Z3727,(R Z6844 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z779,(R Z4975 u117 117),Z779,Z779⟩,⟨(R u100 Z1793 100),(R Z5385 u90 90),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2826,Z6054,Z2826,Z2826⟩,⟨(R Z4027 u76 76),Z7074,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4659 u117 117),(R (R Z7592 u28 28) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2099 57),Z5552,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,Z6380,Z3321,Z3321⟩⟩,⟨⟨Z387,(R (R Z4805 u76 76) u109 109),Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z5203 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u100 Z2285 100),(R (R Z5728 u109 109) u117 117),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3577,(R Z6636 u104 104),Z3577,Z3577⟩⟩,⟨⟨Z652,(R Z4908 u84 84),Z652,Z652⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5320 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2560,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2560,Z2560⟩,⟨Z3775,Z6892,Z3775,Z3775⟩⟩,⟨⟨(R u1 Z817 1),(R Z5008 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1876,(R Z5409 u90 90),Z1876,Z1876⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6092,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4147 u84 84),(R Z7102 u104 104),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4737 u76 76),(R Z7753 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5138 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,(R Z5600 u109 109),Z2171,Z2171⟩,⟨Z3375,Z6428,Z3375,Z3375⟩⟩,⟨⟨Z454,(R Z4833 u76 76),Z454,Z454⟩,⟨(R (R Z1445 u76 76) u84 84),Z5228,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2405,Z5756,Z2405,Z2405⟩,⟨Z3642,Z6723,Z3642,Z3642⟩⟩,⟨⟨Z691,(R Z4933 u117 117),Z691,Z691⟩,⟨Z1712,(R Z5338 u90 90),Z1712,Z1712⟩,⟨(R u116 Z2642 116),Z5968,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3823,Z6932,Z3823,Z3823⟩⟩,⟨⟨Z877,(R (R Z5028 u63 63) u127 127),Z877,Z877⟩,⟨Z1928,(R (R Z5442 u63 63) u127 127),Z1928,Z1928⟩,⟨(R u121 Z2953 121),Z6142,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4275 u90 90),Z7294,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4299 u90 90) u117 117),Z7303,(R u1 Z7 1)⟩,⟨Z887,Z5036,Z887,Z887⟩,⟨(R (R Z1949 u46 46) u54 54),Z5459,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2958 121),Z6160,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z269,(R Z4744 u76 76),(R Z7765 u28 28),Z269⟩,⟨(R u7 Z1146 7),(R Z5143 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2185,Z5610,Z2185,Z2185⟩,⟨Z3385,Z6440,Z3385,Z3385⟩⟩,⟨⟨Z462,(R Z4849 u76 76),Z462,Z462⟩,⟨(R u30 Z1455 30),Z5233,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2423,Z5768,Z2423,Z2423⟩,⟨Z3651,Z6733,Z3651,Z3651⟩⟩,⟨⟨(R Z702 u94 94),(R Z4938 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1730,(R (R Z5344 u90 90) u109 109),Z1730,Z1730⟩,⟨(R u116 Z2647 116),Z5978,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3829,Z6940,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4431,Z7407,(R u65 Z32 65)⟩,⟨Z940,(R (R Z5057 u84 84) u90 90),Z940,Z940⟩,⟨(R u7 Z1984 7),Z5491,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3034 57),Z6296,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4771 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u88 Z1222 88),(R Z5163 u84 84),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u75 Z2233 75),(R Z5630 u109 109),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3469,(R Z6544 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R (R Z4867 u63 63) u76 76) u127 127),(R (R u75 (R Z544 u67 67) 75) u76 76),(R (R u75 (R Z544 u67 67) 75) u76 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5275,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5796,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3708,Z6798,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z746 71),Z4957,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R Z5373 u90 90),Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),Z6020,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3875,Z7023,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4567,(R Z7527 u28 28),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5081 u84 84) u90 90),Z1023,Z1023⟩,⟨Z2044,Z5518,Z2044,Z2044⟩,⟨(R Z3120 u128 128),Z6338,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4792 u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5191 u63 63) u84 84) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u36 36),Z5650,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3519,(R Z6582 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z620,(R Z4891 u76 76),Z620,Z620⟩,⟨(R Z1602 u127 127),(R (R Z5302 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2518 57),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3738,(R Z6869 u104 104),Z3738,Z3738⟩⟩,⟨⟨Z794,Z4982,Z794,Z794⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5395 u90 90) u109 109),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2838,Z6068,Z2838,Z2838⟩,⟨Z4068,Z7086,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4691 u63 63) u127 127),Z7608,(R Z163 u36 36)⟩,⟨(R u30 Z1093 30),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2123 121),(R (R Z5562 u109 109) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3335,Z6392,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z422 65),(R Z4810 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u75 Z1373 75),Z5208,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5737 u63 63) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3608,Z6672,Z3608,Z3608⟩⟩,⟨⟨Z663,(R (R Z4917 u84 84) u117 117),Z663,Z663⟩,⟨(R u1 Z1674 1),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2590 116),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3783,Z6897,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,(R Z5415 u90 90),Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z6112,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R Z7132 u28 28) u104 104),(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4339 u109 109),Z7316,(R u1 Z15 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5040,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1959,(R (R Z5463 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u121 Z2962 121),Z6244,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,(R Z4748 u76 76),Z290,Z290⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5148 u84 84),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨Z2189,Z5614,Z2189,Z2189⟩,⟨Z3413,Z6460,Z3413,Z3413⟩⟩,⟨⟨(R Z488 u76 76),(R Z4854 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1495 u94 94),(R Z5239 u109 109),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2432,(R (R Z5773 u63 63) u127 127),Z2432,Z2432⟩,⟨Z3668,Z6739,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z707 7),(R Z4943 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1740 100),(R (R Z5348 u90 90) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2656,(R Z5992 u28 28),Z2656,Z2656⟩,⟨Z3837,Z6951,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4453 u117 117),(R Z7418 u104 104),(R u1 Z36 1)⟩,⟨Z954,(R Z5066 u84 84),Z954,Z954⟩,⟨(R u7 Z1992 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3058 121),(R Z6310 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4778 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5172 u84 84),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨Z2245,(R Z5634 u117 117),Z2245,Z2245⟩,⟨Z3475,(R (R Z6552 u28 28) u104 104),Z3475,Z3475⟩⟩,⟨⟨Z561,(R Z4871 u76 76),Z561,Z561⟩,⟨Z1553,(R Z5281 u117 117),Z1553,Z1553⟩,⟨Z2487,(R (R Z5806 u63 63) u127 127),Z2487,Z2487⟩,⟨Z3715,Z6802,Z3715,Z3715⟩⟩,⟨⟨Z758,Z4961,Z758,Z758⟩,⟨Z1782,(R Z5377 u90 90),Z1782,Z1782⟩,⟨(R u126 Z2812 126),Z6040,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z3979 u76 76) u84 84),Z7060,(R (R Z3979 u76 76) u84 84),(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4591 u109 109),Z7561,(R u65 Z68 65)⟩,⟨Z1047,(R (R Z5086 u84 84) u90 90),Z1047,Z1047⟩,⟨(R Z2055 u36 36),Z5537,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 Z3204 126),Z6356,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4796 u76 76) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1293 30),(R Z5195 u90 90),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2271,Z5711,Z2271,Z2271⟩,⟨Z3563,Z6592,Z3563,Z3563⟩⟩,⟨⟨Z628,(R (R (R Z4897 u63 63) u76 76) u127 127),Z628,Z628⟩,⟨Z1606,(R (R Z5311 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2525 57),Z5840,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3754,Z6880,Z3754,Z3754⟩⟩,⟨⟨(R Z805 u76 76),(R Z4987 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5400 u90 90),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6076,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4099,Z7091,Z4099,Z4099⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4720 u63 63) u117 117) u127 127),Z7627,Z194⟩,⟨Z1108,(R (R Z5119 u84 84) u109 109),Z1108,Z1108⟩,⟨Z2145,(R Z5577 u117 117),Z2145,Z2145⟩,⟨Z3352,(R Z6410 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z431 65),(R Z4819 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u75 Z1384 75),Z5215,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u126 Z2388 126),(R (R Z5746 u63 63) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3619,Z6700,Z3619,Z3619⟩⟩,⟨⟨Z679,Z4923,Z679,Z679⟩,⟨(R u65 Z1695 65),(R Z5331 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,(R (R Z5868 u63 63) u127 127),Z2613,Z2613⟩,⟨Z3789,Z6919,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z854 65),Z5019,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),Z5433,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2946 57),Z6124,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4231,Z7148,Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4391 u109 109),(R Z7358 u28 28),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5046 u63 63) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1971 u104 104),Z5471,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6260,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z294,(R (R (R Z4752 u76 76) u84 84) u90 90),Z294,Z294⟩,⟨(R u71 Z1169 71),(R Z5152 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2213 u11 11),Z5619,(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3437,(R Z6476 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4859 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1499,Z5244,Z1499,Z1499⟩,⟨(R (R Z2450 u109 109) u127 127),Z5780,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3675,Z6771,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z720 7),(R Z4947 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1749 100),(R Z5363 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6002,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,⟨Z3859,(R Z6961 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4515,(R Z7447 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5070 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u7 Z1997 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6318,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2252,(R Z5639 u117 117),Z2252,Z2252⟩,⟨Z3498,(R Z6560 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4875 u63 63) u76 76) u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1577 u63 63),(R (R (R Z5291 u63 63) u109 109) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2504 u104 104) u128 128),(R (R Z5815 u63 63) u127 127),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3722,(R Z6813 u104 104),Z3722,Z3722⟩⟩,⟨⟨Z774,Z4969,Z774,Z774⟩,⟨(R Z1790 u36 36),(R (R (R Z5381 u63 63) u90 90) u127 127),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2818 126),Z6048,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4011 u76 76),Z7068,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4647 u63 63) u109 109) u127 127),(R Z7589 u28 28),Z87⟩,⟨Z1070,(R Z5093 u84 84),Z1070,Z1070⟩,⟨(R u57 Z2093 57),Z5546,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,Z6370,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z365 71),(R Z4802 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R (R Z5200 u90 90) u109 109),Z1341,Z1341⟩,⟨(R u100 Z2279 100),(R (R Z5716 u63 63) u127 127),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3570,Z6620,Z3570,Z3570⟩⟩,⟨⟨(R Z649 u109 109),(R Z4904 u84 84),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1638,(R Z5316 u90 90),Z1638,Z1638⟩,⟨(R u121 Z2547 121),Z5844,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3760,Z6888,Z3760,Z3760⟩⟩,⟨⟨(R Z810 u76 76),Z5005,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5405 u90 90),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2876 u127 127),(R Z6084 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4123 u84 84),Z7098,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4734 u76 76),(R Z7744 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1115 88),(R (R Z5123 u84 84) u117 117),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5583 u63 63) u117 117) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3359,Z6418,Z3359,Z3359⟩⟩,⟨⟨Z450,(R (R Z4830 u76 76) u109 109),Z450,Z450⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5221 u63 63) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2394 126),(R Z5753 u109 109),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3635,Z6716,Z3635,Z3635⟩⟩,⟨⟨Z685,Z4930,Z685,Z685⟩,⟨(R u65 Z1703 65),(R Z5335 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),Z5956,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3806,Z6926,Z3806,Z3806⟩⟩,⟨⟨Z868,Z5024,Z868,Z868⟩,⟨(R (R Z1923 u109 109) u117 117),Z5438,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2950 121),Z6136,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7163 u104 104),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4407 u117 117),Z7402,(R u65 Z28 65)⟩,⟨Z924,(R Z5051 u117 117),Z924,Z924⟩,⟨Z1975,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1975,Z1975⟩,⟨(R u57 Z3021 57),(R Z6276 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z298,(R (R Z4762 u76 76) u84 84),Z298,Z298⟩,⟨(R u71 Z1175 71),(R (R Z5157 u84 84) u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u75 Z2224 75),(R (R Z5624 u63 63) u127 127),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3445,(R Z6534 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u75 Z538 75),(R Z4863 u76 76),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5267 u63 63) u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2459,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2459,Z2459⟩,⟨Z3691,Z6785,Z3691,Z3691⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1754 100),(R Z5368 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6012 u104 104),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,⟨Z3863,(R Z6995 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4539 u117 117),Z7464,(R u1 Z44 1)⟩,⟨Z973,(R (R Z5075 u84 84) u90 90),Z973,Z973⟩,⟨(R u71 Z2021 71),Z5514,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6328,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4788 u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R (R Z5183 u84 84) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2261,(R Z5643 u117 117),Z2261,Z2261⟩,⟨Z3509,Z6572,Z3509,Z3509⟩⟩,⟨⟨Z606,(R (R Z4885 u76 76) u117 117),Z606,Z606⟩,⟨Z1582,Z5298,Z1582,Z1582⟩,⟨(R u57 Z2509 57),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3729,(R Z6845 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z780,Z4976,Z780,Z780⟩,⟨(R u100 Z1796 100),(R Z5387 u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2828,Z6056,Z2828,Z2828⟩,⟨(R Z4039 u76 76),Z7075,(R Z4039 u76 76),(R Z4039 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4671 u63 63) u127 127),(R Z7593 u28 28),Z141⟩,⟨(R Z1075 u117 117),(R Z5102 u84 84),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2102 57),Z5553,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3322,(R Z6382 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z392 1),(R Z4806 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1364 u11 11) u28 28),(R (R Z5204 u90 90) u117 117),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R Z2291 u76 76),(R (R (R Z5731 u63 63) u109 109) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3579,Z6644,Z3579,Z3579⟩⟩,⟨⟨Z653,(R Z4911 u84 84),Z653,Z653⟩,⟨Z1659,(R Z5321 u90 90),Z1659,Z1659⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5851 u63 63) u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3776,Z6893,Z3776,Z3776⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5011 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1879,Z1879⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z6098,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩,⟨(R Z4163 u84 84),Z7103,(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4738 u76 76),(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5139 u84 84),Z1129,Z1129⟩,⟨Z2175,Z5603,Z2175,Z2175⟩,⟨Z3378,(R Z6430 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z456,(R (R Z4834 u76 76) u117 117),Z456,Z456⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5229,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2406,Z5759,Z2406,Z2406⟩,⟨Z3644,Z6725,Z3644,Z3644⟩⟩,⟨⟨Z693,Z4934,Z693,Z693⟩,⟨Z1717,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1717,Z1717⟩,⟨(R u116 Z2643 116),Z5970,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3824,Z6933,Z3824,Z3824⟩⟩,⟨⟨Z879,(R Z5031 u109 109),Z879,Z879⟩,⟨Z1931,Z5454,Z1931,Z1931⟩,⟨(R u121 Z2954 121),Z6148,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4276 u90 90),(R Z7297 u28 28),(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34220 ok34220)
