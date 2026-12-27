import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s33611 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11544002571) (lf 57349) (lf 57349)) (node (lf 30239724216359) (lf 1053968767111741542) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933972254741) (lf 15704342604) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107217) (lf 6125012663782550487052) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731907717) (lf 1053942375476805643) (lf 9731907717) (lf 9731907717)) (node (lf 1450033) (lf 1080992560946429992) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 1144040757645852748) (lf 50033349713947) (lf 50033349713947)) (node (lf 16376496348) (lf 118759604551712) (lf 16376496348) (lf 16376496348))) (node (node (lf 5570207763) (lf 1026937269984591883) (lf 5570207763) (lf 5570207763)) (node (lf 69823216672799) (lf 1026940573351444570) (lf 69823216672799) (lf 69823216672799)) (node (lf 123710025179345) (lf 9372063010803357253738) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 1071971072872398928) (lf 3244321) (lf 3244321))) (node (node (lf 14698111123) (lf 136350985846904) (lf 14698111123) (lf 14698111123)) (node (lf 1663051) (lf 8855446061760190873654) (lf 1663051) (lf 1663051)) (node (lf 16644964582) (lf 134702925594656) (lf 16644964582) (lf 16644964582)) (lf 3391835))) (node (node (node (lf 1335429) (lf 11543052299) (lf 1335429) (lf 1335429)) (node (lf 1333091880732491784) (lf 128654404042792) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 52232775720983) (lf 126458199326806) (lf 52232775720983) (lf 52232775720983)) (node (lf 1666396739890462770) (lf 8191264172823892541452) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 95118293082253) (lf 123158187999243) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080969475564880016) (lf 116561118855252) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 999920078253801626) (lf 8855446078252865290324) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1148553160883421374) (lf 1071957877390688292) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1243039678052057092) (lf 1144031961552699403) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 140200551833759) (lf 1080990365949755494) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772459235) (lf 1103512759717183496) (lf 15772459235) (lf 15772459235)) (lf 3244337)) (node (node (lf 2080595991) (lf 116561118724180) (lf 2080595991) (lf 2080595991)) (node (lf 1495237412451287052) (lf 15302393956) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458690250) (lf 1103489671985922086) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3391845))) (node (node (node (lf 2483101701) (lf 1409159) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 14630469672) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631495) (lf 136354475212896) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817079) (lf 7305658333195195957270) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 14630469643) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578646) (lf 15436447846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 8412724221582542372950) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227913) (lf 8781532975879558823974) (lf 3227913) (lf 3227913))) (node (node (lf 12282224791) (lf 1053967664244621323) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 116560447045686) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 1103473178103300116) (lf 125909316706469) (lf 125909316706469)) (lf 3227973)) (node (node (lf 1297089471455674384) (lf 15704752234) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12396716465226540220432) (lf 963886881375436884) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826572574823) (lf 1103496270666399806) (lf 69826572574823) (lf 69826572574823)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 139649520558206) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1035944469373550632) (lf 3154468903) (lf 3154468903)) (node (lf 1549291054346977364) (lf 981901273039798348) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17114783927) (lf 7453232287984164061210) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473609) (lf 16644104312) (lf 3288473609) (lf 3288473609)) (node (lf 12953526455) (lf 981901278542774356) (lf 12953526455) (lf 12953526455)) (node (lf 140202699579551) (lf 9150621008329054142554) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178773) (lf 7969930285327948841008) (lf 3178773) (lf 3178773))) (node (node (lf 118757323341960) (lf 117658213859368) (lf 118757323341960) (lf 118757323341960)) (node (lf 116561454579844) (lf 8412670160794827784246) (lf 116561454579844) (lf 116561454579844)) (node (lf 15504007335) (lf 1103496267982045206) (lf 15504007335) (lf 15504007335)) (lf 3211601)) (node (node (lf 8338730055520019054755) (lf 1035944472997576788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5839151123) (lf 1117012567241195610) (lf 5839151123) (lf 5839151123)) (node (lf 131407411994799) (lf 7969741112153366380552) (lf 131407411994799) (lf 131407411994799)) (lf 3449251)))) (node (node (node (node (lf 548869) (lf 1277963) (lf 548869) (lf 548869)) (node (lf 100617059360931) (lf 1117021360918298730) (lf 100617059360931) (lf 100617059360931)) (node (lf 1531272257522401300) (lf 117661971955796) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507191877809) (lf 8781343810401557757964) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 221195) (lf 1144014369366392843) (lf 221195) (lf 221195)) (node (lf 11216124826914795094032) (lf 100067101474870) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1558295504352788506) (lf 1144050653250650188) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1720444884563640382) (lf 1071978764487606304) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 10403094675) (lf 10403094675)) (node (lf 12953575599) (lf 1117012565899018330) (lf 12953575599) (lf 12953575599)) (node (lf 123709958062288) (lf 1103466580228128776) (lf 123709958062288) (lf 123709958062288)) (node (lf 3162407) (lf 8191327250706466537534) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230797) (lf 100066027733046) (lf 121506572230797) (lf 121506572230797)) (node (lf 99740291233317385788735498) (lf 9150611981338590085174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076801067) (lf 134705073340448) (lf 61030076801067) (lf 61030076801067)) (lf 3162463))) (node (node (node (lf 1335431) (lf 116557292929064) (lf 1335431) (lf 1335431)) (node (lf 10994736874783047434250) (lf 12214255656) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232641372183) (lf 139652339056726) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 828753600833699860) (lf 2007219) (lf 2007219))) (node (node (lf 774704907479523466) (lf 136352327729163) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499315) (lf 125357211877476) (lf 1499315) (lf 1499315)) (node (lf 14832853205) (lf 9150611997831264501844) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907))) (node (node (lf 10537312389) (lf 1053962168632688730) (lf 10537312389) (lf 10537312389)) (node (lf 106115624272048) (lf 1144042959756312682) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 134699569905676) (lf 15504007363) (lf 15504007363)) (lf 3424565)) (node (node (lf 6375596055) (lf 126456723374182) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 16644571256) (lf 6376005711) (lf 6376005711)) (node (lf 1071985919098699946) (lf 1103489672254357546) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539301))) (node (node (node (lf 4630618117) (lf 116559775956999) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 16107044904) (lf 130304007577741) (lf 130304007577741)) (node (lf 135804653068439) (lf 136354743648356) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 936849887629803542) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 15033524320) (lf 1302667) (lf 1302667)) (node (lf 135802505339063) (lf 17047060606) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364418591) (lf 9371972927815693402198) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178765) (lf 8781587019075087368230) (lf 3178765) (lf 3178765))) (node (node (lf 7896026205551422750854) (lf 1144040758250029158) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161633475) (lf 125356540198966) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 1103489670777962516) (lf 130307497435301) (lf 130307497435301)) (lf 3227975)) (node (node (lf 2885984291) (lf 116558702215244) (lf 2885984291) (lf 2885984291)) (node (lf 132506252353681) (lf 1035944475413495892) (lf 132506252353681) (lf 132506252353681)) (node (lf 69826572574767) (lf 1103512763743715396) (lf 69826572574767) (lf 69826572574767)) (lf 3457393))) (node (node (node (lf 73735) (lf 105565330522123) (lf 73735) (lf 73735)) (node (lf 7449468967) (lf 1144030862041055272) (lf 7449468967) (lf 7449468967)) (node (lf 14564384981) (lf 1144030862041055308) (lf 14564384981) (lf 14564384981)) (node (lf 9372063017957162926262) (lf 7453277323980437848090) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5436219409) (lf 17046683659) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261814) (lf 1053958872580833364) (lf 136352328261814) (lf 136352328261814)) (node (lf 1144037465621446814) (lf 9150666044325327929434) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211543) (lf 999903583229689918) (lf 3211543) (lf 3211543))) (node (node (lf 118759605043336) (lf 128653330300968) (lf 118759605043336) (lf 118759605043336)) (node (lf 125358554259588) (lf 9150539923744552026166) (lf 125358554259588) (lf 125358554259588)) (node (lf 16577781959) (lf 1103472078994309146) (lf 16577781959) (lf 16577781959)) (lf 3375445)) (node (node (lf 6778331173) (lf 1144030864054665300) (lf 6778331173) (lf 6778331173)) (node (lf 14698586323) (lf 1053965470992777312) (lf 14698586323) (lf 14698586323)) (node (lf 1080995317913796782) (lf 828759097586614280) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 123155772080139) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 12886310952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510330671253) (lf 126458065109076) (lf 121510330671253) (lf 121510330671253)) (node (lf 16174948529) (lf 7674593209172499939340) (lf 16174948529) (lf 16174948529))) (node (node (lf 1269899) (lf 1573003) (lf 1269899) (lf 1269899)) (node (lf 132503030849709) (lf 1008906383632629814) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510733439179) (lf 8855401042256591503444) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204310388959) (lf 7453250307880231714852) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013723795) (lf 981902375571374166) (lf 12013723795) (lf 12013723795)) (node (lf 140200686117039) (lf 1053965469650600032) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181475939) (lf 1103475376321282056) (lf 7181475939) (lf 7181475939)) (node (lf 3408169) (lf 8191327257303536304202) (lf 3408169) (lf 3408169))) (node (node (lf 120956816408716) (lf 1026920781068402742) (lf 120956816408716) (lf 120956816408716)) (node (lf 128657491845258) (lf 9371999931821271629878) (lf 128657491845258) (lf 128657491845258)) (node (lf 1630363545429098538) (lf 1103489671851704356) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3318163))) (node (node (node (lf 1597579) (lf 119852807553035) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 116561118134312) (lf 129204227498147) (lf 129204227498147)) (node (lf 103367511405016791359471638) (lf 128657491050586) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1859795) (lf 7969786154746709934100) (lf 1859795) (lf 1859795))) (node (node (lf 647185) (lf 14227767303) (lf 647185) (lf 647185)) (node (lf 1466515) (lf 136352328155256) (lf 1466515) (lf 1466515)) (node (lf 14832803997) (lf 9150639019429028773972) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 1144034161180262490) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 12886392886) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1103489670241091596) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 14966579355) (lf 139650862907518) (lf 14966579355) (lf 14966579355)) (node (lf 7449731147) (lf 119859653066828) (lf 7449731147) (lf 7449731147)) (node (lf 16175177957) (lf 1103489672657010736) (lf 16175177957) (lf 16175177957)) (lf 3457383))) (node (node (node (lf 9463472261) (lf 123156845821963) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693907596) (lf 119852807847976) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076770979996205891734) (lf 136354877866086) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798647) (lf 8191210135125922136086) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 15436144742) (lf 1433759) (lf 1433759)) (node (lf 105015642742935) (lf 123156845822028) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862875) (lf 9372026971011221946454) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293453) (lf 936849888971980842) (lf 3293453) (lf 3293453))) (node (node (lf 12416376969) (lf 1144046255204073483) (lf 12416376969) (lf 12416376969)) (node (lf 55531042086981) (lf 136351656640566) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 1103512760522489876) (lf 56631493189671) (lf 56631493189671)) (lf 3162443)) (node (node (lf 11476967587) (lf 128653330301004) (lf 11476967587) (lf 11476967587)) (node (lf 131956429430928) (lf 981902379396579414) (lf 131956429430928) (lf 131956429430928)) (node (lf 110620845065368920025317422) (lf 8191029983444245594120) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3391859))) (node (node (node (lf 1122439) (lf 963870384875814966) (lf 1122439) (lf 1122439)) (node (lf 12819243183) (lf 1035947767908483112) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930389) (lf 1035947767908483148) (lf 136904298930389) (lf 136904298930389)) (node (lf 206716307161176) (lf 972867685371379744) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456905) (lf 128649974611979) (lf 11879456905) (lf 11879456905)) (node (lf 12013887643) (lf 981902378054402134) (lf 12013887643) (lf 12013887643)) (node (lf 53332690018337) (lf 9371972933313251541088) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 1071964475802632260) (lf 3326231) (lf 3326231))) (node (node (lf 10404368998033136959498) (lf 1409180) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12027736546106338197510) (lf 8412679167994082541622) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175128805) (lf 1103486372645683226) (lf 16175128805) (lf 16175128805)) (lf 3490133)) (node (node (lf 125905692565637) (lf 1117010365802020950) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430134467) (lf 1144046259633373296) (lf 14430134467) (lf 14430134467)) (node (lf 1974385) (lf 972878683709308936) (lf 1974385) (lf 1974385)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136349911933048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 117659287601192) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002017000365523092) (lf 139652204838996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974899) (lf 936849886958714892) (lf 974899) (lf 974899))) (node (node (lf 1206973497100812292) (lf 117660630179926) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 132503030833297) (lf 1116992774689718326) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245001371) (lf 8855419056655101018196) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243271902) (lf 909828290805055524) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 7748434236364146507923) (lf 1053959967663112203) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325175) (lf 1053967668673855588) (lf 17114325175) (lf 17114325175)) (node (lf 6913024067) (lf 1103492968507588616) (lf 6913024067) (lf 6913024067)) (lf 3309867)) (node (node (lf 2214846491) (lf 1116992773615976502) (lf 2214846491) (lf 2214846491)) (node (lf 42336231399437) (lf 14228652116) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245323) (lf 1103500666968145956) (lf 131407546245323) (lf 131407546245323)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 139647037456424) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 136352327729192) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804653084887) (lf 125359358771296) (lf 135804653084887) (lf 135804653084887)) (node (lf 2040053) (lf 1071957876316946452) (lf 2040053) (lf 2040053))) (node (node (lf 385031) (lf 14362402902) (lf 385031) (lf 385031)) (node (lf 169328146415636) (lf 14362706006) (lf 169328146415636) (lf 169328146415636)) (node (lf 69825498701915) (lf 8412697199984778100822) (lf 69825498701915) (lf 69825498701915)) (node (lf 3547567) (lf 972878685722574886) (lf 3547567) (lf 3547567))) (node (node (lf 10256777044239291965446) (lf 1117015861950873696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 6644359235) (lf 1035933479626129462) (lf 6644359235) (lf 6644359235)) (node (lf 1603336999258325028) (lf 1103503963892465676) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3350935)) (node (node (lf 999903581552459926) (lf 14631010394) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1712209) (lf 128655746220108) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 134704134553680) (lf 1957999) (lf 1957999)) (lf 3457387))) (node (node (node (lf 10000375941) (lf 131952938975243) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 139646433067048) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348821) (lf 139653681234026) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 765696601867157530) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731789) (lf 16107233392) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 131952938975308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202833862815) (lf 9150593986731289870426) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244303) (lf 936849889374634032) (lf 3244303) (lf 3244303))) (node (node (lf 14563844233) (lf 12886179880) (lf 14563844233) (lf 14563844233)) (node (lf 11953940565910645915652) (lf 1116992771199696950) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13208400238163494748198) (lf 1103475377260806166) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3391821)) (node (node (lf 12013854883) (lf 963886878959517780) (lf 12013854883) (lf 12013854883)) (node (lf 6107603027) (lf 1117010368217940054) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090799) (lf 828753600028393480) (lf 132507192090799) (lf 132507192090799)) (lf 3252619))) (node (node (node (lf 1122313) (lf 981884780365135883) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 1053965465221333032) (lf 16040452267) (lf 16040452267)) (node (lf 1117015867454570708) (lf 1144034160575987788) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1121531563521802424) (lf 972868784883023904) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1204243) (lf 963886877550231636) (lf 1204243) (lf 1204243)) (node (lf 11946770586) (lf 1053959972092461142) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457315872) (lf 9372063005305799114848) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277083) (lf 1071965575314260038) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 125355869569124) (lf 120407060603027) (lf 120407060603027)) (node (lf 117661100425350) (lf 9150566945342316298294) (lf 117661100425350) (lf 117661100425350)) (node (lf 136355549855972) (lf 134701314785312) (lf 136355549855972) (lf 136355549855972)) (lf 3178841)) (node (node (lf 125355399856260) (lf 1035951070067343456) (lf 125355399856260) (lf 125355399856260)) (node (lf 8043744303020015894674) (lf 14630469708) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1657386792661942320) (lf 7969930263337716285448) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 3506559))))) (node (node (node (node (node (lf 90117) (lf 100066028216374) (lf 90117) (lf 90117)) (node (lf 56628540153895) (lf 1117019161895043174) (lf 56628540153895) (lf 56628540153895)) (node (lf 1531272257522516036) (lf 16107044940) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507192107185) (lf 6272586616372495335436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 79174032212100) (lf 1116992771199516683) (lf 79174032212100) (lf 79174032212100)) (node (lf 62125695688745) (lf 1144046255204073512) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224275530) (lf 1117021358502264908) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2089087) (lf 122058139484192) (lf 2089087) (lf 2089087))) (node (node (lf 1812127763) (lf 1035944471588290644) (lf 1812127763) (lf 1812127763)) (node (lf 1432179319744348190) (lf 1035947772606201946) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123709890961617) (lf 1103458883646619656) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277089) (lf 999917876880851032) (lf 3277089) (lf 3277089))) (node (node (lf 8043492070650799079562) (lf 139649520730238) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 58829979623499) (lf 9150593966940080570422) (lf 58829979623499) (lf 58829979623499)) (node (lf 16644964580) (lf 134703328296992) (lf 16644964580) (lf 16644964580)) (lf 3440987))) (node (node (node (lf 1597573) (lf 12885229579) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 131952938975272) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 128657222615126) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 8191327223218675843084) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 125357211287563) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466419) (lf 117660630483030) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 9150593983432754987092) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162371) (lf 7969930278730879074340) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 1008926169741606923) (lf 10537312403) (lf 10537312403)) (node (lf 9371810785588483047582) (lf 1117019162968784998) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369789635) (lf 1103463281961631756) (lf 15369789635) (lf 15369789635)) (lf 3309873)) (node (node (lf 4228112411) (lf 117660630351958) (lf 4228112411) (lf 4228112411)) (node (lf 1495239061920055308) (lf 15436611686) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458690218) (lf 1103496269055787046) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424613))) (node (node (node (lf 4630585349) (lf 1409035) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 15033172008) (lf 130303739125901) (lf 130303739125901)) (node (lf 122609976631447) (lf 139653010145376) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147495) (lf 7969741119849947774998) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 15033171975) (lf 1187975) (lf 1187975)) (node (lf 11437512780695877238806) (lf 15704883306) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701855) (lf 8486511197877514797142) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260681) (lf 7969885243834116915238) (lf 3260681) (lf 3260681))) (node (node (lf 14429708439) (lf 1080989262411497483) (lf 14429708439) (lf 14429708439)) (node (lf 13624729795) (lf 117659958689846) (lf 13624729795) (lf 13624729795)) (node (lf 15906676933) (lf 1103475377126588436) (lf 15906676933) (lf 15906676933)) (lf 3342661)) (node (node (lf 158336117121040) (lf 16107405424) (lf 158336117121040) (lf 158336117121040)) (node (lf 101553901350691461298487312) (lf 981901279884951636) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129856897103) (lf 1103500668712976446) (lf 62129856897103) (lf 62129856897103)) (lf 3375473))) (node (node (node (lf 13221798021) (lf 139649520484363) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 1053958868151468072) (lf 4228243499) (lf 4228243499)) (node (lf 1549304248956297302) (lf 1008922871206674508) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577781975) (lf 7453250302382673575962) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957257) (lf 16644137080) (lf 5435957257) (lf 5435957257)) (node (lf 136902151184567) (lf 1008922876307046484) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144037465621479638) (lf 8855491117547673960538) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195157) (lf 8191327243009885143088) (lf 3195157) (lf 3195157))) (node (node (lf 118759605059732) (lf 119857237147688) (lf 118759605059732) (lf 118759605059732)) (node (lf 125357547602052) (lf 8486457137089800208438) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577847527) (lf 1103500666028621846) (lf 16577847527) (lf 16577847527)) (lf 3244369)) (node (node (lf 1351717) (lf 1053958871507091540) (lf 1351717) (lf 1351717)) (node (lf 6107586627) (lf 1144034165005467738) (lf 6107586627) (lf 6107586627)) (node (lf 140203773485231) (lf 8191102041038283653128) (lf 140203773485231) (lf 140203773485231)) (lf 3473785)))) (node (node (node (node (lf 155655) (lf 1278091) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 1144042958682570858) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311307530437) (lf 119860995244116) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175177937) (lf 828752500785184780) (lf 16175177937) (lf 16175177937))) (node (node (lf 352267) (lf 1572871) (lf 352267) (lf 352267)) (node (lf 1369155862660497424) (lf 954863188104085558) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12765570287405265141786) (lf 8043744303011894837332) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1720444884563509310) (lf 828753601907441700) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12013707411) (lf 1117009263874179083) (lf 12013707411) (lf 12013707411)) (node (lf 12953575583) (lf 1144034163663290458) (lf 12953575583) (lf 12953575583)) (node (lf 123709823844560) (lf 134699301470216) (lf 123709823844560) (lf 123709823844560)) (node (lf 3227943) (lf 7969930296323065118788) (lf 3227943) (lf 3227943))) (node (node (lf 121506572181645) (lf 954863187030343734) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314768067) (lf 9371981917422762115126) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 134706147213344) (lf 61030076604459) (lf 61030076604459)) (lf 3211615))) (node (node (node (lf 1597575) (lf 116553870016523) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 954863182198259752) (lf 11745468587) (lf 11745468587)) (node (lf 65426780905495) (lf 123159932829786) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023651) (lf 7305658332095684329492) (lf 2023651) (lf 2023651))) (node (node (lf 774704907278172292) (lf 139650862735486) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12282388643) (lf 126456723505254) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 9150621005030519259220) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 7453277330577507614758) (lf 3260675) (lf 3260675))) (node (node (lf 14295474325) (lf 1053962166686400523) (lf 14295474325) (lf 14295474325)) (node (lf 12953567416) (lf 1117024660526923888) (lf 12953567416) (lf 12953567416)) (node (lf 15504007331) (lf 1103472078054785036) (lf 15504007331) (lf 15504007331)) (lf 3473717)) (node (node (lf 6375858207) (lf 128655746629738) (lf 6375858207) (lf 6375858207)) (node (lf 7449747535) (lf 17047224446) (lf 7449747535) (lf 7449747535)) (node (lf 16175177963) (lf 1103496269324222506) (lf 16175177963) (lf 16175177963)) (lf 3359079))) (node (node (node (lf 2483200005) (lf 116559775957003) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 16643981352) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798002144061571270) (lf 139653278580836) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800663) (lf 972878684648833046) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433739) (lf 15301927012) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 116559775957068) (lf 101717107859607) (lf 101717107859607)) (node (lf 105784551419033653416149022) (lf 9150621006130030886998) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195149) (lf 8191327237512327004198) (lf 3195149) (lf 3195149))) (node (node (lf 10134659209) (lf 1080992560946429963) (lf 10134659209) (lf 10134659209)) (node (lf 15235375299) (lf 126456051843126) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 1103492969312894996) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260743)) (node (node (lf 6644080675) (lf 117658213859404) (lf 6644080675) (lf 6644080675)) (node (lf 16107962577) (lf 1053958873923010644) (lf 16107962577) (lf 16107962577)) (node (lf 69826438324327) (lf 1103503968455868496) (lf 69826438324327) (lf 69826438324327)) (lf 3482023))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 7449600047) (lf 1008923970718318632) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930391) (lf 981902372551442508) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 936849887898239002) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 119852807847947) (lf 9731940489) (lf 9731940489)) (node (lf 12819259563) (lf 1080980470345105492) (lf 12819259563) (lf 12819259563)) (node (lf 1144036915530088606) (lf 9372026973210245202010) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3227927) (lf 909834889216999492) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 139648446742568) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1103473178505953306) (lf 15503777959) (lf 15503777959)) (lf 3391829)) (node (node (lf 6778298373) (lf 981902376980660310) (lf 6778298373) (lf 6778298373)) (node (lf 14295916739) (lf 1117018064799334500) (lf 14295916739) (lf 14295916739)) (node (lf 1144046262788374702) (lf 7453277314084833198088) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 125354795368459) (lf 286739) (lf 286739)) (node (lf 1035927981531652230) (lf 1409064) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 9003002018649834406084) (lf 128657088397396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919390896) (lf 7453250294686092181516) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1400971) (lf 12885524491) (lf 1400971) (lf 1400971)) (node (lf 132504104607919) (lf 1026920782142144566) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510733373595) (lf 9150548947436481200212) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204310388927) (lf 828759099465662500) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161207443) (lf 1008923973335646294) (lf 14161207443) (lf 14161207443)) (node (lf 140200686117023) (lf 1080987067414872160) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778806339) (lf 134702523547656) (lf 6778806339) (lf 6778806339)) (node (lf 3522857) (lf 8191327260602071187536) (lf 3522857) (lf 3522857))) (node (node (lf 990878240020267148) (lf 1035927980323160118) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053962173196812426) (lf 9372026953419035902006) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1630363545428901930) (lf 1103490771363348516) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3342687))) (node (node (node (lf 1335443) (lf 123151745089547) (lf 1335443) (lf 1335443)) (node (lf 15772000427) (lf 117660629778472) (lf 15772000427) (lf 15772000427)) (node (lf 122610110882003) (lf 131956025983066) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 855785094202769428) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 14228185172) (lf 253963) (lf 253963)) (node (lf 417813) (lf 139650863038590) (lf 417813) (lf 417813)) (node (lf 1008927827197329564) (lf 9371999948313946046548) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251))) (node (node (lf 1237015) (lf 1144034160575987723) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 954868686333313078) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 1103492968776024076) (lf 55531981545509) (lf 55531981545509)) (lf 3522871)) (node (node (lf 12819095703) (lf 1278028) (lf 12819095703) (lf 12819095703)) (node (lf 6375989319) (lf 123158187999308) (lf 6375989319) (lf 6375989319)) (node (lf 16175177901) (lf 134702926594110) (lf 16175177901) (lf 16175177901)) (lf 3359083))) (node (node (node (lf 10000343173) (lf 125355869110283) (lf 10000343173) (lf 10000343173)) (node (lf 1062944631225090188) (lf 128649974612008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061472918) (lf 139653412798566) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986667575) (lf 8191246163922941165590) (lf 7986667575) (lf 7986667575))) (node (node (lf 783713206245867654) (lf 15435874315) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 135802505322647) (lf 125355869110348) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195679) (lf 9372062999808240975958) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326221) (lf 999900283755282474) (lf 3326221) (lf 3326221))) (node (node (lf 14563860617) (lf 1144050653854679160) (lf 14563860617) (lf 14563860617)) (node (lf 55531042021381) (lf 139650191573046) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808136231) (lf 134700240994326) (lf 61029808136231) (lf 61029808136231)) (lf 3195211)) (node (node (lf 12013838499) (lf 131951865233484) (lf 12013838499) (lf 12013838499)) (node (lf 131956429430928) (lf 1008923977160851542) (lf 131956429430928) (lf 131956429430928)) (node (lf 110621361574202983892762670) (lf 828752500516749320) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3424627))) (node (node (node (lf 1237127) (lf 963870381587218443) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 1080983764853276712) (lf 16040468655) (lf 16040468655)) (node (lf 15101272277) (lf 1053962166686400588) (lf 15101272277) (lf 15101272277)) (node (lf 25233924184) (lf 101166210138144) (lf 25233924184) (lf 25233924184))) (node (node (lf 14026940553) (lf 136347495530507) (lf 14026940553) (lf 14026940553)) (node (lf 12752142506) (lf 1008923975818674262) (lf 12752142506) (lf 12752142506)) (node (lf 53332689952801) (lf 9150621011627589025888) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 936857586492899398) (lf 3162395) (lf 3162395))) (node (node (lf 10671595675) (lf 11544002636) (lf 10671595675) (lf 10671595675)) (node (lf 12027736550504384708614) (lf 9150548930943806783542) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16711999717) (lf 1103492969715548186) (lf 16711999717) (lf 16711999717)) (lf 3359063)) (node (node (lf 94569074278532) (lf 1144031963566293078) (lf 94569074278532) (lf 94569074278532)) (node (lf 14430134419) (lf 1144050657679884408) (lf 14430134419) (lf 14430134419)) (node (lf 62129856716849) (lf 999900281473581064) (lf 62129856716849) (lf 62129856716849)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 136349911810059) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 119858310889512) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002018649834291348) (lf 119861129461846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 811091) (lf 972878683977744396) (lf 811091) (lf 811091))) (node (node (lf 9887797105876965343236) (lf 117660629778443) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 132504104607889) (lf 1144014372453990454) (lf 132504104607889) (lf 132504104607889)) (node (lf 120410684874907) (lf 9150566961834990714964) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243271870) (lf 936849888569327652) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1220629) (lf 1117010364392734806) (lf 1220629) (lf 1220629)) (node (lf 17114325167) (lf 1117018063457157220) (lf 17114325167) (lf 17114325167)) (node (lf 6913024035) (lf 1103496267042521096) (lf 6913024035) (lf 6913024035)) (lf 3326251)) (node (node (lf 2214846487) (lf 1144014371380248630) (lf 2214846487) (lf 2214846487)) (node (lf 44535388872717) (lf 14362869846) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 1103503965503078436) (lf 131407411962059) (lf 131407411962059)) (lf 3490145))) (node (node (node (lf 1089541) (lf 139646432772107) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 622632) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110881943) (lf 126458870415456) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007269) (lf 7969876226739257507860) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 14362001419) (lf 385055) (lf 385055)) (node (lf 1499191) (lf 14631141466) (lf 1499191) (lf 1499191)) (node (lf 53332690001999) (lf 8855419057754612645974) (lf 53332690001999) (lf 53332690001999)) (node (lf 3383707) (lf 999900283486847014) (lf 3383707) (lf 3383707))) (node (node (lf 10671546515) (lf 1117015860944044043) (lf 10671546515) (lf 10671546515)) (node (lf 13356277955) (lf 1053947878135644214) (lf 13356277955) (lf 13356277955)) (node (lf 195719848296484) (lf 1103464382010146836) (lf 195719848296484) (lf 195719848296484)) (lf 3547567)) (node (node (lf 158331889238032) (lf 15033663584) (lf 158331889238032) (lf 158331889238032)) (node (lf 62128917192781) (lf 131954281152588) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929895) (lf 134704671424600) (lf 62129856929895) (lf 62129856929895)) (lf 3506539))) (node (node (node (lf 11074117765) (lf 136350985674872) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 963886874261880872) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882133) (lf 136355548954736) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130743) (lf 7453223280784909303834) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 16107044875) (lf 3288473613) (lf 3288473613)) (node (lf 9076626847213796245654) (lf 136350985551948) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699612375) (lf 8855464095949909688410) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260687) (lf 972878686393663536) (lf 3260687) (lf 3260687))) (node (node (lf 14564139157) (lf 1277992) (lf 14564139157) (lf 14564139157)) (node (lf 125908377182403) (lf 1144014369366573110) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400242012120989734) (lf 1103478675795738646) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457357)) (node (node (lf 15235080355) (lf 981901277469032532) (lf 15235080355) (lf 15235080355)) (node (lf 5704933443) (lf 1026940574693621850) (lf 5704933443) (lf 5704933443)) (node (lf 140203907735783) (lf 7305658325498614562824) (lf 140203907735783) (lf 140203907735783)) (lf 3375481))) (node (node (node (lf 9740061023700435124228) (lf 1026920777309929483) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 1080987063388209192) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 1117015860944044108) (lf 1794139) (lf 1794139)) (node (lf 2007277) (lf 999890383049900064) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 1008922873824018516) (lf 1543675923) (lf 1543675923)) (node (lf 104465551409306) (lf 1117010366875762774) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401054597152) (lf 8855491123045232099428) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293467) (lf 936859785516154954) (lf 3293467) (lf 3293467))) (node (node (lf 14698127515) (lf 126455381196902) (lf 14698127515) (lf 14698127515)) (node (lf 126457193447558) (lf 9371927874227233570870) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355549855972) (lf 134701583253536) (lf 136355549855972) (lf 136355549855972)) (lf 3227993)) (node (node (lf 125355869642884) (lf 1053965468576858208) (lf 125355869642884) (lf 125355869642884)) (node (lf 1744981) (lf 15033172044) (lf 1744981) (lf 1744981)) (node (lf 1657386792661942320) (lf 8781587002582412951560) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 10470121479))))) (node (node (node (node (node (lf 155653) (lf 12886179851) (lf 155653) (lf 155653)) (node (lf 88858040197222780681601030) (lf 1144040759659315302) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1531272257522515988) (lf 16643981388) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16175194321) (lf 7305604284502109274124) (lf 16175194321) (lf 16175194321))) (node (node (lf 1138699) (lf 1144014369366392839) (lf 1138699) (lf 1138699)) (node (lf 62125695639569) (lf 105565331488822) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558297154224275482) (lf 1144042956669141068) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 69826438225983) (lf 999907975236206624) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5570224147) (lf 1053958868151468043) (lf 5570224147) (lf 5570224147)) (node (lf 1432213954964602910) (lf 1053962171115716698) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 123709958095064) (lf 1103463281693196296) (lf 123709958095064) (lf 123709958095064)) (node (lf 3326241) (lf 1071975470918910040) (lf 3326241) (lf 3326241))) (node (node (lf 86322065875085) (lf 105565331357750) (lf 86322065875085) (lf 86322065875085)) (node (lf 99739700883462732043010058) (lf 9371954895824997842998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 134704133701664) (lf 1925227) (lf 1925227)) (lf 3473755))) (node (node (node (lf 1138823) (lf 1105960) (lf 1138823) (lf 1138823)) (node (lf 1342097980609806346) (lf 136350985551912) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 52232641470535) (lf 131955757547606) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 972858889278324756) (lf 2007267) (lf 2007267))) (node (node (lf 702640716170477700) (lf 128655746220043) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 450611) (lf 119859653738586) (lf 450611) (lf 450611)) (node (lf 999919527894007962) (lf 9371954912317672259668) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3187075) (lf 8191327236412815376420) (lf 3187075) (lf 3187075))) (node (node (lf 14295408787) (lf 1026940568519524363) (lf 14295408787) (lf 14295408787)) (node (lf 106115691389105) (lf 1080992564973011050) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 1103464381473275916) (lf 15369789603) (lf 15369789603)) (lf 3375413)) (node (node (lf 6375596059) (lf 123158188490848) (lf 6375596059) (lf 6375596059)) (node (lf 5436465227) (lf 15705047146) (lf 5436465227) (lf 5436465227)) (node (lf 1071986469458493610) (lf 1103512761730449446) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3457381))) (node (node (node (lf 1409392645) (lf 11543347207) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 15435874344) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068487) (lf 128658162139236) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 8191102048734865047574) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 16107536496) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825364451415) (lf 9150593984532266614870) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 8191246172719034187814) (lf 3293449) (lf 3293449))) (node (node (lf 14429905047) (lf 1117018059967332363) (lf 14429905047) (lf 14429905047)) (node (lf 14161600707) (lf 119858981978166) (lf 14161600707) (lf 14161600707)) (node (lf 15906676901) (lf 134702523645972) (lf 15906676901) (lf 15906676901)) (lf 3162439)) (node (node (lf 1335331) (lf 16644276344) (lf 1335331) (lf 1335331)) (node (lf 12396716473473078771728) (lf 1008922877649223764) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856897071) (lf 1103490773510832196) (lf 62129856897071) (lf 62129856897071)) (lf 3408241))) (node (node (node (lf 7231862348606289805445) (lf 105565330522119) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 1080980466318344232) (lf 7449468971) (lf 7449468971)) (node (lf 123709622509781) (lf 1080980466318344268) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577781943) (lf 7674611231267590848538) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288604689) (lf 17046683655) (lf 3288604689) (lf 3288604689)) (node (lf 16711622839) (lf 1026937274816561236) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708973726) (lf 9150639022727563657306) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3227925) (lf 8781650074967428808752) (lf 3227925) (lf 3227925))) (node (node (lf 972878684649324680) (lf 123155772080168) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1026937276495052932) (lf 8634031089679745056822) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1103512760656707606) (lf 16040911047) (lf 16040911047)) (lf 3260753)) (node (node (lf 6778298403) (lf 1080980469271363668) (lf 6778298403) (lf 6778298403)) (node (lf 6107586579) (lf 1026943873228505184) (lf 6107586579) (lf 6107586579)) (node (lf 140203773452463) (lf 8781397851398063046664) (lf 140203773452463) (lf 140203773452463)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 10469605387) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 1144050655263965304) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117112149942421) (lf 123159530176596) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175177905) (lf 7453223273088327909388) (lf 16175177905) (lf 16175177905))) (node (node (lf 614411) (lf 1572999) (lf 614411) (lf 614411)) (node (lf 11216124826914795094032) (lf 963870387358842934) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610379350219) (lf 8265105231896812109908) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884026638398) (lf 7453232293481722200100) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14161191059) (lf 1144030862645379156) (lf 14161191059) (lf 14161191059)) (node (lf 17114341567) (lf 1026943871886327904) (lf 17114341567) (lf 17114341567)) (node (lf 1859683) (lf 1103472077786349576) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 8191327254005001420868) (lf 3260711) (lf 3260711))) (node (node (lf 86321998758028) (lf 963870386285101110) (lf 86321998758028) (lf 86321998758028)) (node (lf 119860392116362) (lf 8855491097756464660534) (lf 119860392116362) (lf 119860392116362)) (node (lf 58830516477995) (lf 1103478676735262756) (lf 58830516477995) (lf 58830516477995)) (lf 3244383))) (node (node (node (lf 1204363) (lf 117656804573224) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 1116992771199516712) (lf 129204361732267) (lf 129204361732267)) (node (lf 103367511432038939215151174) (lf 125358956118106) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023635) (lf 7969741118750436147220) (lf 2023635) (lf 2023635))) (node (node (lf 139275) (lf 139650862661643) (lf 139275) (lf 139275)) (node (lf 12282388627) (lf 128655746760810) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 9371981933915436531796) (lf 15101305045) (lf 15101305045)) (node (lf 3285391) (lf 7969786164642314584102) (lf 3285391) (lf 3285391))) (node (node (lf 14295408773) (lf 1080983764853276683) (lf 14295408773) (lf 14295408773)) (node (lf 12953567408) (lf 1144046258291196016) (lf 12953567408) (lf 12953567408)) (node (lf 15772442819) (lf 1103473177566429196) (lf 15772442819) (lf 15772442819)) (lf 3522869)) (node (node (lf 10671579287) (lf 131954281513072) (lf 10671579287) (lf 10671579287)) (node (lf 5302214727) (lf 116561118134348) (lf 5302214727) (lf 5302214727)) (node (lf 15906726117) (lf 1103500667370799146) (lf 15906726117) (lf 15906726117)) (lf 3408231))) (node (node (node (lf 4630683653) (lf 119858311258202) (lf 4630683653) (lf 4630683653)) (node (lf 792728653582860428) (lf 17046683688) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8191327264458147414166) (lf 128658296356966) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800631) (lf 999900282413105174) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 15301640203) (lf 1302663) (lf 1302663)) (node (lf 135802102669463) (lf 117659287601228) (lf 135802102669463) (lf 135802102669463)) (node (lf 105785658228184424664121374) (lf 9150639020528540401750) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244301) (lf 8781623047872106397734) (lf 3244301) (lf 3244301))) (node (node (lf 12416376981) (lf 1117021358502264843) (lf 12416376981) (lf 12416376981)) (node (lf 8338874188302428700867) (lf 128655075131446) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 1103496267847827476) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 2886000675) (lf 123155772080204) (lf 2886000675) (lf 2886000675)) (node (lf 15034097808) (lf 1117009268706312276) (lf 15034097808) (lf 15034097808)) (node (lf 69826438324303) (lf 1103503968992739416) (lf 69826438324303) (lf 69826438324303)) (lf 3506545))) (node (node (node (lf 319495) (lf 100060658843655) (lf 319495) (lf 319495)) (node (lf 11879702699) (lf 1117010363385823272) (lf 11879702699) (lf 11879702699)) (node (lf 15101272279) (lf 1117010363385823308) (lf 15101272279) (lf 15101272279)) (node (lf 206716307161176) (lf 972878684917268506) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879456909) (lf 119856096297036) (lf 11879456909) (lf 11879456909)) (node (lf 12819259547) (lf 1117009267364134996) (lf 12819259547) (lf 12819259547)) (node (lf 1843297) (lf 9372063002007264231514) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 936856486981271620) (lf 3277079) (lf 3277079))) (node (node (lf 1270031589404983306) (lf 100067102130230) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 56630687883331) (lf 8043744286519220420662) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407143297191) (lf 1103475377529241626) (lf 131407143297191) (lf 131407143297191)) (lf 3424597)) (node (node (lf 10773348921001831055364) (lf 1026938373254447190) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14295916691) (lf 1117021363334217834) (lf 14295916691) (lf 14295916691)) (node (lf 1144046262788341934) (lf 7969786148149640167432) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 126454307283046) (lf 548883) (lf 548883)) (node (lf 8486322024707295297670) (lf 11543347240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406036) (lf 131955623329876) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974947) (lf 882806691430170636) (lf 974947) (lf 974947))) (node (node (lf 1663115) (lf 116561118134283) (lf 1663115) (lf 1663115)) (node (lf 106114751766673) (lf 1053942379906416694) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066955) (lf 9371909876321398472788) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 7453277329477995986980) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013756563) (lf 1008923970718318603) (lf 12013756563) (lf 12013756563)) (node (lf 12819292335) (lf 1117015864433901664) (lf 12819292335) (lf 12819292335)) (node (lf 6778806307) (lf 1103486371437723656) (lf 6778806307) (lf 6778806307)) (lf 3162411)) (node (node (lf 120956816359564) (lf 1053942378832674870) (lf 120956816359564) (lf 120956816359564)) (node (lf 44535388921925) (lf 9372062982216054931510) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 1103492970386636836) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375457))) (node (node (node (lf 1597587) (lf 136347495235595) (lf 1597587) (lf 1597587)) (node (lf 15772016811) (lf 119859653066792) (lf 15772016811) (lf 15772016811)) (node (lf 119311441748119) (lf 136354072559706) (lf 119311441748119) (lf 119311441748119)) (node (lf 1728691) (lf 972878684514615316) (lf 1728691) (lf 1728691))) (node (node (lf 385035) (lf 14227767307) (lf 385035) (lf 385035)) (node (lf 3422855189) (lf 1409100) (lf 3422855189) (lf 3422855189)) (node (lf 1826911) (lf 9372026969911710318676) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 909828290939273254) (lf 3482023) (lf 3482023))) (node (node (lf 10256632915856606773254) (lf 1026943867054456843) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 5033730115) (lf 981890284097585206) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 1103496267310956556) (lf 195719848542276) (lf 195719848542276)) (lf 3277119)) (node (node (lf 14966579351) (lf 14228357204) (lf 14966579351) (lf 14966579351)) (node (lf 7449731143) (lf 125357211287628) (lf 7449731143) (lf 7449731143)) (node (lf 15906676909) (lf 134703329247300) (lf 15906676909) (lf 15906676909)) (lf 3391851))) (node (node (node (lf 11074084997) (lf 128654404042759) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 131948912148520) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798001593970114710) (lf 131957099724906) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114800375) (lf 8191327228716233981974) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187857) (lf 15704580202) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 126455380754508) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862871) (lf 8486511200076538052698) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162383) (lf 7674755355251759988778) (lf 3162383) (lf 3162383))) (node (node (lf 14564139159) (lf 1144050653250650123) (lf 14564139159) (lf 14564139159)) (node (lf 11953868503918561476612) (lf 1053942375476985910) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13208400242012121219142) (lf 1103472078725873686) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244363)) (node (node (lf 15235063971) (lf 136349911810124) (lf 15235063971) (lf 15235063971)) (node (lf 1728595) (lf 1026938375670366294) (lf 1728595) (lf 1728595)) (node (lf 132507192090855) (lf 7453223270889304653832) (lf 132507192090855) (lf 132507192090855)) (lf 3473779))) (node (node (node (lf 1368199) (lf 981884780365135879) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 16711885013) (lf 1080983764853276748) (lf 16711885013) (lf 16711885013)) (node (lf 16712130777) (lf 891803990382395424) (lf 16712130777) (lf 16712130777))) (node (node (lf 14027202705) (lf 139646433067019) (lf 14027202705) (lf 14027202705)) (node (lf 12752142490) (lf 1026938374328189014) (lf 12752142490) (lf 12752142490)) (node (lf 53332287299617) (lf 9150639026026098540640) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 972886383511928902) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 116559776546900) (lf 120407194837147) (lf 120407194837147)) (node (lf 12027736550504854511622) (lf 9371909859828724056118) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16712081639) (lf 1103500666297057306) (lf 16712081639) (lf 16712081639)) (lf 3424599)) (node (node (lf 125355869642914) (lf 1035947771532460122) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698569923) (lf 14227767372) (lf 14698569923) (lf 14698569923)) (node (lf 202317723713616) (lf 8191237149027105013768) (lf 202317723713616) (lf 202317723713616)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 139648446816382) (lf 1138821) (lf 1138821)) (node (lf 26940786647049) (lf 123156845821992) (lf 26940786647049) (lf 26940786647049)) (node (lf 1761367) (lf 123159664394326) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 999900281742016524) (lf 811059) (lf 811059))) (node (node (lf 1207006482650996746) (lf 119859653066763) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 864788446912544912) (lf 1573036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867210) (lf 9371927890719907987540) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204243140798) (lf 972878685588357156) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5704425491) (lf 1117010363385823243) (lf 5704425491) (lf 5704425491)) (node (lf 17114325151) (lf 1144039661221429348) (lf 17114325151) (lf 17114325151)) (node (lf 7181459491) (lf 1103500665089097736) (lf 7181459491) (lf 7181459491)) (lf 3178801)) (node (node (lf 4228128799) (lf 1573020) (lf 4228128799) (lf 4228128799)) (node (lf 1495239061920104516) (lf 14631305306) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 131407411962027) (lf 1103475378334548006) (lf 131407411962027) (lf 131407411962027)) (lf 3514795))) (node (node (node (lf 872488965) (lf 12886310923) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 14227767336) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441649815) (lf 128657893703776) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007253) (lf 8191246162823429537812) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 14362435670) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 15033794656) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 9150566962934502342742) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178761) (lf 1071957877524906022) (lf 3178761) (lf 3178761))) (node (node (lf 12282159251) (lf 1144037459715145824) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 1116998272918945846) (lf 13624713411) (lf 13624713411)) (node (lf 15369789637) (lf 134700106776596) (lf 15369789637) (lf 15369789637)) (lf 3178821)) (node (node (lf 1297089471455674384) (lf 15302099044) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 62128917192721) (lf 136352327729228) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574827) (lf 134705074077790) (lf 69826572574827) (lf 69826572574827)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 136350985551883) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 981901273039798312) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769431) (lf 139654083887216) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 7969732114849716273178) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957261) (lf 16107266160) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 139649520484428) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245099679) (lf 9371972930014716657754) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293455) (lf 1071957878195994672) (lf 3293455) (lf 3293455))) (node (node (lf 14564139145) (lf 10469605416) (lf 14564139145) (lf 14564139145)) (node (lf 125908377182341) (lf 7896161326730020814902) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 134702523662358) (lf 16040911075) (lf 16040911075)) (lf 3490125)) (node (node (lf 12013887651) (lf 1008922875233304660) (lf 12013887651) (lf 12013887651)) (node (lf 5704933395) (lf 1053962172457893978) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735727) (lf 7453232278088559411208) (lf 140203907735727) (lf 140203907735727)) (lf 3408249))) (node (node (node (lf 1188959098322862084) (lf 1035927978913873974) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040452263) (lf 1117015860944044072) (lf 16040452263) (lf 16040452263)) (node (lf 52232909905995) (lf 1144037459110920268) (lf 52232909905995) (lf 52232909905995)) (node (lf 2007261) (lf 1071947978161569824) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 1008922871206674443) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 1144031964640034902) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 9372063008604333998182) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178785) (lf 972888582535184458) (lf 3178785) (lf 3178785))) (node (node (lf 10671579283) (lf 128654404452458) (lf 10671579283) (lf 10671579283)) (node (lf 126458200121478) (lf 8412724203990356328502) (lf 126458200121478) (lf 126458200121478)) (node (lf 16108011748) (lf 134701985955872) (lf 16108011748) (lf 16108011748)) (lf 3277145)) (node (node (lf 1368103) (lf 1117015863360159840) (lf 1368103) (lf 1368103)) (node (lf 48933972369429) (lf 15301640268) (lf 48933972369429) (lf 48933972369429)) (node (lf 202317723467824) (lf 8191327221019652587528) (lf 202317723467824) (lf 202317723467824)) (lf 1105931))))) (node (node (node (node (node (lf 286725) (lf 1278087) (lf 286725) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1080992563899269226) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531270608053633044) (lf 17046683724) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16175194289) (lf 7453178237092054122508) (lf 16175194289) (lf 16175194289))) (node (node (lf 106507) (lf 1144014369970962486) (lf 106507) (lf 106507)) (node (lf 1369121227842846736) (lf 12215222326) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1558297154224209946) (lf 1117024657037197388) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884563640414) (lf 999917870841004064) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10134659219) (lf 1080980466318344203) (lf 10134659219) (lf 10134659219)) (node (lf 12953575607) (lf 1080983768879988826) (lf 12953575607) (lf 12953575607)) (node (lf 123709958095056) (lf 1103464381204840456) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227941) (lf 1071978769453793374) (lf 3227941) (lf 3227941))) (node (node (lf 121506572230805) (lf 12215091254) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291179273090748661770) (lf 8634103147273783115830) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801099) (lf 134704670638112) (lf 61030076801099) (lf 61030076801099)) (lf 3490139))) (node (node (node (lf 1204359) (lf 5100601355) (lf 1204359) (lf 1204359)) (node (lf 1342130966160039946) (lf 139649520484392) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 47834326425623) (lf 136353804124246) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007251) (lf 7969732111551181389844) (lf 2007251) (lf 2007251))) (node (node (lf 774698310208405636) (lf 131954281152523) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 417827) (lf 123158188621920) (lf 417827) (lf 417827)) (node (lf 15101305051) (lf 8855464092651374805076) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 1035947770123173978) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115624272048) (lf 1117021361992040554) (lf 106115624272048) (lf 106115624272048)) (node (lf 15772475619) (lf 1103466580496564236) (lf 15772475619) (lf 15772475619)) (lf 3391797)) (node (node (lf 4228112407) (lf 125357211746404) (lf 4228112407) (lf 4228112407)) (node (lf 5436465223) (lf 16107700336) (lf 5436465223) (lf 5436465223)) (node (lf 1062978719843958954) (lf 134702523826218) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506533))) (node (node (node (lf 2483134469) (lf 11543347211) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577765) (lf 15704342568) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 131956697071716) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 891813891356016662) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 15033171979) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 16644407416) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825364451407) (lf 9371954913417183887446) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326217) (lf 7969930279830390702118) (lf 3326217) (lf 3326217))) (node (node (lf 118209782145171) (lf 1144039658134208523) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235342531) (lf 123157516910646) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 1103486372243030036) (lf 15369543845) (lf 15369543845)) (lf 3211591)) (node (node (lf 2617548835) (lf 17046929534) (lf 2617548835) (lf 2617548835)) (node (lf 12396716473473078755344) (lf 1026937276158738516) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826572574799) (lf 1103503967650562116) (lf 69826572574799) (lf 69826572574799)) (lf 3441009))) (node (node (node (lf 1105927) (lf 105565331185718) (lf 1105927) (lf 1105927)) (node (lf 4228243495) (lf 1117009263874179112) (lf 4228243495) (lf 4228243495)) (node (lf 136903762043093) (lf 1117009263874179148) (lf 136903762043093) (lf 136903762043093)) (node (lf 16577650871) (lf 8191120065332397817882) (lf 16577650871) (lf 16577650871))) (node (node (lf 5436088337) (lf 17046757502) (lf 5436088337) (lf 5436088337)) (node (lf 16711688377) (lf 1035944474071318612) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 9371999951612480929882) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162391) (lf 972881985465417790) (lf 3162391) (lf 3162391))) (node (node (lf 118759605059720) (lf 125354795368488) (lf 118759605059720) (lf 118759605059720)) (node (lf 1026937276495052932) (lf 8855392018564662329398) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 134700509429786) (lf 16040911015) (lf 16040911015)) (lf 3342673)) (node (node (lf 2751766533) (lf 1117009266290393172) (lf 2751766533) (lf 2751766533)) (node (lf 14430150867) (lf 1035951072483262560) (lf 14430150867) (lf 14430150867)) (node (lf 1144046262788374758) (lf 7453250292487068925960) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3539321)))) (node (node (node (node (lf 286731) (lf 117658214260822) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 100067101294632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307415701) (lf 125358553464916) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057660081) (lf 828753600296828940) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1155211) (lf 1572875) (lf 1155211) (lf 1155211)) (node (lf 106114751783085) (lf 981884785868357686) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610379350171) (lf 8412679184486756958292) (lf 122610379350171) (lf 122610379350171)) (node (lf 14093884494345342271550) (lf 7969741127546529169444) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10403111059) (lf 1144030862041055243) (lf 10403111059) (lf 10403111059)) (node (lf 140200686117047) (lf 1035951071141085280) (lf 140200686117047) (lf 140200686117047)) (node (lf 6913040483) (lf 1103473177297993736) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 8191327255104513048646) (lf 3309863) (lf 3309863))) (node (node (lf 120956816408724) (lf 1008906382558887990) (lf 120956816408724) (lf 120956816408724)) (node (lf 128656485138570) (lf 9150639002936354357302) (lf 128656485138570) (lf 128656485138570)) (node (lf 1630363545429098570) (lf 134702523777060) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3277151))) (node (node (node (lf 1335435) (lf 119855827861544) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 1572904) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151126) (lf 126458467762266) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023603) (lf 8191102047635353419796) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 1105996) (lf 385041) (lf 385041)) (node (lf 1466531) (lf 131954281644144) (lf 1466531) (lf 1466531)) (node (lf 15101304989) (lf 8855491114249139077204) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 855785095410728998) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670533) (lf 1117012562409111563) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953518256) (lf 1144050656337707128) (lf 12953518256) (lf 12953518256)) (node (lf 15772442787) (lf 134702523580428) (lf 15772442787) (lf 15772442787)) (lf 3359031)) (node (node (lf 12819095707) (lf 136352328024184) (lf 12819095707) (lf 12819095707)) (node (lf 6375989323) (lf 117660629778508) (lf 6375989323) (lf 6375989323)) (node (lf 15906726061) (lf 1103512761998884906) (lf 15906726061) (lf 15906726061)) (lf 3424615))) (node (node (node (lf 4630814725) (lf 119858310889483) (lf 4630814725) (lf 4630814725)) (node (lf 1062946280693907620) (lf 116553870311464) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9076798002144061571222) (lf 131956831289446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798679) (lf 1071957876451164182) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433735) (lf 15301959780) (lf 1433735) (lf 1433735)) (node (lf 105015642841239) (lf 119858310889548) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195735) (lf 9371999949413457674326) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260685) (lf 8781650069469870669862) (lf 3260685) (lf 3260685))) (node (node (lf 14563860629) (lf 1117024657037197323) (lf 14563860629) (lf 14563860629)) (node (lf 1613893) (lf 131953610063926) (lf 1613893) (lf 1613893)) (node (lf 61029808365639) (lf 1103500665894404116) (lf 61029808365639) (lf 61029808365639)) (lf 3342663)) (node (node (lf 11208532131) (lf 126454307012684) (lf 11208532131) (lf 11208532131)) (node (lf 16107839632) (lf 1144030866470584404) (lf 16107839632) (lf 16107839632)) (node (lf 110621361578709332567834670) (lf 7969660047360073564168) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3359091))) (node (node (node (lf 581639) (lf 954863185621057590) (lf 581639) (lf 581639)) (node (lf 11879702695) (lf 1144031961552699432) (lf 11879702695) (lf 11879702695)) (node (lf 16711885015) (lf 1144031961552699468) (lf 16711885015) (lf 16711885015)) (node (lf 25233924214) (lf 8191327230915257237530) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940557) (lf 125351037075467) (lf 14026940557) (lf 14026940557)) (node (lf 12819194011) (lf 1144030865128407124) (lf 12819194011) (lf 12819194011)) (node (lf 53332690018385) (lf 9150612004428334268512) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 972885284000301124) (lf 3293463) (lf 3293463))) (node (node (lf 1270064574955216906) (lf 12886311068) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 12027664488512300269574) (lf 8265105215404137693238) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870067985174806694) (lf 134702523695130) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473749)) (node (node (lf 125905692565667) (lf 1053959971018719318) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698602707) (lf 1117024661869101168) (lf 14698602707) (lf 14698602707)) (node (lf 1144045712696983726) (lf 936849886690279432) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 131951865233419) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 116559775957032) (lf 26940786663461) (lf 26940786663461)) (node (lf 9002984002601856041108) (lf 136353669906516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 974931) (lf 909828289194442764) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 117660629778439) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 1080963977670688822) (lf 132504104607917) (lf 132504104607917)) (node (lf 122610245066907) (lf 8265123246295321624660) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 7969786163542802956324) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 12819292319) (lf 1144037462198173792) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 1103489669972656136) (lf 7181492323) (lf 7181492323)) (lf 3195179)) (node (node (lf 1302559) (lf 1080963976596946998) (lf 1302559) (lf 1302559)) (node (lf 44535388921869) (lf 1572940) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 1103496268921569316) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408225))) (node (node (node (lf 1597603) (lf 139646432772103) (lf 1597603) (lf 1597603)) (node (lf 15771984035) (lf 123158187999272) (lf 15771984035) (lf 15771984035)) (node (lf 122610110881991) (lf 139652607492186) (lf 122610110881991) (lf 122610110881991)) (node (lf 1108019663920054450) (lf 999900282278887444) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647179) (lf 14362001415) (lf 647179) (lf 647179)) (node (lf 303125) (lf 14228488276) (lf 303125) (lf 303125)) (node (lf 53332690034775) (lf 9372062998708729348180) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795))) (node (node (lf 10256777031044682629126) (lf 1053965465221333003) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 1008911881861857334) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542244) (lf 1103500665357533196) (lf 195719848542244) (lf 195719848542244)) (lf 3309887)) (node (node (lf 14966841503) (lf 14362574934) (lf 14966841503) (lf 14966841503)) (node (lf 7449862223) (lf 126456722931788) (lf 7449862223) (lf 7449862223)) (node (lf 1080994218402152620) (lf 134703731900490) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3441003))) (node (node (node (lf 13221568645) (lf 128654404042763) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 136347495530536) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 136355146301546) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 8781650060673777647638) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 15704342539) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925158) (lf 128654404042828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025162911) (lf 8634085152666482901082) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211535) (lf 8191264189316566958122) (lf 3211535) (lf 3211535))) (node (node (lf 12416360585) (lf 11544002600) (lf 12416360585) (lf 12416360585)) (node (lf 11953940561512599404548) (lf 1080963973643862070) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13208400242012121219110) (lf 1103473178237517846) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3375437)) (node (node (lf 11476983971) (lf 139648446742604) (lf 11476983971) (lf 11476983971)) (node (lf 5839167571) (lf 1053959973434638422) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735787) (lf 7969732104954111623176) (lf 140203907735787) (lf 140203907735787)) (lf 3506547))) (node (node (node (lf 1630343) (lf 981884783385329718) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 1144034160575987752) (lf 12819226795) (lf 12819226795)) (node (lf 16711950553) (lf 1117012562409111628) (lf 16711950553) (lf 16711950553)) (node (lf 16711884985) (lf 936839987327189024) (lf 16711884985) (lf 16711884985))) (node (node (lf 936845489248239752) (lf 139647305891916) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12752076954) (lf 1035945573582946390) (lf 12752076954) (lf 12752076954)) (node (lf 1585320401457315920) (lf 9371999954911015813216) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244315) (lf 999907981276201030) (lf 3244315) (lf 3244315))) (node (node (lf 10537361555) (lf 117659288174678) (lf 10537361555) (lf 10537361555)) (node (lf 127008023044291) (lf 8855419040162426601526) (lf 127008023044291) (lf 127008023044291)) (node (lf 16712081637) (lf 134701180551200) (lf 16712081637) (lf 16712081637)) (lf 3490135)) (node (node (lf 1026915284114751620) (lf 1026943870812586080) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698569875) (lf 14362001484) (lf 14698569875) (lf 14698569875)) (node (lf 202317723713584) (lf 8191246156226359771144) (lf 202317723713584) (lf 202317723713584)) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 139648446742539) (lf 1204357) (lf 1204357)) (node (lf 1333091880732508196) (lf 125355869110312) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 52232775721031) (lf 125358687682646) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 1071957875780075532) (lf 679987) (lf 679987))) (node (node (lf 1207006482449645572) (lf 119859653468250) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1080961229026328720) (lf 12886310988) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 999920078253867162) (lf 8412724220483030745172) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140203706269886) (lf 999900283352629284) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 5704425477) (lf 1144031962157006934) (lf 5704425477) (lf 5704425477)) (node (lf 140200551833775) (lf 1053968768185483366) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 1103503963624030216) (lf 15504023779) (lf 15504023779)) (lf 3211569)) (node (node (lf 6375612447) (lf 12886179916) (lf 6375612447) (lf 6375612447)) (node (lf 1495239061920104460) (lf 15033958496) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411765419) (lf 134702523793446) (lf 131407411765419) (lf 131407411765419)) (lf 3375461))) (node (node (node (lf 1409359877) (lf 1409031) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 14362001448) (lf 130304007577771) (lf 130304007577771)) (node (lf 135804250415255) (lf 131956428636256) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 14630838362) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578662) (lf 15302230116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690001951) (lf 9371927891819419615318) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211529) (lf 8191237165519779430438) (lf 3211529) (lf 3211529))) (node (node (lf 14429642899) (lf 1144037459110920203) (lf 14429642899) (lf 14429642899)) (node (lf 14161584323) (lf 12214435894) (lf 14161584323) (lf 14161584323)) (node (lf 15369789605) (lf 1103472078591655956) (lf 15369789605) (lf 15369789605)) (lf 3195205)) (node (node (lf 1297089471455674384) (lf 15436316774) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 12396644407632502292496) (lf 139650862661708) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856929839) (lf 134706147819630) (lf 62129856929839) (lf 62129856929839)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 136350985707640) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1008922871206674472) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 139654620758136) (lf 66526963769429) (lf 66526963769429)) (node (lf 17114783959) (lf 828753601236353050) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214731785) (lf 16643981319) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 963886880033259604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140202699612319) (lf 8855473103149164445786) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 8191237171017337569328) (lf 3326223) (lf 3326223))) (node (node (lf 101165137297544) (lf 116558702215208) (lf 101165137297544) (lf 101165137297544)) (node (lf 125358554259650) (lf 8265096208204882935862) (lf 125358554259650) (lf 125358554259650)) (node (lf 15504007367) (lf 1103486372377247766) (lf 15504007367) (lf 15504007367)) (lf 3178833)) (node (node (lf 15235113123) (lf 1026937273742819412) (lf 15235113123) (lf 15235113123)) (node (lf 6107619411) (lf 1080983770222166106) (lf 6107619411) (lf 6107619411)) (node (lf 140203773485287) (lf 7674593206973476683784) (lf 140203773485287) (lf 140203773485287)) (lf 3424633))) (node (node (node (lf 9740061023700435124228) (lf 1053942375476805639) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040583343) (lf 1144037459110920232) (lf 16040583343) (lf 16040583343)) (node (lf 52232909840411) (lf 1080989262411497548) (lf 52232909840411) (lf 52232909840411)) (node (lf 1941725) (lf 909820588183601184) (lf 1941725) (lf 1941725))) (node (node (lf 3422724115) (lf 1008922874092453972) (lf 3422724115) (lf 3422724115)) (node (lf 69823216672815) (lf 1008926174841929818) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025212113) (lf 9372026982006338224234) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 999913478834339920) (lf 3211553) (lf 3211553))) (node (node (lf 14698143899) (lf 131952939335792) (lf 14698143899) (lf 14698143899)) (node (lf 1035945575395639430) (lf 8634085132875273601078) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16644882660) (lf 16443179040) (lf 16644882660) (lf 16644882660)) (lf 3359067)) (node (node (lf 30239321546787) (lf 1117018062383415396) (lf 30239321546787) (lf 30239321546787)) (node (lf 46734814781461) (lf 15435874380) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194349) (lf 8781650052977196253192) (lf 16175194349) (lf 16175194349)) (lf 10470088744))))))
set_option maxRecDepth 524288 in
private def p33611 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b47d34fc5820601ac7e2504789623dfa81dc1992075076e32c81da9ec3024c7b04f5f81263d7a055c08f0155029e04780a6841b01d4106438f812a0e3a108c0750421083e03a820e842701d41094239812608e220ac63d08290dee03b837a829301cc0a440a5811e0292054c08f0151152e31d854a883718f420d44178c7a105a209c63d0825106631e84188cf318e433c41178122045a0c1c09103050df603b837ca08b0d0c7a2504380aa020a820c0f31fa5085603a8214a07f09fc0694fcb83323f2a81ec52306993fbe7f7807aa077022407e816ca07314b401c4fcb81c23fbc7e5471f81c23f2a38bc71f0e2d3fa60d1806d057a3fa21bfc07706fd40de27384e9206b0fbc25150338b5e09423c8c5d70d3d1cde3c88736a06312f457846f38fd21bca817c0fb026940b601a8366a057042401c50298c0e0a7a813c1e91e5540560e7827d00ea4052812c1cf03f1408e09e8118a04309e42f746db89da070205fc6db017d407e236850aa03b03d40694ff584e63fd280dc5f3078140660778194a02f0e0c52050158ace083a809c0d301da0652808c7450d791a96034808d0d4a400a807c7d10f593f8e7f181c09f4f09847d3500d8e8e1d4e3f58752a017024c13680d2872302541c850098532034a803c069200d3f3605f8fcd026d401e03e800906dd40167eb81c0a0070e94034833706e1400603483708dbf1b7c05f4fff80d204da7fec57103f13cde2798f369ff71b043b146d58daa02fa3e8c7ed0fa218827fcc61105413f560348219008201ea7dac6c10e411bbe06f821b04b61bba387c4f307891bbe03486ef0f221c3c1028013000e3ed2377c0690d8a1bbc7ea47358f821cd27dcc0bf1f7207027e0c019017e3f0435347198f221c623a0c7d90e813fde0e882509feb181c1504ff380b609047f8c1d103e51b5e36b80be9f8702fc7e1816c9e6f02fc1e28f370da93fbe7eb81ba9f8f073c7e34fed80d2035c04c807d1fd71b043664fe9820604d27f3c3df096e12127d0c0751f413f961ec8402844b022c1124fe38dd61c027f0c7670e721b4a368c7190f221b427efc0ed048a0a727d2c0bf1f4a01f235bc6b70ee13e861378fa09fbb1fcc3c0c7ed0f011e6627c87990ce11f7e3f087de8dbb1b7405f4fdb8eee1e743fc476b8fda1daa7ecc64b097a1a2a3f7c7f10fde3e42371c6e30fd61afa38ac7e90e291c2e3ec870a9faf1c04360c7d90d813f2e036821b007e01ea365c7eb0d953eae790879e8e9f14dc3a6c6211f561e7a384c7eb0e2d1ac60cc86af817e026c36a87e90d911a963a780bf0d621b7a03fc7090e1e1a9435786bd0e9a01fa36cc6d9017d01fe7e5807e8e931f643a44fd580f6001409a4fd380aa3cf2145c28b017d1c7e3f5871e9fa302540694fcf9f9a02fa356c6ad017d1bae3ec86ea9f9b1bac3ec86d88d5b1ab436d428b8dba0a2c391c6af0e453f2e00483708dcf1fa43734fc9817e3e967d286bc9f8f09ec03a82c504191be63e086f88ddb07a466046ad8d5a1bb409a4fb19f621c227e2c1a102691bd63f586f48e8b1fa43a24fc38dea3f063f586d69f7f1bf40de4fbd81ca3eee0dd80bf1f733e9437e4fb7818a0a72386c6ed0f821c327dac13500f63ece3738fb18fd21af27d7c6ff1f5b1fac3714fab8fe21f3a1c9c09507253ea63f987b58fda1ed20fdc14d065d07d60fa802103f53e9e0e682048e3b0a1c05f871d1f4b1fa436a4fa380ea09ec7d0c1cf04191f263fb85f70d6b1ad43e44f9f8c823e343444f9d897213da7cdc023006e07ca797c0571e5d3c8e3208f229f33190433746bb8fde1aec3ed866e9f2f176c34d47338cce0b840a282ab05b11ae635c873283b718f4233867883b307640ed86368d6f1adc3f24f8d9f1a1fba7cac14505b53e4e321866c9f2319043454f8f8fba1c9e3f687269f1b1aec3ed86709f17196c31c82e30cf13e2632086709f0f075401c4f858eda10127c1c1d100b607da7c0c64d0d151cbe3f8872e9eff04ac0c74f7d8c7a0f9c23484b1025610527bdc7ef0fe21c927bcc3d908093dde1528203057d1f4e3e986208edb1f843b64f758caa1a6a7b9c6770a153dc63b4877f8fe21dfa7b7c77f0fe21f6a359c6b30e620b027b6c4851ed718843c187e10fa51dce3f887729ed30bd417b82af04711ca63f087289ecf0cb47b2c29b0526034a7b1c5ff0d013d860ef827904713d7e13a823887cb0f641f2835500321cf43f486a29ebb1a1c7adc5f50f871fbc3f887c29eb319b427b87998fbe1f843cc4f5787ae100a7aac01f006a0d827a9c1d303a20be27a8c09303a209dc11c4f4f861a0bd27a6c34307193d2e0da844709c90de603b837b0cc60de27a4c74b1e8f1f04376455f86f6157c2b4863683ab074c0ea86369e8b01dc1bc4f438caa19642714f41874a0f0a3c4c7e90f113cfe31c86550cf1020e03880f101053cf603880829e770efc79cc7451e6f1fa43af445384e617b21c6c09507191136229862d08993cd627f86809e67025419e838c9e6301dc19d837a9e5f01c407980829e5b0e0c2c94f2b8cde14dc794c7dd0f431fb43d04f2787061222792c6410ade16e4791c66f0d121f6c790c7f10fdd3c7e316862705ca11dc33c4117822e060a78ec6470ce13c6e1f583ed007108560eb827504293c6625b83df09053c5e5cd845d173d3c565a1845d168d) (ReplayFast.packedGroup 6 0xf41cb809aa36b11fc1c246d181321b4411251b38df21b3c04d51b19e8e1b0c03e51af8b1608a282fc04d20bd46b6049827701a51b8e200807d0dc6048284ed09d00f946ae01f807c9f9b01ac7e651a98a8e07e28d3c0630071469629491a38cca18da38bc259050e1c5c11251a184b20724114428d8be60a328cfc1ad021e05228cec43706f93f3e0cd8fcf0271466e2c8919985fa088c17951978f0e1fe43c287b30b7a163c8cac6150d0d464e124919181da029a8c7c3070b9b0aa417944c7898e1734343518ba3160cba8c6c3bb1eb9457e256915ea317424428551898b823d728c3d17d05fa0caa8c2c50f0a6d460e1eb8459080946062ab87930f3d45f61eb917c8e9f143c3a7517f8f361fe28bec4591fb210148bdc76d0fe945e623b9177895e14128bac4ad0d0145ce2568412a2e30fbc24f516f8b7a1a228b6c4af20c945ae13b8322a2d30fa420951678b561a028b2c0ef07a1458e1738678a2c30d0c1bd515f8a1614141979091065545762da8680a2b714d48acc79d0f6d0da62d7868086bf0d7c0118368a2af017419e8360a2ab1d6c1d05153897213e28a8c4a907d210528a7c76b0f4214d430d8402a29b0f5c3b58402a2970fa420c51498c761a028a3c17b032545160a2866708a9450e33382d8a26744cc89c514187ce105a89fc3e7082944f6333814505b144ee11982f8a27316f42c951378a42168289ac6290d0144ce3d58756a2631e5c27b512f8972121a896c7e50ce13e167c28782a2571f7433851298956449e0bd849ea24b185c33851238a4a148c01c512187d2127288fc08d0116164a804c291201144763118680a237177488cc0d3222f0f2428351158bba034a889c12b0829444614b832ca21f08cc2d1510d82b6063a885c23305e544263ad8784a20f0a5c309510584f2440e0e88238a203023404390f6a1ff023404590e8a1fb0c3434d82f304f217a287dc5950cda43e63ef87b6a1ef0eec1cf50f58d2a0bd2879cfe721e31e0c877c7df0ce143b6186869aa1d70f2406950e98a221652873c3d90911439600f81f2a1c70cec7a2500fa01e155a83fc1bb20fe0262870c0ef21bf017405250dd80be07e2728c1a1034a068c72850db8d961d1a86cc371202201ea86bc04500d6036404c87d30dce1b2286ac63b03f1434e29385a08e6f1b7439b8302a1a312bc0ca50cf80860dc4866d01100f9432e02880a4a1930fbc24e50c7892e045a862c0c720c2149c2f550c38cbe1a6a860c09920fe06f285fc0f1217b015c79e50bb833a3fba85cc149087605a285bc33b088e3d127ffc261039a3ffa838c0dd009241c283ec5ad20f942d62818680a07314bc81c50b38c7a1a027f4c08f03253f0e2588680868f0d1c1a286368e1b022c1318fc2840b0af47f4870d040942c67f68360a15f1ebc856c783090542ae25b81bc9fab1bd40b64fb1838e3f547d882049ff303d47fc50a987521b52853c0730366034a852c65f09aa1a72851c03d21430e6c84fc07d1fd73fac04d509d8d8e1d9c1e2509b8b56175c2d2502984e640a2307c60f0d014266191909785520be284ac5b304a5424e18580d2a12309c40db901ca11f06dc81f508d8bda17ac845c5270b4d422627a83bea10f0ccc1b75085820e0522841c1b300e640fa840c1bd013641fe36586fea0fb14842d3507b8dca1b3283cc5ab0b4d41de34b9060a0eb03940228ffea0e717c42be50718736026a837c4f5037941b63058680a0d703bc0c580a4a0d30cec1b05067806e0d8a832c6390d01418e02880eb1e79418613f85eca0bf1004090505d9ea607ca82dc33306e1416632f8698a0af1d7c1df50558d2e09fc191505383161a02828c7770c41413e37a903aa09b1dfc241504b8206066436486f302d9412604c86b10d9940be19d8362a03703bc053500186760d927ffc0990da208a27f6c341067e18da7d9c05b0496029a3f8c1a50da91fb603d87eb9f663f123f4c65f09aa1a62358c6c100f50b763cd84f685ab0b5431782dc8d5f021c35743e581b21ac21f1c3e307c9157e03b855e8fc303a480d46a5875a1a9203fc06f00fd1f6607183be8e1f0ea438747d7810e3fb23eacf1717511f4e0cd902e8f9701dc80e47c183363ffa377c19b0ddd1ef61d390008f73017c0f9407b80d201ea03ec06900f905b6044816c840b01b4102409f810e027a0b8c08902e10dce037837286e301bc1b84099810e02621c3c08d070d0dbe037836e86eb01bc1ba416f811205ba103c06d040d04de0358136827301ac09c413580d604d21c2c08d0709026e043809a813b021c04e439d87760e72114c08b04510e260468388844f022c11347af8fc21f4a3d1c7e10f5d1dd63f087748e631f84398479d8fc21e8a3acc7ed0eb11aa63ec86a88ef71f643bd47078fb21c1a372c7d90dc91b563f486d48d471fa435147518fd21ef239dc7e90ea11cb639d872c8e271cec389479b8f3a1e6a3c3c79d0f0d1dde3ce87768ee31e743b8475d8f3a1d723d9c7cb0f711ec63e587b08eb71f2c3ad47a58f961e92355c7f10d551eae3f887b28f271fc43d547398e721e4a3b3c7390ecd1d0e39c87428f1f1f043c7477d8f821df2381c7c10e051a9e3f586a68e7f1fac39f46218fae18823e7c7d50c411aae3e7862080331aac00c46a98d520062353c6a700311a8e35180189fdf037c0348fee9f4f)) (q (ReplayFast.packedGroup 6 0x23ee48988fb08ba23e2489c45f08b6244a949d2930cdd4b4606785ff0bd54b3e7c68686a103011484052cd8932060a965c45508f14b2627683cca58f066c0728fcc8e3307cc2a546dd844a1c6436e507f81b241fa962c0cf01860a7a961c50107991ade33983d90d6d4b061fc8636a57f06a42148136a57b3ccc95dd15106c11dde322842d0eee44b295cc0d901354ade33382dea56b46e448d52b3896244fa958c6e50ded392602280d91c914abe2a28582a55b0af437752ab8fc619ca954c3d50c6d4a9e2e08554a54b01dc03986310c561152951c635254318bc22a529f8c8a19c235bc6b708053ec610c8fb0a53b1fbc7cc529b8b661a0294cc5df0d354a5e31e863b06c94a5633692938d561f6a948c74b0e923d1c36c800d026d4a3e318862b08a14a362c185810a3e152a1f2c08907c93a8e7518219043a3b1c3088eac9d473a3c751821b0c223a5a945c5430d014a261768636a50f190434340178056005a8c3c337070943662548680a0f700ac00d854306c5392604d907b0241005e2d5838e800f005c00390d8922f22341738e4908ea461c48b857711b223141dd88aea30f461c46c920310814a162878534a4070a5c19751879c9221bc462811b0cea01dc03a88b3119611bc45c91830ede1e94839882503d214dc28685110ade23548c385df11cd3bfe4358203104921be039807102bd20a643788289def436c04d4e499c923bfc173888c9c933bdc03a8071003600a46fe8ecb104a08647818ea505ca39240fc4ef780ee01d4039888d1f16480c1738eff1d7619e477b8e4d0cae108c41650cf854a4a127dac333219d245e48b888c9c9315cc7244ded842e08646f642899f6a0a22898c0cd00ee01cc274913109cd4a1628791850ca21d32940c07700e60f9c228486f9206080c437522d8e7e0d5248bc2e7122d37be03b807300e237f46e884231bed245e6f78eff00e601dc22680751e063bdc7268ebb084619e432b865b105b245c4388203105944c61f784509dff033433c91ef0caa13a26f7c46f0cee37bc066807509d23aec6f79131019a13a433b80771dfe48b477b85531e0d44c633b8def019a11bc27480c31dfe0f4c2ba88d09de71a2c16ec2dd0ff13b66255817b031d3b46186832c9d2712ac3404e6b843608647494e4990d6080c4684def8caa115c23a846f0cee4a0406684e50c72030c942913107a620940388def00ee3bcc0398e49019e030c033802b0036086c10c8ed91d360a7c11d8245048e3b4470c868104c200f406b848d091e0d8477d8e6b1dda0eb41cc81a10d5d44c694286550aea15dc412807500e622e445988c511a2232c32783d70406143c43582db05461f448985285818601d40388eb71bb20f4c30885771d524a14745821d10494a1600d802903f14a0e2bb81f8a5031a6477f922d818648b293fc07500e60c3c16a527d89260e32803c6c30e96401a103c667068d01fe03f8206a4f718c431a81e0a4f30aa417a5277877e1ac63588762a4eb008c0158031006e3c6c20b52738e821d5237dc0c70d2e17ba368c6610d35004e37d816d000a004c36846fb8df61be438c86cf044a001c04c46d184b21b42938c34b0c6d49be24c8f4ca4db18dc2cdc59b06960e3a935c46523ed49a63d98784a4cf0b8419552658fba1e8429a52638bb6498632e8698a4bf0f9c92ec6670c6d496e1f583628c3b187415c52598a2214d292bc4af0a0d4956330830f0d391cae39587a50a6e185430e866f1f1f3e3c15c472b8e561f8c15c86190cdd494625c92510c36185c929c58f1f521a1a928c4b9232e492229cc61b07fe14e2927c67f0322063c02c80a6a49b1d743d3524b8cce112a8adc51122b6163a924c4b90905491e288879f0f56163a922c5bb0a2e163a816c01f2059490e2399150a4830174055508b812a024c845523f850217da91ecea71d6a162c75e523b83c614da91cc79d0f8d48de23a8678a46b023c048818ca4671dcc2174f978cba3e5a918c3971dd9403e3288203201d48be04a809109561282916c60507a548ae1a892298c42489e3b88402a44b0e0c78c45a98b4e16a42d585eca44716e43445213894e484a910c5b90d35487e047801d012600bc0fc8252a43b023c0498251049a16d48ff5205811e024c14b9204a43719fc12852198c8e19ba90bc4ad08ca44fa90ac5110a6d484e04a809109a21282908c3830b1d483e1c18482a41b025404884a92411482e1c18594a4130fa425152078cfe06422aec55d0c6d435686a8252a40b16cc128520385ce47ba900c25323ff007401781f8a3fb0b0435cc6b90cdd47e632391f88d671acc3fa51fb8d720b028fcc2c10ce21ae635c87e6a3ef135428251f58972121281ac095012240d28f9c08f012247c62578190a3df196433c51ed8f5e1fd28f5c5d70c2547a632c846f0cf1479e13a81d7041d479613791dca3c7017405351e183ba077c31b51df8c6e077c17c46dd8116096436e51dd839e083a8edc33f07ce0d821e8c0f507a1476604683af0da9475e02c91d581da08f405351d38c921a228e8c26d04720a7c2d585a08fdf1fbc3ed51cf8a223caa8e6c3d90909472e29d91c99e5219ba8dcc0732371471e1f79126a38b144429c51c3a35a034c04882f8a38343e42c851bf8bee46f635a87e2a3770cdc1d690cda19a0dba7eecfdd090946e603b844ca36f) (ReplayFast.packedGroup 6 0xbf40b582f4a6c71f142fa53618c921704343535f8a224c429aec1e923094d6e2de85cb189d4d6610182c2a6af0b9c1954e33856e38ca9aac4b9097a322a9a9c45d18114d461ec92489edf0f6492486411edd4d3e01c82b1269b0fcc31b534b87b2439c7b88402a693172c791534785fa4a729a2c5cb259d4d0e8a787dca68333d425c8ce4a67f12e494e533d85d2057a99dc02303f13dbe7b7866ea6731dfc8735337a5fe059a99ac29504a94c9e99385968fdf1fbc33845978a2e172c2cb53338b7a4b3a998c1d10a9531366268c54a25b1dc4322912ca65f127c3138680a65b16f47cf4f8d9f1a3f62995d1390b7a1ecc3fb86889c7307c42a54e339c6638e43428e36a6531f7c7cc53278f5e1eda992c5c123a54c8e88e869c9f9f01ac7e7532185c20b5298fc45f13894c5622f8c48a56b115c22f845925694bb63208f2aa5d311645cd52e38d3e1a7432e807ea5bb195434e52db821204c2969c45f08b2309a6e6cdcd09de13d46c44dcd9b0e13cc6e652cd88f24a9e1748dbaa4ef038c93b401384ba004a860c0d9218142e60da90b88e1b068c386526581c64bb292fc0df25b949460728098a103036484050d58cf6435291bc649254d401e0719006851b03a4146522181be06f2102c267040941d612c90748fc30eac3f046a581c61a9281fc08f207d471e2d792d2a26f011c04d51278b7a4942863c63d24bd428e0228098a0d70374851422584c60892387c0e70e1d1f5e01e87d6a0ab12ac9904f6189524ba276bc3a525c53b560d892da9d2306c49664e7f808a4ae2706c2e7246d37ae0db90549bcf12ac8e347d380d61f4a46dc5ad226d15862b0926490b30b9c8f448218362431a400c05920d516762ce8f608d633a5498f45938b261ac42d585af10b11ac62c988db0d622004043808d0b6616c441081f51c1920862d885b3104123361c8838f07d20cf420c48019bd619fc40088278722205e1c78349224d20062c98800800f154c00346b18b2637ac40b922110b22334077867f0a0e03ac07680c7244216c4358867f2642209c41e8851109e0cb418684b910c51ac60568003011a022c055802100b608e476b8e911bce3b5473f93150d621c3a466c8cd2442216405380590152478c33f8089011a16c4429932121fe213c3dd87870912439c1ea841910954c860bd84a0902f164c6f5932107220e3c01188171d2a4c6c05548178b66028440b5321a4424c7e053931d80460e3a98dc67f263305ec98bc49f0c6a0be2410c821262b07a442952218b66236a74ac0c7047200dc1c74deb8b2612d44134dd584f2034a496c92d1baa086c74a492d842e08646f54907886e438a413c8cd104e200640b85b31001209e413867f01120234043890710b216c442990ff0f761d743c383a1090e0d3c1a8884f1296212a483c8270cfe022404680870b6a16cc4a190ff0f761d743c383a1090e0d3c1a8892d120e252e1f488d782561062466c94b0b66215a45ac3bb09ed210e31782f290670a0419648119022214c2d688568b27164c46b85af108520462da85af1281164e413867f011202340438593108616d441987b70f761f7c3ae878722020e841cf834f0772204498b8351119a24fc47e88b508260f541f48489124522d622b88b51f1224ea408c593108616d44088833811a022c87f9139128d204625a88270b26210c2da8089011a021c3db87bb0f661e743ae87870fee44041d0839f090e0ee440885bd11d1204640889350a224c444194811896a19fc4748687250e192c40888b50a15204648e84cf125d164e413808d011620442da883d061a4c5498d87e50f764c649108592a63712d4044808d0eba1e1c880848710a2134442753198c7e1954337885ca62b0234045869f0d3a16e431f86550b26217448ac7b710631f7c3374811904e0224046808701164c542ca87b70f761e743ae878722020e841cf83b910624c5c46688111142122418683df0d3a197c48a53179026495c49a48118cfe0d444668811124623f4974c17b25d1233633f85069063022404684b5090e2334988883309a220c298ac089011a022c30d85170a22234c451865d061a1a6c34e85b90b261eec3ae878722021224466d315126922d64638471119a0d4445a4827904e16d44234827904e23ba98ac4d11249209e42385af11e243fc28887b70f3a4c44413531385520b5a988c1e90a6d4c3e32290f11e3143b632e90eca61b0c3c368530b84de084a388c7a10e214c26019801f03f14c1e0e78210a60b0e3483e53038bfa46f433953018c6a0b6a85dc03f21750dce1998372a5ff42140b452fd81de02a203fc2790b3e17a2003c00700fd4bee0db869709cd4be626d9170a5ef017c09851c586a2471297ac4ad082933f632786450c9633f2979c7830f0e1e743fc85370c2a1a2a978cc4d18a616ec62c4c4d8b8216f462652ef81e20a82824c03d209140fe03880eb207d4bb627a83c4a19703ac86552eb92e625e41a8897483ef151c0e881f6a5d30fa424f46af81ba0eac35752e78c6e3fb4972c52b00714b3e32092cea5c70cd41ca8384a5c315941bd52df8b3e0e3a7afc1d71ebd412606b9048a5bb06847f18fc4a5b7126427352d992ae07a44bc52d7895e4a6a96ac1b306454b4e119824ea303143c8c285c12301499631586250c620764137820e9227190c28792650cdd))) (q (q (ReplayFast.packedGroup 6 0x16cc98d91190b6625d288cc491223219fc9da8e95061a19ec94485b31562498c2d993c1153e4ea455553c18b6216cc5544e95802e16cc04a869f272e177474a80d2a513195496e8699071e166c1a49289093d4efe11190e8a7030c349cb5119892216cc98d911912f94ca623b8504a63b088c8c75119892216cc98d93bf27824f0c4c184910b6644642ba8980a23312442d9867b002e19fc994896f263a25b432682a506a214449ce93b922321e7c3d386ab0ee20f541eb840912ee115c9c05119892216cc2d89118a7730d4428882b7277247141fe874ca78712442d9931b12e54f0624885b3263616c44bc53bf8b6216cc1c093c1278625ec9df898285af0aa48c783070cb60b8c7af82d6a78b07a451353c38b6625ca9e0c5b10b6625e29dfd3590f6e1e7488c531d8cca02549b5918f09364c748f0939f00714eee25e8686a63719fc950931aa76b05fc18e849f0c5a1a729d8c7930fb54ebe28786431e554eb615286510d554c8e24d8636922709e417948278caa1a62248c49112264c8c4b784ab104d4e9e2dc858e9da7190c33749139da64c64248891312e94d2602d80aa92273b4c98c849112fa12447699319122615c42bb89810c761a0424982f705fa260c9a4897a922712447699319273a244c4b989791302260c832896f0926463c9d382f712da1fcc17e864d0d12172c2ba897a92274c644b9897913064bac320891312f64e9c3ee867108ae116c9d78976a74f1e8488c531989564c62938c34924e1330622d845f19811c6601b80230e314d6628b85cb0b1d4a86358928382f60642769c4911da64cbc4ba4ed389223b4c1118381265e25f4997897921d21edc3ce897322334b648e250fb8c4e127a7fec3d508093b4e98e838f006e1c661a5833d0e3126961b0854a8b13016c0524491812a4cbc248858920ca124c17c82af134a0e3c015802320124a0c12749a5818a0e3c01180a52506094a2c4c589265e269499189a0934b162499784911ffa26822c4d32f0b124c8c4d289aa93ab0a0412749a589224cbc7698589272e0c744ea9323274a498c1c089af134a26a44c2845f0a2e190c15286710fba1ed43e8858f07ae16e482c89a29407117c4c749d5812a129c1c7802b223116262c4932f09223ff44d545898b124cbc2488ffd274e4e744d889af133e26949d186230c76269c28883511406115c22d844b1345210e92592a108960c8c4214589a65e12447fe89ab09224cbc7fe84ed21f63b4c9d3939d136226bc4ac864108be19c43ed8f210e5e27544c282e9054a16244d192a106460bcc31784550ae204cc9ac89a89da7031c148838f04a2008c05245899e4219041eb84bd0d564a1c2c48ed29ffb0a5c1278251071e016c01b80a5018e03bc8838ffd0bdd4e9e31a849b05f127564d7864105520be4179849b05fa3f6434489a30b9627544d45373a6e61fd287dd32f134a4cbc4d5932f135e4cbc22f89a71362267c2888351140714d47948f8893ab19940a2845489234cbc4ea863b274612449d39323134226ac4d7926304460e0487d449193aa18ec997857714061a0424889e30aee279c2b8863b04460e044d08297071e0d2c19682eb0c6e18fc33787dd0f6a165428b89e09407280c62b89d5140618ec9d1932f0d0215c42498a0b13f62804320845f13560a5c9b58995054a3e244b4832d0fb6080c17e872f057d280e4ea863b2746088c99783810d0212442b893b1052e0e3c1a5832d05fa0bac31b863f276a1f743f9866f141a4eb450153b58f6a165428b89bea76326bc11183810ae243ee4d485170c8643ec4d253ad8b961a229d1c4a70d014ca61fb8181093d2756111932f07024ed44ea93290aea304c87487b713c2257c3ce935ca6534cbc4ea93b52746278c9918223265e0e0487487b713d24ca44f349d5a76a4e8c991829704464cbc1c089d520ca124c9b58575138243a43db87bb0f661e743ae87f7275a275c4c489cf0c9a172c9d849d5a76a4e8c991829704464e74997838113aa27441a88a09141619044898a0127764ef633887dd0ed6102415b93b8a777115c22d93af13dd4ee633887dd0f421dac29c840293ab43a43db87bb0f3a1d749d687df13aa3e644eb53b785c20ca29dad32f13794c8e18693230d3a124c9d9c62f1e9d4ec69d58688a75f0fbc9c053ad86a247141d081e3012e09529d5c2fd06594ea61a88912a74f18e432a92dd20ca1a64175849124d94e9618c86610d394e8e99789a104464cbc1c089ab134e267c87487b70f3a47140f4895888df11bc22553a186a23d5a9cfc2a923494e761a1838ea73718d417a532f895605ec9975399830642629cbc8430d394a869cb81af03664a8417c539785e60bdc31781ad08a94e56154831705e54e4e1ec9292a7230be49c7c2f3035e060a700c089010e234c8f385531c014e3632f8636a717198c2b7502b812a104c20a833d205532e625e8cb8a713117c62150fb88be43ea9c3c2a505714e161f88038a6ff0c649bf5383a6a212e43c387f90d0d4e06331844aa527145c3219292a6ff198435053278a2e1924993537d8ee21e9a9bdc65d0add4de699487f4a6ef117c61e537588be30fa9b9c7df1f114dc60d6810f03054dbe30f8404a6db0d3c2a54f719e323dc48c152e3861a4b8a9b5c30724f14da63ee866e9f0b4d441ec845f1f094d9e3ef8672a6cb) (ReplayFast.packedGroup 6 0x285456a83d9054a145c2dd900ea83f0eec5d3518d877630528b5cfe718de51bc64a50ef965603149274b2b85f245ac17a46bb86324fc21cfc8d721de51fc0bd84ab153a4daca1f93f7096a1aec58a8aed164e2b6c5978b2b15320eec58987f30ff21d643cd84f708b22bec0c883ef012e128c1c0839e962716f432686868d77235c877817b153a50fc9fb84b526d651fc35d8b1308be4634562941f0c8e19c43ed87e51e421e6ca1684f707762b72a0fca89283e2a6a8c6cb91164a2b5c1dd8f58962712d45748aef15962bac320918c8d7743bc0bd8a9d287e4fdc25a947f162e2c4458986410d7650b2a1fc30d287d52061918f68a8ff12aca0553f782f612ac9fb84a0a8fb16e434c5439828a50e2a21c1d1288551ee351873d06ad51e618687810f6a3c64998947915bd4e9e9d390c2a8f3430c30d93a6a8ef03f40b65475896a511632f9430a663120ca228488a1df4cc4877546582e63d9a877d47528ca2af45638abb08be0f6455a8a870c8e43bc3c18ac3153a51361c1944d1e4d51d646b8ab7157a2b1c55d947515923dbc1c18ac2a8eb0f6422f8a8915ba2b5c15286471ede12e487786710fea1f7434385870fa105b60b686f900314cc69988ab128e70b84a365471828a4ada998ca9d28ca235c9b5946702d6463c9988abca8db0c1c1955331a66216c4a365331a662031c1368279079a184ca36c45f0ce61f743f187810d6a51b45948add161651be1ec8f26a8db47d45828b07159e51ae1dd9420a6634cc411c9469804200dc1b05467a31e3d7c3309416a8cb235c55b5463828a4b4a8d1c63b0a3e468aa30c3831edd47d61ec91f4a8bf12e4552545d80e6057aa2dc4db1bcd47068e0866ea8b30abc1795457854a191c15f545399b20f6465154099fb23e045b9535381925022248c491281213a4248402581220094a2452d3a8a64b4c9a98c16a8ab4dfc1795453981a310422d8c1ca8a3024406480cb06465122a27c091005e4faa725ce4b1d7237c476d8e81255a3b9a5c5c6410c8e190c5c554418caa50c427280c928815136241944582d65112a25c5170b761642952c0cd09ce4a92945c26d01da0a7a46bc8d7096218ec945544985ea0bdc049937ea88b12d49d954338122024c17b542381da478a9f3cb091fce2bea9bfc2af056200e27f4c0911fd1252e0ca80eb02c1235e258894b1efa500c9f388d728464dfc2589433061a50dca1fc2f705ea024c317943ea86f05cc27253e791ae508c9bf9437061a2ac478b93e691af12c4a2288d6a86750cc20953b3a76650c2a23c30d0655511625894230c5a50c41f3937f0256500c20d943388ae2ac49f3cb310c8e2ab49f38aa507062a7a9bfc4b10c760aa418c866127fe0bcc0b9937f047250cc8f0537f86320aa4179943904f24dfca1b84e50876104aa21c26d047151060d89408a86f0f9ca1b543f861a3da417b943d84f21a6aa1dc6450c8e2dbaa1cc2a9063219849f682dea86f18d417a943583621392a19c6350c5a12c418c82f31ebe0b7c989815512f11676179859d0c6d3ebe0908faf037950c6186869ca847508c0bd8f61241a50247be84e8a83f16f41dd941ea85f0cf41c7542d8b7a4a1aa15c63b055e149431b54298706449aa11d4231591500e2589402a84f0eec619542587763152a11cabd281a2b0c55d8ab50706449c562519b8a2e172c8cd91d2a7bf3df49ef518d8b7a4632a10c5bd0be9507e16e9286a83b463c3328f5f282d506e0958194a83312f45e85417860e0b84989541582d63c9a418c8310f8d504e8df8f98a8230f9c2338412a81f17042fa540d8962502e2d89148a81303440db8f68964312e489393cd1641501e11193d68a3b465c24144c78b7a19347cc8f230fba1f8c3ed82ff06021ed435a8f212272163c2fb85f5098e147407486dca80b07540f953f18cb60aa41798f5f27e1500e23a8978a803046c0c753ff85520c6417a53fd84464fee154831905e54fe61d98fb4a7ef12ac9509318a5cf00e415792e6a7031dd43c152e3a5c64e025c8c6410c8e2e429fac491072125e6095841a892312444bc863d09521a042d98f6112f94fce0f881ef00714f7e22e8c2292f325e41c85031897240c265cc4b9197125e624889790aee11d49ef53f185ca4c4a9f7c1e9143925e64bc8390998b131425c8cc4a7db3d7c17953eb85f20bd413b8238a7d311a422553e78ce21f743c08aa7154a3c6455153e58552431a9ebc2fd05ed3a5631982f292f325e424884a90c7a1a042d98f61130125e69eb84910c7a12a434085b10b663d8474a864112f2144481389569d2b0fa4254849f02fe18f43408e950b663d844c153e39e5219b29f0d027141d4f7e25483e90826454419e806106c53a561868e94a7bb19043218c80a7b7198c31b53d7a7ae12447b0896ea7b30aa418a82f2a7af12449eac63d0b6643629e9c4a907d2018c02f8418a7a312e43c187f5225e4d969b28f908e3316c438c53cf8c720aa432d8636a6634cc411c535987be2b7a883c5b3220d2456320891526b10bee15482faa393472492c53cda6b23ea49e05227a44e1e9a9e5c3d7197911be1a4846ea7930d449a553c78312094a998c52526614f0e257899c86cb018c1b253c18b96192434353a9854a4a529ccd02714394c6e1a8914e892312441c8528996124d4458a511983064e6417b44918922)) (q (ReplayFast.packedGroup 6 0x52d2a20cf4f165d4f360f593cd283a2c22a1cc30d0cbe1674861541d82f650e49f553cd8e2e07ac58491df82f60bd431e83e91ec21c4434a91dea78b1174a4552898c8a191c5b6485f8e2e0f8c42f8b2908be4f1479451cd96160f6458ad3a91535217e1f18aee8e2f1c5c0f58b1503d652bc1f194ad165e2c9c28891cd0c6a18bc31982a91532217c58483d928ea1e0c944838315b5217e0f58b2710be2cbc0bd84ab2252128c25a8381279a2c8ca0e8f6905ee09e47af939d0add507617e8f810fe61d6456d819106a2025c1d051cd83d62c9c59791cd16120f6425c944102d647d43c187850f0e1ecc3fc919b164651d4a0e8a98a8eb0a9432687aea8834dac17a8a9905fa0a9432691ed1f0147360f5817b09560bd49f582fd239a50e60bd803709560fbc9b3c38f09454736a00948c9f5312ac0bd83e30c6a0aa43889129094640d426e9481018e52227b6c3f10a524f6a549c3f123492a467d48590944b0bbc16f43e3873e0f8c5868a2507c60e7c548943f02d605ec7b6936708be2c04549864721e64734a3a8af4a6cf519c54851cd88be43c45804f6d873e0f8c5724a9187c64efa512c3e30e2f07ac1cf8b1a87c7510432f945b07c61c5c51291cd287e50c40b584b528722c4457f8a910a220f6432382a51ed947361f18aa69ecf3f841df4a2587c62b8a38bd4bd07c75104a2d865f07c6289422f94c1297e50fca189439218602440b58173096a1c5c8e6884da6ce1e0a38bc5b9160a213454785111ece191c58390270ce21f743f194a90f6a1ad40f2949f0bea17dc0748716a97f117ca1c94bea983117c1868319297f2ab45528a85297714441ec93a8944b51041f181eb144a2ac2a5bc38307392896593851128b62c2432f943f286205ac25a91cd0f061e749888a24a8f305ac8e652ab8f4a4aaa878d0f123990f8ea20945b295e2a84a1f830d02d650e45458ae91096212457086470a2219bc8e48f2b0fba013c0f2947929760e0c1f14f299e5219caa59c4b50b721a8236ec2590db95106a598af32882519ca5994b7297a116c1eb8a912752144458854bd83d62c52a5bcae329675104a33943f02f652cca5b845f297a2be42888af107b22a349d4c647275152f622f943f02f605ac32290f3160a0f5c322851127522a3aa5dc7810f6a1f4424282a3096a0bcc34f94b9844616e42c854b7a9665104a33943f02f605ac0f58afb07ae52d6a5a8511164d52d69f394b1153152cea209467287e05ec0b594b289230b8424854b395be2ba42888ae115160f7c7f394b196e21e0aa57c1eb15d9510655394af154252b422f8aa3155a1914a2082b7295152be55094ad02f64ffc22f8aa3155a2a1432283d70a224ea2a56c1eb156152a63368f299e524852a20c45f0ce21f743b59183080a0f645e853ed86a2300a9c0c2230b2941361ef938109090b5e826879e83d70e7c0f58b0d03d60b5c58852a185fa52a2856c0bf0f1e132a16bc2d710b24a82248c2a927da4c4a16bc49103d64a84a208b1715fe2bcc16b8511098a0f7c5688a9107062dc485654a98c960f7c2628fdd0d155296355879f2429527627292dc8923124442c8de70c720fbc0bd865923be0aa4a2d84ab09ba40dc81a9481018e05ec2559489871e008ca4e52a183d62a9a7b5c4b129512dc615286530f5d2b4e0b5818e83d72a7442c8a9d05ae52241cf81eb163a2dc42488cb916020b9c19582fd0d161fcc3c08b1915ea3c641c18ad283d72a74a44839f0922138c95082d71ed612e4173832b065e0c2ca5281e903d60adc7418e3702524214726819b1fde41fc6f98e1d01e2029aa52c2e7097252927b5cb290a222bf456e8a9b07be0e0c15286531ed63c62a55cfab242952a6706862d294152960fa8e9ea54352242488a9d05ae2c2c8188b050a224a8458394a509622bc4547864b054a15d458193c10fe61f441ea94a0a94b2c2c81882e706560bf4a5287f30f422b3c5708a1b03d24712a53c459274152967ec8f8116d94a8695082fd26ad4a8658585bd20621a343fb86b505ce48fc1974491953a522431c839f02f612ac38886810c6a513c17c82f5061616dc9508491206d528e28787d0a32b46542c84b718c9619345b854a1825611d420a541989725062a4fc5110b2152760538190a3bf477c9f552a1895605ec95084a08e2305ec894935309d108863888220a937145c32885bb2933080c2ab5497829a063a9c0d381085d49a6934858ea92b00dc1fc5489a9122a729dfc39f15514826258817b24114d2e1c183511fca4d2c3b7816b0f664efc17c54939fda0d8aa44d43f02f65222a48c3511fca4df429d505da0ba0dec19d854aa2ab45543c2548f87ae48a2a46cb2f22fa2beaa45c64521e5522642c9440a90f16e425a8826a90b1e0c3c287df0f6619bc30a8590a90709e486184e50d3d51fe1f8938ca37b46f42fe53f7869e4a328c4c3f10c6d403e2de941296433eb43a34b1f8efe121256ac3bb1589235e25e9360873f0e7c54e82d7157a15dc2b988d702f650fc9fb84b5156a2b5456283bb159216f47ae864915812b56a128b29164a2a548078b1e91af15dc2b982d711ae2b54590830d1eea17a4596c27306591f363cd87cc964346245908abb0706449c5644b21965a2c1c1c18b20a31350945948b05164a2a5458f84b9201f19348c44ad595962b5c5448ad9159e) (q (ReplayFast.packedGroup 6 0x5aca00840490bf192c42f868694371d4c3b04a0f88ee142a42ac64b098a0f7c7ee8686902f0c740b982f48e2f2eb45e58b3317823c9c28894b08e230c6c2ee869a83d705b4a2784af03d650fc186832d02e60bcc1368239004200a48ea8195061a0bcc196826d0656407435dc15b0a1507ae0f58aad15424d2c54f41eb956207ac35d8b05151e2b845788acf0a220a94329858d87ae48aa263c4af22361a62248c3d926b10f8e1ec83df19250e7e18d943d05e507ae0b684af09a2205c82a416d82da07ac1cf8b0c83d70e7c0b68b1909223df41cf8a0f054607ac0b683e3163a131c42a8b0115ca12e41ec8a1a898f0e7c0f5816d10aa0e7c0b681eb07c6283c58e84911bce12d432086710c6a12ac0bd84a30fb63c8453b868a89230e7c2488a0f0c5e0a8c31a81eb02da1c442638a9109621c5c5808b1d15ea190465c867107be1f743ed87810f6a1f44790858d1e31131e0b6839f141e18d4248871103d618bc5488b1d1972131c58082a315ca2bd41eb8a1b8c8219c47b787dd0fb61ed43e88f210b1b16342c39194941f283c7be839f141e12447ed81eb02da286c22e8af494372c0457a864521e612dc1ef93cd1639283e507941d07c607ac0b6839f163a215458084b90c8243c45724a0f82da0e7c50781eb07c6131c58e8cb9160219043388ae515ea0f5c9444a0f873e05b40f584c707c605ec17a82fd163a19047c68af490ab117c57244c799821174647449182da4efa0f5c39f02da07ac58d416d82da2af21a9c51127524ccc23e84c682db124431a816d09620d4c38bc45722250d4e2488a0f02da0d4c50d82a90e2e2e445828b2910ae215454a84b90ce21f6c3f28f210f364a1c7c884f909ee0bfc18080e707563eea38bc491141e05b450d862f155a3df45484353941e07ac593416d941e1c5c0b6845f15d105b624882a90e2e283c1f18b91151a2c14594885710aa2ba454a83d909724ea433885130a2a1f743ed876b0f023c847f2840523ea3e441a9811d02d92a362488a0f0e2e0f8c31a9129096a05ec25584a305522e4459486710fb63c847c88a7785fa0bdc358819082db068c0b64a0f941e3df453b851107c62a3422f8aef0c822b7e8138a16951b0f8c5468a770a22124415482a3161e2bcc2888641204e4ea450b83d915c22b7c5674a8d941e3df42488a0f1bce12d4a2d8a77151a2c5622f8ab696233d941974a8d85522a34579c511153619049f04a8d82f612ac31a84a307020a8c3238671151a2bbc56f8adc951b1f743ed87b51e4243a4a038f9094330eac13280be941f29dc24882a90c5e0a8c31a8af30e222a445888a0f0a222c54320902714322a341ef8a890f5e0e0c3c18f1894334ea41ef8a18962b2bf41ef8b149623322c5854b0fa39a2bba57dc3d925292bce5798a770a2212441548aa5141e4d12579c4911f52286e31a817b0956128c0958a1a94ef29dc7be871694ef1c5c258851109220aa4151863503d652b43888a9915f62c2432983df0f5e1e0c53b93e6952350fca1b94308e2305eca1f8710943712c4466449189222c44972851126ca18f450d849115220f9ca1c93ef25da2c5a548d2e50a2212449b28a1b1fb64e648c7946704463d7ca0b863f0cca2bcc57f8b17161e13142e58a910d0d4e66288943b27314b9624894bc8a5314a4972536589222c44288871709224d943209398a6cb0f8c2488b16a3bf116c6634fdba83a477a591c17b05e92be6262928894371244553485f9fb610ba248cb230922117422f885f15f23df4574485f9646124422f851110be19048138a0f1efa285a507c45d1571217e591849108ba217c7be8ab88923286c5918491141e12e432086712512186c8138a20941f124450d8b2310be18f450783e7155a50e45944a0f955a2ca48798af88923286c591851126ca1904813944127723df450b83d92752283c1838667092151062888641204e4ee450c83df275251cc50753cda51219c29dcc5110c82409c508536590be3df442f84b114362c8c0959365031e06540b593b9278a2bf29dcc30d065a0bcc13691d5004208e29b2c511268a2acc9ff816b278a2a8a9a2caa307be4ea454252ab87b24a263ee87db0f023c849b28484a1e719147a7816b21e543c63f782fd05ea05ac87847ef8c821fba7bfc16b278929de0b58f7e943729dc7be8a1aa0634aac29b4a1b94ee50745828b2314ee217c320941d14352b7e33887dd0ed60d449dc840894ef2c8c56f91df14ee322e5828641143529de5918adf23be322c6738cbf0a2219148138a7699172c8c9e68adf23be519c944944095bf4f34591885f15be52048c78f5f282e19945828c8b20624d145815481960a322c2888ae1151e2bc4a04c3d727512b7e591885f02f60bd456f83e30e220bf41ea940915f24dce9b98fd8a81305ec9b586410a224ea49f053cda79a507455253cd96464f34320940923be51065828a1b8a22286aa04d3cd28122a92645c45d08be322aa04cb2302f60bd417e940915bf117422f8adea81319047c68aa29437409c50d5233a4661f6a9e6c85f23be2a92591c7171efa4f3423d81eb295a5024a33918f26d63d7c0b594170cca2cbc25c8b230f0e4f9a591c7f9164e4f045915409a79a07aca20948109720bd417e94090fea2c9c54c8afb0a220f7ca3a5441a95a4f340f59441290305ac57d847b07be) (ReplayFast.packedGroup 6 0x2fce2d7906497e3223401c4bef88f205825ebc4b918692f4633b8eec979f18ec57a4bbb81420642421c3f7093d0f4629085af0466168c5e783d102f612ac98b82f704fe1a5c0db909887a32f3c29085af0466168c2d380950c763d341c6802b067a0d242a58bf119120f442bb85710bae181c2ec82e9260e1a0412884b1014206240c5906305f20bdc317908f25aa115423c92d31db637c47408eb91cda3f2c71a43d1991218ec29085af0466168c2d3838d06920cf45f8854b005600dc5e780951086178c2ef8c6d18ee0834050825105024bbc1e88b9d0546078c1c085b9173e2eec5e885fb0f8a1c9c3c08487031a046c15c4bd187762e5a5ddcbbb169e292462782031bbe1f5c7084bbba83e2eea5e6d42717f1210e644863b0a4216bc11985a30b4e0e341a4833d17e200ac5eb8f4d179e02541c085b9191612c45f985730bc2158c5f0884308f22f440508a8f04a20bdc140816b179a439c3c286b50bee2fba5e8cbd101a60bdc0a1908f08a92fce2f69061018e2f4417b484389620ba45f08bf31972094413992ef08a60a842a680c501aa139c4214cb9896202840c482f905ee18bc847844b25a633147814c8b8c760da2644c63b161d2f5e29085af0466168c2d3863b071a0d245f88af517ad320e9bc928698cf1c5437e4bf1805608cc2d782a927f64e548d282f3062a41848e18607014209425ebc5af0a4208cc2d385a3071a0d240158f4d0cd6025431d8bf10c0e17643408251096202840c4818b20c6034c17c82f7036618bc8478bd697e316bc29082330b4e168c1c6833d179e19ac1748349004600ac7a6838118ce031c050825125de2fc42ef858098ef0bcc3498636890f05ac1768487096a4e5a5f8c0a104a20a0406a80c5018e19ac2dc863b151e17b4273868105ee1534258816b1086115c63b8c89190617dc5f84c898f8a1f1c3c087df224a1222641cf89259e12e43ee87e30f021ad487385f7194131de5f18f890fc61ad42fb8bde9087210c9698ef51dde3c0c9fc8df098cf2f3c29085af0466168c2d380950c7631b43408bd105f218bc6334c6d8bc6034c18e8b2e98cf19ac31d868109622f4417b827f211e4b5415082511e7a062c5ebd2cb02c12f460b9818901a609cc1284bcf8b5e2efc11985210b5e169c2d18ad7012a0e340158b3305ee05cc06985d90bc20a3c128818920ca16025dfc63b1d252e46335858096670c248494b2f82e60bda587c5af15eb12bc3404ad781420a541284a778b5e18ec7e1497987ea0e3a3b6cab708b62ae20efc1df02da12bc3b68635161e444a3b6c76d161e077c56b8979165e29da4bccb0f03be3df457a476d961e05b40ef89790ed92cbe31e816d095e485c1f38667025e524c2094b0f83be11cc0b64afb82f6128a53bc16d095e141453b84ea95af05b41f4817b27d600dc56b4af582da12bc0959047083606548cf894b23c52b7e3248cca95af12bc9b34a8f818e03141914979895e18f43408979151e18b48894a8f82da12bc34d86010a1525e64bc82ed208d25e618e831b02da12bc31e8681289e25e4285907b21d525e60b684af12f11db60b684af03be18f456b42938792470a0efcac30a2205b454e81df095e0a4c31a82a30c5218bc15486810eda2bd45478adf161e190457d8aba95bf0aa42888a8b0c8e2b7a3b6c16d095e0a4c3148ad686a70f641eb8cba8527144454e81df0eda0d4c1499473161e19045978abb29764f82597c6410a222b7a1a9ca9d0eda14440ef8b3328e60d4c59783d927522a1a1a9c51115c22bac4248a8b06a62c3a599c16d153a077c257830d05e6088c33987dd0f6a527c2dc869b0c462b5a3b6c17b0ed90a4e0b691f3102e0c34179832d052608e40148f64965f2c1c585932d0e2e0bf44194a719fca29c2138c27106452c2632391c895e70f641eb8bd08e2f16f48df8f8883bf05b425781df0c6a0a8c314862f05521c5c579868115622bd45768a8f164e144458483d9163248a4597864d15312c661a88c04951f12bc0bd84a3002e47cc257817b2252134c9278b1107922a3a57ac30d065a180c34d4af383be18a40b684af15ad2bc62578ae588da47da38bc16d095e41942db84770c521c5a556c4d522f12a36268912883bf077c5468aad164d2b6e18690a4955b05b40ef8a8d15222ab4584934b15b52b5e2db8680955b077c5468c169523133c6f34a8d82da12bc23590650b6e18e438bd06d0a1518863d0936283d712d428441df83d6077c5588a8d0e2e18846668c831a0233941eb8351098a100c3b4877f090a05ac3b6462182da12bc2888a910c424d2c584462198ee31b41f184c50c961884a398b58952333b49a58c88951f4434285471782da07ac0ef8ab1095e05ec38b4a8d83d6077c5588c931962319c288876d02d605ec64d83e307063c9c3c187850f6643a4111918f16e22da23b6c16d095e1c5e9f582f9031e064401091d520361aec19741df82da12bc83285b703be1c5c0b9817b09d645e238bd44f05ea4fac185802905ce2c420efc1df02d605ec38b8b0517962ca45eb83d9098a12143c1876d1fca0d4456b471783be05ec552871717824d2c5d7471783be05ac546871726962e5a38bc71725424fc238bc3df0e2d2a365e7934b177d077e0b684af20ca4fac17c90ef03be3c7c9e74a7782e64d4a310cb71054a1e0c31084850ee2))))) (q (q (q (ReplayFast.packedGroup 6 0x7bc9018251065a088c17e8fc7060e0bac177818d02ae046c091815b056a4b4c78f87e716a2238432682a500720ae429183f10e4a18dc7908663059a3e023f3c33f054a0ae439687e71f310ad61838b4103c60ad462f8571171619b43ee876b1f1e187c20282a516d50ad609e85b1052e0944183830b05fa088c25583d11682078c5b185710a8e0ad466c92fb0c0a2f5c7118dfd1e1a41ac7894cd9852e139c66c42b599ea2e0c15282b499b3292c66c84b91bfa3b2c670c21b1dc533666728ce116f2172c1018ecc96c719047c487dd0fb61dac79086890ae23e3c30f82a5080a2d8c2e58b64998b1dfc8974adf82da12ac5a0813d15be024c7f8801b00be06341779464968316c431d8b410d0132f619e803898f70e4c291833d0a952d062d8813d027e2d04195832f053612ac2d8816d0a422b7c2a5823705de181c8e8818d0e3201844d24c77804200dc4d24b418b6204f409f84ab02da0b845a0832d0c0e2fa61f188da801b09ac34284f909ee067407381bb0e021bf438186eb17d201ac09b800d0da92fa672990071ba12db607d8136968305b42558adf0b6214842a58571027a18ec17782eb031a01840a6815b134a417438c8fed11b619a497d844c95bf14842d885a707c71c641c6413f852e095209ec13d027e480c1979423228504fe2d88b41027a18ec3408189197a0bf425884ab15ea0c9409f852107a2152c774834f0c2616e45f48f23158d04fe09e85b10c761a040c48b41197a12c457a808f02da0284051813f18ee0d82166d341056a12e434485cb19c10ad6a298c7b19e633641c19326827f04f431d85b10d0206245a08cbd064a2bd40b6824f05d6028411780a30ae2062c25884ab20c6023c2a586310a1a148c09f847902aa0464849413f82da4dac192830904260bf40b0813300e600e409f92d3198a420c88383b9056a317c5c5866d0fb61f94397879b188613dc72e8e24856b4b4c5b68c4115be305c52582cd07c63a8c3f987d1056a373a5b6d29d17163e2464b87db1c4a0ad487886ab07b20f5c5b64e259c7638b47128e311b9e013c0cf82171fdd33166628e269cbb0ad435582c116ea0f7c5bd4cc59bae3a5c7478e711f96397265ec5b105ea0cb4319829701da478c2a54b41827a16c431d868103122bd4047805b1fe63d4c17c82f703e602841e88571168231de0158b3296832d041e69106946f0d241c648d5998a30d209ed40d02790b363458fd9198a32f209ec5b10c762bd465d82cd2286028c2d8863b15ea15c4831808f11aa152c31886330a46149409e8c77047a479c7ed8f95146d3f6e23c86330c620ba40ad815520c20bbc88681190956424a63bcc7705f12fc649e8a4a827b028c831813d20a605a209ed063011e0ba409e812317e104f609e816100e600e246ac2cd22860f4405185b10c762bd42b89063011e07bc120853f234a11e446a82e920a610d27c7cf8f0ce510d6a2e8fdb02be00e421e90b9086a4fd41a648d585523f7433382f30c6e0bf41f8803911ce23544708f230b9623428d2c24120c647ec8d28168a3f709141209063030a47ec17c867305520ba49838df11db63ae410d8a4aa3f71f74393824103c6046c0c282f905460ae28e6cdf11db6086c75c51a585d2058415482c705e5450e2d8863b15ea05b4290854b00b607cc63b8f5299fb03142754adf99fa2b7a772c1451bd2450c13d820e9d1306140b44e5784fe17ba377cee51d123b3c6ff86ef1cad4656076907aa24b517c553511b8716236a59acb3509722cda849d2a500713b9e09f8118993712ac64d4e379dce3c0c3428f0499370fdc0bc936687c70f8c9e54c8987c64f2c64d417582ea127a166c5b10c763f0c1664b41a1264dfa51bca3700712cae0bb818e946f24f441242cd8ae20b3219fcb41168e117c5a842cd8b6218ec57a8a3702da14848ab85a723ce236c02e90631fe6181c3408f31014e12ac0c5818906c2031406a833f09ce0b3471b8b2b0576330492592d31d7237c474e8c891db538de8f382eb1c6e24f451a8ab2859b0cfc17482a919823fb41668160a1e7291ca308a3a946f0f4405085b10c762bd42a383cd146d43c632091fb1f1128de02e9063146e184c14891d50d02062c0c482f905ee0aa496a933ca1df0ba4164927902e6034a530cf89259e1f743b5840914c2172c5314a378c0e40841274a35946e12e451a50bb8cca3eec31b5093819e17ba7cac479027e048c7ca81189cd703f4386493d927a374c7358e8aa0f7322c3095061a8e211e27eec66726992c5658a8abc95ff3f9457f4fbb85563eea774c05d20353a0e0da8166827b04f40b04e379d3e38dc7418df31dd224f485d4fdb827e057a645c0c70bdd24f649e8c8a9f770ab401c4d0184fa083a64bd355192d2fa678f8d0097cf2fa42e58be696770f343094b399676172c59c4fa9887211240b04f95821e057a7c6c7dd0f0244bc5ce493d843a085c6ec4931927a24c425b891e9edf243422c891e9ebf12c478d8039024e105278fcc5f27123062736d2fb09ce138c0da92b69c2305040b04de98cce3e526efce1524623baa680cd010ce6317a680c7dd0ed630dc7f28c18999b051416a4ccb9be2412470d4cc1a28a11e265dcba919732e6422f8b9e992f32342628c9699173aa47358de89913096c7d84c7783121a02398c7310fe931b6085810d0c6d) (ReplayFast.packedGroup 6 0x320c7648dfb06020bfc10d80e109821c72015c02b00360d8c2da80c300ca02942a3813e9253197c06689292372139c25a86630c5e23140398071004e006c73c8e431292240c22f87ef05fa058459181309c8746e425a865f0cce1074317807300e2009c00d81610262414c22f8eff1c85414e486929d05fa2c8a3ccc45f0f3139e632c88e09c8701d403980711c86378473c80df033606ec38086c10dd601f4002813692531964470866710d618fc22b86710fba196432f8663054a2344494880720a622fc46c88b300ca0f64a5188caa0a710e46f349298c7e115c46286710fb63c843ee87b50872197c33180cf0be217b4315862f11ce201c42093611bce466c68084b9125141260f19184a07f197c03b807307de136c22a4831906217da81ac4291d75401e154910a9fbb1e843da9185293e078c111824e9f97175c46d46dd9a0208cc74a41cd8b82190c92285170b22503ca0983af0aae073436e4d018b5e443a36ec0e90db924e620e88fb1212116449c456d8ada34027dbc64923013e7602292509f1f0e9c803428d84be0a32713c5ab1c4d2bee2558afa9f1b12c4a504f89836e40fa06dc0db226d3c4606c90a29cbb129c72e4179895605e277ec4a922d13bbe256926a9dcf196c1728cca8d5b01ac3564ea180d64a4274ec19b16d93a66021807c9d03401c7a387c1002a00148664e3780aa3e1a719caf502d9386e14a828f01a52ede2538bb69c170c341968295287d37a63d0853a9bbf19742f2869a9ba746f43374ccb88ee19e2658c06106c1326e26c8506992f1a6c13c839f05ee04540c14c7788e64bd25e5c3130622034a596c311165a1a6a5e4c4730a092ede2688506975b4ddc6094b6389723e0259cd18f060e08ec1964b3581424cd2579c05d00c20632530c0c70bd528d606885ea828f051c1bd8450944b3eec7ee4597859218da012c09101260324065909900490fce9bf8039024605dc1f98ee6887f03ac053401381b6004a21acba30b962e9215ac6f50d7d079e25581e680cb50342b8806483cf40d464d803880cb0ad40328ba8827b32ac2e58cb080cb0194a05409f8a4a31da032c065095e12ac5b1813d07a2079c1c8843508f2138c9698e1b1dfa3bbc78180490732027c19a83af27ba1b24338873b0fba0e1c1c2878108fe3a040cf90c1144a45aa21acb6300ca0ad4257813d0b6210fc21a825123ca2f9c65d8b63027a16c412881f1056a22342cb803128a1165e0f1900902e60be40c682a302363e3a21ac2b5095e32ec15a8bab087e16c45b183d1047614fc03281ef03e2079c15a84af23ce2f9c5c5866f0fca1e6c3ee8727095610d430983b9173e3e745ce4481807205dca244435a3ce2f9c04981e3095e12ac2dc8c8b259e3f4c59a8a35054a473415c811b086910fe0f38b6307a2019415a84af095604f42d8825304aa152c63d91e70a1a18cc3088cbb17ce2eac5c5866f0fbe165c5cf8b9d27a212e494484810fca1e6c27b8b311f1a0e5421f93a88b2f377c7e5843f975a0f645d841e796c60194257813d0b62079c23c92d30a8e094c12a91e7217e2eda0f3c547056a12bc65d82b5095e16c464b852300ca2d8c09e825304aa08ac19e83d109562eac8f38be7171619bc3ee87b50ed6088c0f3811b1f6e2f245d68bc317960e0c2cb41e7a17e479c308860717ce2bcc5db834f0c762ce421f81e70096298264bc2b517560ad42578cbb0b622d8c09e836103e2094c8f3822b04aa015c094803b07a212ac1c98065056a12bc5db84790a7a2ce65f3863b0c22181c59c4be7855237a25dbcdf11d3a332c10c8eb896733d541a78af3167212d421f8e3725aa059259ccf890fca1e6c967929d17ce2ce418084f920fe057c85c8e1c887f3e2425a843f176e0bac7194bb7a5523f2a21fc43f02bd2bce6e98e8b1c163a6474d8ea120920e5c59c8203176d019615a80651755289625c84bd183501965b183d1056a0ba41548af3095e12ac09e85b10c7632ec4468f890fca1e6c51280650a4640dc23c84e327ea414c1ea83451f962e7ca0c8c97259e3c3c7888e23253a13dc0ce826b00de0e6402486aea0a70aa481b837d069940de333918880cb0aa46e893f300c928960bb8123031901961548dd104a6152c11791e70c6218ac032803902ee048c8114065855204a40328151144a06327edc29920f52bce15a84af197622345d58af31f11325ea0c84f895e71f6c79082b5095e32ec2558bab069e0ba45b1863b05520f447e58fdb1fda199c5798bc9192e4f045e54fdb87aa2d8c1b081f10a7a2d8c09e85b104aa0a64129822b056a0ba41548dd10c7643bc31b4fcb8fba1dac2018bc517863f1e25c92889f6f10141ec8b9c9f2b22cc22f88c49d4717642d14e719732116c5cd4e5d899e45c271dcf3d02c138c609592429c5b16c45e74e278baa168a712c66326993746048809305f131de2d88c76997b025465e4843836e0bd214ec0c101960a720bcc1791085373e1f7925c99eb40dc2504cf384da09cc2d14b6396c6502a66cc0c507992f5e17e8f2296c70ad425584b1095e05b41f188db0b7232ec25784ab15662b1c89292ce968303447db4b3b8c0e236a56fcf3311b50ad62d8863b15ea16c431d8fc30b6218ec15a86808fcf031c59d47258c0e168a166c03321c90ad62558b4103c604f42d8863b15be48141e881f1052e)) (q (ReplayFast.packedGroup 6 0xce22e9c3b70ba5247e035806d0585246e2d9824e8b8f129c268849e8983171c260868684fb09f4109491189524be2486c4b709f124261d283c0920711749b948fba3da1a2a47cc4ab20c91e2e32f869909b60e3237ac4cb02e21bd43c546218b7a188490a48ab8f621fda44cd3251f5646120e6c5bd0c82145c7cc8f2319061f743f181ab0f6a1ec435a855500de073238ec0e907521c72443c5bd17ae0cb4140941290fb018c65e4877948a291c2dd8a4890e311fc72f486f8f421dac29d82b7080d1ace32686b31f01219e11a822b02d9013e19a804f003120e60c28182856b00fc07e80df02e20ad403e482f835210845b6482d8766421a414c3a70846421a40cc0f300e206dc0694815875a0cdc1b7480f81fa06640b848038732427a3ffc4f10dc7067c9104695821e3a422adc03f0dc51546199840106a910be07992c2867314842d142bd85c249fa067c5d70b45003615e8017001a033c45c8339118a15442ad8457097a4b3c2dc842e8aa30af400b800d019e22e419c8457019a13a4462815b0d2a12f473a85508d2b0ce42adc88705c222aa2a8c07500e601c425e92cf0aa2391473d8de30ab638ba2a8c07700e6154c2a88e851ca638f42adc0df0fa600fc8d842bd802e003406788b908ae231494f87db1e42191406684e900ee01cc15288e7097a3f6496785b9085e156c15e85531ca5156e03b807500e63b14722854f084e1aaa217c64500ee01d441288d10ade147c286902711950ce622b88c5253e1f6c79080cd09d20ce421788e68673115c19c88c500ea156ca0b88868ab74a7c3ed8f2100ea01cc7ec82fd05aa21aa19cc0cd09d20ce443388c5253e1f6c79088ab085f01d425e855b1fb10ce603a8073067110962938d00819f033c470433985520b6a067c8c51bf6245a006c00d00e601c40b0400d801a2054006891f0236005c462807300e2009c00d8f6f121a04c48c187710fca059c48f80cd09d2033c94f8953122e458c1728931064644a4014c17b2735003608d80cd09d2231403a8073003600a419c800d097a37bc48b89391d96395474380df084a1a5413392ad1f623b8c75281f3048a1f5c7114425897a1fbc8be8908801b0ce4462811b019a13a400b88f9001a10bc212892922c622623b9c07300e2059a212c45f0c8219c43ee84250ed63ff2217c8c5019a13a40398071122e4ad448d8899105221c41708166801b231406684e900ee01cc03889311222245c1ec92b512363c3c20286411f0a1da43b583ad1e421e5c345800d250d0ce621783388ab738ac75d442f885e24c406684e90ab6245c4a4455b8c96231422e80751d9601cc72a80771e1e109c72680cd004e04ac0c18e6f0342040c7e28fd50dd110be06684e9085e1dcc48b83e9002e23142ad881d1031156e325807700ea01cc22e8f0f1d9639542138e4d00ea0fa4039881d10060aa42ad82de8ee70fa4212442f87d2033427488c5097a10921f0c62f0c5a05ec87a9128847f12ac0bd910c805703ec1f0842e802f223440787ff005608fc00b87731c8520a60388dfd00ea3b2c34a8f030fde3c241928ce110711dce45c80cd09d22314335863f00ea01cc03888e70ce24b3c3f788bf0fba1f6c3f2826b05fa0f7c9e287810ee61e6c1828e511e3210bc21684f70cd221ac2a682bd0d4a378a407c02b1c86231422e862d08ae23ec407881d8962444a40ac12b10391ffe01580cd047e13a43169129100d1a5603a80731d960af472a455b85fa1fba182c07500e64c8211fc02b0c4618bc066830509ca08fc7a7848f0d0108fe1828695065a08fc2d785ab258908fe31780cf00520bcc11c823f0659154603b80711bee154c6ff43058cba0c349cb83050d3d10c694d816c860b0c3406780c3065a40a430382330bd1005e4628e4300560c1421888b90cba12dc25a8017124e197431691291029005e31f866108ba19c43f187b10fba10a425b81a9096a154445f830d0d3e16e4330865d0c7e005c25488290ab5005e311862d002d15463b5845d230615443168e4110ed1546316807700ea12fc2a882031bb63b0a2a8c7ff225220ba25fc11b10dd12ee08280fb080910c60158431118a00ac25e8931096a18b425f4305896a2314015862d060a24c425d84bd097f44a440e44bb80560c14218c931096a18b4212d129101d0ce6095880e860b390c015863f0cba19841828871054a20b435c82c2860b198432e8683096a2314721863f08ba12fc25b84bb084a21f449382a5253e47e43ed872f05860c141eb8eff12050c16133877308621aac19c83710e961cd41824425918a12dc721845d096a18fc21286710fb61cbc3b9843120a60a9416185512751414e33088770cc218b4720d1291005109646284b70cc2197425a807700ea01cc1eb84251c82414c77f8828a0a701dc03980751c82198443b8203105d3bfe311862d0952005e24e8681002e4b8a73ac5b9259d39363f782bd24664a7a715c073057a39326edc07700e201d46ed815b1c5639d408f8ec981be06ec73ccfd700f924c64628931097a12e44884e438056231447089170caa37ee45c84bd11cd252609588189253254c25e891a805739e433188d1125218b4015894908d2104a4a4c4b1100d00ae32f866710d62314331865901860f3442088af11ce1ff4067807500e2019c01585ed11b217041dd8f232826) (ReplayFast.packedGroup 6 0x1ace3768a6a87fb19f40ca809717a618ec60f84570cfa142c1dc8baf04f70e8c926853a83fb04f422b811b009605840b4867d03fa467ca4b898c83fb046c22b816902c207f40a1c63905d20cb40a1914300e618ec7b2858283fb115c08d863902d20ba431d82fd061a09ec276845f03fa2e545168b891cea07a40b58ed916f212e497991f484f7046c22b81690c720ba40b0830d228619f41fe850b0a0a111c13d40078436001a1fec3fd080218ec31c8b7d170646945c241fd9406266209ec4570236012c0b0807302d2188c31c863d0c4e302441588ff027a07f4174914316ba2da40a1844b096a1acc17e929d061a2daa359c63d145618ec5b081e90c722da43118629065a279434d8b6b1f321f7454582f30f4208cc90a8b6483fb18f40a291c0827b115c08d804b02c218e40b48c09105623fc31e81fd1926189c3118457089612d431c863d14ce18ec65481e902860a9415d914305d201cc099813d05fa1acc1868cb6827b189c3118457089618e431e8a6705761894314867b065a279434d82f505e63b540eb85a1271604f465582031b49279631d82731c3640740fa8d9709ea35da0fec2a508ae046c0258161105604cc323866f0fc61f6c35a872f05860b0417e82bb02d2058433e86230c7a189c0fe844b23d907f631c816905760ba419681fd02c2450c03981b513ca27fc31e9111142e080c57349ff8c7618e42bd49e585021894311863d0ade16e413986070bee404c4f248ff80e604cc31c863d11fe328c6468143028a27fc174482b9812115c08d804b02c201cc09981690c7218f48e691f90286051417491431056328c4ffcb5f0c8e0a9435c82c105fa0cb470d8ae2905718ec31c863d13fe48c46858d8900d2160c2bf86051eca498c2b58d8b1afa3c7c6bc83b704d2038438f84c304361af441586d4a46318ec31c863d09e20cfc2c1857f054a3d94931832d1e3e48ae17e86b2a3f318e431e92d2a39b115c08d804b02c205a433e863d088e47348f6d19f292e27628e6c63d23830b845e04c098c7a4704604427b836a01cc31d86250c4618e42c1857f21d61844302856f059609ec19682e8a383115c08d804b02c219f428281b50a1601cc0b4863b0c4a18e40a2844705d2450c2c1857f0c221814196938b04f643aa647c0df00f9012e025840108ae046c33e863b0c7219ec83191ed0b060654647850b1e5e18448e08d90991f18e498f89ba8097115c31d86230c7218f431391f9191e012c6bf815108a2418c2c1857f1a5215ac6bc91cd217e18446c18d8507362fd28e6c1e30c7a19ec6be8255042e285a647c63b0c7a296c0f48c8e809747348fc8c9f09ea078c08d867d0c7618e433d90630b0606540258151245636e2025c11b0cfa418c0ca863b0c72160c64f84f503c619ec0258d61245718448e0404b809603ec74e86e91f5a04828fcd1f923da363c0a88d5501f63a743748fad20c634ac0228120a3db18ec8f651fb8e8a1de28fcc63b1aee47b60fa805503f207448e8c67b0106418c12851cd88ae19f4276850b239a47448208d76a3a303cc7e990631e7a363c695803b02a203647d78d54a39b115c33e850b0c7618e48e686110b0547360f1811b0cfa18ec33d9063032a470612a92d8993f18ec31e8c9f03d2297a8dec17b26d546e670d832ca34b19044379368a023404440a518981de0f3a8c0c2b7275d45f6119918e8e9b1d3429a4dcd8d9639fa4ffc4571b9a27fc6c24dcb8e8a1cf24ffc4f109ea372a4efc63b0c72277c4ff4ef781ba20541cb8ef6a2e3038c74c49ed8c7627b2751c6250cf63a8a8b7c63913e145ae31c8ac6a2d318ec31c863d22c730e498a8c0e93ef034c0d88e7493bf18ec31e89df08be27da8a1c6291ba144de311862700e601dc22850138cfa404a2a8c04d0aa14496a55916ea22716bc29385a2a21f1944a4c510d8a2e16ec8e050f582123a424eac22313a943c605082549f8718f47e150ef886e41121a4c349092a0e4a872c30d06512f465e88f0aa1bb19dc74d50678042419a86cc5df261943362da8254944b289401c50b98cbe138434e48438362210a859c3ef146d06fe27981bea14701a40708259017d42660e790dca1270c3c193507f87ce4186333905d828a1142829c63d21b13ff632284b71eb13f56239841a9f5f03ec0cd8fae9f57129c25781829f0b0cd41c3927306ad10fe028843e9edf016c80d42d787b214441a8853507060b5a7aed217095a1194784c06108253c0e1ef920e9dff16f42c84ec5a6460be2761c5af04660bdc1798633022a3a442d34e278a4e389a752c109021a127a743c4b108313a162e086491eb939ee2ea90d29ceb19f40c74007876a001a09ec5b9027a1a6c65b4bcb97961a72737cf4500463cf272ac055280938ae0208e2a9ca7010403e45eb84fe17aa728c03106c5393601e80989c8b040c09b4e43895a42ca720c4991e650d061a083629c7b19ac2c14e2f84ba3ee2715c21d00f537fe38181c09bf7108c2304df7866e0eb41b84def807a01f26f1ce790381376e06283ce99c3485c256847302d214140b0841505c206d4089c1130291254e00f895297af022c0448e0292a700d41b147438e861b4a4a4c5af22d924c6073906e92534c240a44275931e259410189f883af075c13a820c86ff0d0c1bf45618ac247942a54927876e0eac27b43398b5a))) (q (q (ReplayFast.packedGroup 6 0x327e0ce813b03920a5c31c821905d20aec276813d0c4a04e25bec2bb029a0b2c69e8d431a8e350406f82631f61242614b863904320ba403c811b02c2384403981348fdb022c5be46258dd21c2411242199afe037c09d8367047a369c03486250432367c308860700ea36e46df83ab1a3e099404586d5032e04d2312cd7f01be04ec1b3823d00820a642d9807b0d8e1d9c3128e39030a35bc0cc8fee8c4b18942f890df014a36d401186110c0e36e42d1838f028636da1b3c13b00820a5c1b383b901c601f435e86e70fae34bc31c82e90fda0aec691890902aa34a43e98d2492131fb4691867d1a6e001c415c50b02791fb631c82e9057619f40ad814d1a6e34942858d29027a1fae0cd813886cf18443eb8d3486cb016409841c780ba18ec31e836682770a4414b813b01be035c6bb8fdf1a5104ee09d81c70fd60d943eb8d3086cb08ec6d4863b0c7a0d923f5c7d71a551c96030813086cf0cf41b341c7827609144158d908277184414882970be2010c09d81c7048a365c03e86c10d8e1d8c39281431b291c961228d97047a16cc2f887670e1e366c3f586250e4a0e423f5c47b093235a40cc807d056a1af43618d3f0de61c0c49881711b32040c0a78d54838f0a5c14886110276010c08c867d0c7a17c43eb8d351a5608ec6d4807d0d8e1d9c3878d39028634cc1c6847b0932349c0c88199056a4bdc6914143872a242209dc0431aee36147ef90a11a5104d631d82990b664024805808f2401046631d8639052e0a0498481350232041c084813b05d20aec0e38d551ad23f147a386c3028618ec31e902d1b41071e09a81c701c6037c106c6111b09071e14b863902760ba415d811902b604240838135038e0832102c2810be2181c0e18d65075649920e3c205038d083614b863902760ba415d811902b6042408381351aea358c3f58e52840b19f4308850b03d245a20e3c041038e184433e863d0a16346451e845f1485071e6ba87ed1ac504ee6e48119020e04246b7863b2612363c09a8033052204ec0db8dbd040a071c6da4205806a007c94b41c7826a046408381091ade35fc06f8d5d01f23a6436181a11e8e1be43818137215605c209dcd5d0c4618a416c8db3041a367c10c81c7040904663088291006637243148627027604640d78623052e18e409a807902be0ba416f820f0362327c33e863d0a0e15ac6604e39856e35126e4c027005a402268fc6bd1ca5346631d8639189207a45254d1781c6037c6c24cef8c724a9a64fc13500f2009c01682990522034c09d816094fb19f428591f88de3038c84e43c79b1e35141e0c13d000d04d600f82991e7a04d209ec63b0c7204f464f845b19de07a453e413d8c7618e431e845908ba04f209ac1350c22346a09acd0b052e27dc15d829901f217c41e081070212341c68481a1026a1bc43b383c693ef18e41748d12878f048c4fb80e7078e13d468e815b1a2527de01a801f0c7618f41b380a51a2e0e6c68143c19a16039c31d93091a1a0a6400f8035004e00b431e82910b6617c468f86071a420eac68c876107820d9c68b839b1a0627dc0524d199a42341401a8027005a189431486270e121b2c7888d03047a168c6888265039208a42c58d190726034c24c813b0231347e68580e71a3e1c3c27987651b8f1c0c0cf81bc9b8b026c7f083c09b63479c8f282529b5300dc01190d49b43038c7298e991b21364e7e68ea11b1b00541b74d8985f206bc1794d8381de0f326bec1e3238d2e0e2738b8301a5356e8bd8fe499eb12347994cb787ce4f6a655c5b3243d328e17e94569927032c060808f01260a8412844fb877613ea646c3d708b61012604c08f012642525c4c38324d2120a5c1c0c9012a024467a4b7d84c61ab25b8c5af21152d8684685a485f7024c048831905f52c360498091212d16a60658095012616a2573c3ef094928b62d990648b1f0f7c1c18b710f6e163a515d3e324b106060c0822f28a9060601c81812891280e01a8233056241f417c8181071927fe049809520f927b62da835d1c71279611991c712c3094c07680a491ff18ec8ae43fd85e218da192c4db20b107f633e901e839f03ec0d48136838735843088d5a8287365c3088d8c827b32a40f48a6680970cb41778250800f04f420084570236012c0b081690cfa18ec31c863d023e0ff4174914303fa065473a919f02860c940e180a10146001c22390010c7636446e38d831a2e09140fc819f1b62073c7f7821b1b41001e03984570c76188c313844b105636446c18d171b8a3fcc12281f901be36a41968db1039e09648478da1000e3722415c63b0c7a0d7a0e1c63b0c7a07d46868d771b22037c774805d1b2e400427a8d9303861c0c7c7432588ae39d433e81950c7205a41748325065a20ac314823d05e50c960f1863905d219ec192882b05de093a415c63b0dda117c8b546eda7de2c320a1d19f228618e417480730cfa142c0a180ef166507f61fe81fd009604f43768639263e115c08d816102d220ac1528639026619f44fe850523ee050c25a922b141920ae22b811b02c20a940b481330c8e1ae416082fd02851bb61fe81fd027a10044b0916f13da191c0f491ca87fb046c22b804b02d205840a282e11346046c22b804b02d20b840b08145027a18e41fe845f17b10ff608d8457009605a41708161028a04f420082b707f9) (ReplayFast.packedGroup 6 0x344e2eb869a9a2317542124d0f8bb2034a5f1c3510a692dee323864116f651cc5f1416580be01540b24d0d860e4eda685c4ad0a15342626a93a485b318b431a82d89a0f0a5c1944a2b8b660f3a1a0c5ab11b60d042d0441987d219048a8841908ae0d3c5154d0588d244fa681c5b50a952be61ef8af899df115c40e4cc188b64e8264fd12916fb210c2744a7d836e13a250cc5af0466169a4fbc3a903561b5241cc109107124a6072892893bf039c85449dd80ba32f21b3c45d08be2f02136c26d06cd07660ec820e9253097c36c4909874e066c21189090022364a484c19b084615aa415c3a720b51fb6290854a838306740e0471b86764b82385c19f23b11ace139901c8d5f12641c646ad8d2e33f2110c19f044119f61d5826b0db1189613291ae8ad73a841b7455d883a3d122acc60907a50f1e0708e2a878312b420c436784760a7a16dc1b302910b1e1d28261866a0e1a110c3a91e6d086603880f101a508360ce825d0da9071e04582630db1070e1a38f4482eb3fb48d341519bfe1d9203dc04101c601ea09ec2790b3e01fc1c78391006e124c94d82388277091477441398ac6157209ac5b525190466050819480db143c2ac403b895605d2010c3df1711001e09d80071a160084003803b02ba34f40a88d868077001c6bf4021800e055c6bf400782760a6414b8021057627dc1028611052e18e401082bb05d2351401d8d2f1e221b3c381813b13ee19f431d8db900da35740a98cef0a16001c1e38931083a065c494406d9e221b3c38186cd0dd6011431c863d03363a748608931083a13b4966403b852e008415d813b038d008609d8297007604e401089f71a0e01b40af8d05058a435c3e98d151a061ba411e82450e12344410c8d0c80db00ec148806d0ad6083c01b837a80db188c3148139052e04ec01089f70232056c16c803b052e04ec01089f70c22046403a8134804300ec03685b30042075c8318252804300ec08c815d0272184403a86230c520a6414882d91e7a0084107856b026b04f40db8134827b19f431c863d0c4e141c660406d80aa01b209cc1190276054c10641198c2219f42858119027236ec31c863d28c60cfa09cc1190272058c02982991e7904e60e18166823300ec09d81190cfa18ec31186390c4e0a5c2d982e905960b1409c8d071a3a058468a90991a1a08846d886110a16346c2b5813d09ea114435942218c7a08f41b28d11030a07243128d08827318440ab803b052e18e417482cb044234ec0cd8d4f1a9a29f420e8139044b1bac38089308443055c31c829700760ba416282cb02a2358c1308dc30fa608f412286e91b5a36643848219839208920a8c007083a184453e406d8c76409201dc13b0076343c6cf815702a235046ab90d720c634b201dc13b007601b40e1820d82aa344a0e1c297027627dc0a286390c7a34740e192d280db00ec0a581511a8a00ec14b814b02a6070c0a8813b052201b46dd41c380e619f428281b5026901b633e82810782363c7ef823b032a34bc6d380d91e2201147ff89df0d9a1c2c7d38221242900ee0e1813b0cfa18e431e820d0076341c681808701b2435c682815b1a3a18442858d1b0c0e348413483ab1f9e1074969403b838608340ab815d0c22098433e81950c7218f4285821909ea00ec69d800713ba116c4fe403b8cfa142c036819b058e348c30390bf010635446a4803b04d20e6c35742c785320f0486b8fd31a55098669b8d6321ae353a10ccd351a9a435c6b0420d8276188c3148299052e0b6c4fb8d2f1aba435c6a2820580a63cf20e1c245047a04ec10681c3040a3432106c13b0c4618a414b82db038f418c4fb41c3838608f4303820d0c2204ec102867d1a0e344468d81c70116039c1d5815b1f9e20ac68e420580a247420e3cd071a22346c682819b0116039c1d580fb0d59070e303813b20c6348209dc1190c720a5c09d8367047a086417482bb03860b1416381c701be184430382051f62083613082691b5d081606f80691b3a355c1028da31b4a022c0cd8f471431081631e8d570fa63f146a08d6b030a0d920e3c219052e18e417481c3058a0aec1b3823d027635ec6bc82611f62038c10641c3843218e414b820502aa070c6a9815b1a7a03ec6c081a70e360ba415d86110c0e361468b8d8b07561fb20e1c71b01160864102815502760104034828101be071c6af819d04c6181c0e18d6507563e920e3c0df02761c6c0e48219040a056c1b3819b1212351c131808b00d218443038d4d1aa20eac36b86d90e121b041148e990b1635240e38d4a9213037c09d82970c72086417482bb008246c43e9471b852e18e410c82e9040a05540ad82bb06ce08f409d80411ab2350c6bd87d301be46c2102c2970c72086417482bb06ce08f409d8079023218f44848b7d02c20d940c282051ada35646d68d7b24be13d43088daa840b0d9c03c8639052e086409d823d05d224245be81610c7a04641b28185057607241028d811aa618946b3420586ce01e431c8297043204ec11e82e912122df40b0863d02320d940c282bb040a357c6b88dc324be13d43088dc0840b04ec0e4836700f218e414b821902c218f408c8365030a0ba415d82051ac635d4312c6251f89081609d81c9193e089438d87670409327e0ce8639052e086417482bb027619f464f92210e021bac09c86111055)) (q (ReplayFast.packedGroup 6 0x106a809c7b1221d403631d942b269d24561c18914a0170c8485c4f738632344a6e5c46d0a11364e1cd8049066620ac6e583568ad7364c008856a9c0f021c0468e06892b125451b4cfb89e63dca653c6e90e7e0d5a63fccfb19b6329ca378c7e96eb19145ba4fe1874a0e5c1df8fe1013540060458087011a384a512d03714493ffe09284168c0719143014ff78c6e3fbe1fb83f5007129ae22d845f14d53f7e1d585f307893f5e25384cf0a093f3e97b87250a953f1618c93fb29721a6a7d8c64322193e9e02d81f89afb0a046be4f93a38e34643d180ed21bd14be1e48612846316bc29782310b453e1e11990329f07368486d90709bab024c6ea47f181121fc27b9c3a501ce1c2c82b4f69897212dc6144f5d861a0bca7adcf9321f2512a79bc4d124c13a86822856e8b2f3eec2cb4e998116096436c4e819b46403440a4e7b84660ce273ac1c30add0ab615690229ca3192425c868a9c8b19640a64e3988be3de271bc01d1ca138ae1a78d029c23078c6814e0d9bde058212dc25b01d245c410d82889bdf00d401181309b930dec9474dc19b821c026e1cf4d146e11426e0c6eb1ae136fe7aa87249b7b0f9c8b94dbb854209326dccf2123a536de25a87ee84c7099c1318ea69b67005c9404db1802e44c2192c5d7064936be08882da9b5b0f7c262842c96eb191c3208b749b5714443a64cbf8c8a190465f4ced91aa33b2092c125025a00e26d4d4331ed135d60cc8d74996f192465b4da78962271a15ac19905691ffe02187fe9213039c4844da58c964eea6c2c08b2145077e29881de834703446c240138346004a6d1c3ad230d0b1e1ca82c69aab12b46aa455981ea15626d0c3a7210d367611e928a9b3709047c14d8389fe360a2f5c6970bd5366606b8dee92370a5c48d4d9788d241fa416c41f1059033e2d580ce804b00c4012413f8b6604fa6cac4a9224136462d58e7a97af021c5eb4d8f87ce3d7264bc31b192d362e0388e3688df0d0c23749a58b6226926c3c47322bd36161889482804b00740124d8189be4ed26bfcc1b186e12f46154d7b83ea07e40e8921a9af31264a1a4d7780be3e1a6bac0d9037935c60d08e4494370ebc1ca84f31dae286c3ec4d6f80ba0cf41b14529835e46b2097c62d2601049e09781270a5135ae1a8845f2779076e9a18672829b119c0a681da886312ac2184d698b663f0a6b3c6350c5a50c424b8f4e9acb4b8c24e451b8a1e146ca3d4d63865a0a044184d618b72345a6afc4b91de535762d982970bfe04fa6acc2a905e6479ca38420b80ca15fa0f0c20b03c1355e2578a0e9aab11c420a4d53895e462c1954d5188e620726a7d37105e93526257850a9a8f0f647bc848515a7046c5694d458a1e443a6a1c46d089934f61a893a126fa14d25e4c4ad179133f61018ebc996f145c2e58556990f0b3497b4b7b846e0782549c6551c1905361f3913f082601841b1833b029a114242dc2e10fdb0c1c69e47a38b5a1fb23a1c4db28611aee3e387a3221d1a3e02483550e86026a346c50d0c2a488c2d1467b85ca47a2301c45d2951180622e929e8bff07d40fc85b31fed07f681c907883f709fc0db8d450322024430181950bfe07ec58881fd21d61aea0fec6971a8a06dc42d819083f718042ff8d431a8a180c0ca81b70d2e06440fe81fb10b507f634b817b19f907ee311867b0c4e1a5c13f82ef211a49bc23681fd08a203d40fd46018bfe350c0db86971a8a06443018195021205ac04882fd0b7212d40bd82ed09d64bec6a386810cc6180431b8cb707aa10cc859850b07720f242f58a190b5a1a3c346885918be17d43e287c70f021f7c2428b7b0cdd1a367ad868c8d1f3174623868f0edf4fb460a468f95d6320c08d868f10b2321a347c4070ede1da43d28f2117c6185434747c38d1a1f0c91f45ff836e1a5c6a281910bfe216e0bd84e68bff06dc34b8d45032217fc54988608bff1a5c6a286030d024b442ff82fd10b517fe0618d450d2e12d431c9065122e17fc96885af20520f3c7b9832e90c305ec27546039a8a1a5c0db819102f64bec2758603152637ac06182ef05fa16e47738ff50bfe17ac42d825110c22ac242dc5b90b5e216c430cf2310c117fe2ff8af49a8f1a5c83b91671cad2a4e23691368c0709fc0db86971a8a06440bd92fb09d6024454990771cae43ac0fe91668c0314a486280530c02180c07b4a938d2e35140db8191012237ac0bd817705de065427592fb1a86351c154867b152619ec094846d1dce00e429490bb0a16082c93d83c9255d351e0db86971a8a06440bd92fb1bd613ac1778d470a4e35242d34d4d874e3a026a5c19b037935263338a3724de11b482e4d4784fe06dc34b8d45032205ec97d84eb012217ac57a90eb03f9351625584af25f5350e34b81b7211e02440c891f30956139a6a0c6030d0134fe2b3827c9a7b0aa489e4d3b8b7a527a058c4610ef21dec3a2870106de02f405881bc9a730ecc278841f06de47ec2304d378cba1a723ffc7ff1fae323a2adc0fd0ab534d61d791b49a67064402c818e9a63017c02d81929a5f04349c24d2d8466280c1e893909a57408472b82f29a5304240c14d2580b20292691c5d7218533e646a8cf89a43134c01d4d1f88ba4c3a68ec04901b246cc0b84d1b8b66493a68cc5af0466094a68bc3bb0be934567d586808c3b1e84393861d0a6d) (q (ReplayFast.packedGroup 6 0x4bc2188ffd1ffe38644b84fff861a50cc31e84ad1ffe283c1964fff861a136434f8d4106593ff6097908b15253bb63c18f269dd7495417084df141e424a70ccd690c7a12c484a4a93933a10c40978d69153904be2188e1915263bac70c812f138a0c344b88eed137e0f6c19589c105c214444ad89870c8e409a7e2c5e90d353bee3cf87ab293d3bb62878643204e256a775c12f13793866097899c9c2f003434d424982e6386a0a6c6611f8904be0a68431096218f434082490b6e506c0978ed08493053421884b10c7a1a04a0d82491da1385670c8e17072e0e5470a4e179dd60e6c70b4e199c323bec1cc8eec9fdf09647534f8d89b21f562f4869e8e9b136434e414d8faa3fbc54e8655086212c40a68b9b1fee2cc43298ba11f8616bc5d28511054a3e343a694029fef0aa418c8817164652727f7c4311fde23327f4cfe901a640646a44fef9fde10c23eac7d51539233609584b108e606542858ee920391f562188fef1efa04ac5cf87d517522e6c5cb88cd283e3ff45ce48cd896205ec904902511993fbe09584b10c7a1a04239850b023228aa73ac24f04a603b41504d658c6218d473a4431886235946eac2e7288d35962188583061a3e5c2bf48d989ca50c2435cd671ac920864e2845b136d1676410818305621672097cd9d01da3d7414f862f025d030e26880c2904b03b40544431973221ac46c8ba1104a267431c8431172e2e7416b8ba512722a72435c8d917422ea465d886b172d10c647c85ab086100360068dd49faf00347fb4fd1801a3fba512c00d14493f360068ffe9f8f00348064d77801a35da092c00d0249165e0068596824f00340934529801a14a26a9c00d1aa507f600681fc9a5f00346974d0f801a343a7ddc00d1fa1277600689dc82eb00340ba487d801a21f2359c00d0d653e5600691b8830300340c04f65801a42ea7afc00d22452e0e0068b82979700345e54f1b801a515270dc00d1c353aae006911483cf00340f34481801a12021f9c00d07e532f60068cbc966700345994e95801a3d7a149c00d0525391e0068fba962300345884e39801a4dfa6dbc00d289136ce00692e69b6300348154d87801a46b25f1c00d23852f460068d86963f00348044b19801a423a556c00d2121283e0068f6481a700340694039801a00e24bcc00d1e3524e611987ee91c30e547ac48d9904a23645d0893908d61fa47eb85d711c22e5a49ccba111b220945cd83d71dce15d45988a2f0ffa2e8a48bc7ad221d239e3da87ac91b320945d08891175223645cd8e71225a22ba46cc00d09aa42943f4846d063a44541e48508904b2e644ce88d9173e160c5cb8a9d174e2e84412857d25d20f6ca2d88e1974a0b5c5ce48d99742160c4ce84af155a2e6c5cb83d706a211dc8bc8a0f00ee28bc25a83cf01de2e740f481910a7605ac58f879e91a305ec9ff48cba02e291a462c3dd1a0122fe26885c712f2128245cc351136522be4578b969167175c3c886990c5a18ac24f82ef019d131e00686610d3a0c8426348af99822e6a446d2391a2d01de253807690d714d45cf48418c362f8a412c351229e1e5c3e288b5290e345a29ac3511ad6185430b92270a69201e98d912a8ffb07a486747efa13603340674799a31a303216bc35107060b5ca43915a806700cca4a477387762f4233ec65d2531187e1198e95143102ae055924100b61e8a014c02915f5180631a8afa897f305c58c8c4888ab129c2eb85ab223a0c121eec00d20710f6e2ef8424860b134434c42bd86a22e6209ecd790b4104be18d85e30d350336296838c818750c4311862d061a34dc34f93972766129c09e849c80ef13442824075801a4c64894822f1fdd01ce2ef9260802f51d43fa400d911a005c173888d002e1dcc42c8917096a003418692dc80e312d49a340678aa63c1200bc825002e238200dc4b522ed005e00b88d90186019c2369137003612bc340850b14562102033c01711b240a445988b9253e1f743b58807108212bc47f88cb198222ba00bc8d900e601c44628017083a24e423c860111661f741eb876b080a046c0b0401791722364446807700ea01cc7ca801710d60b8418282bd025e451417e8db711cd005e46288b31f2a223403b80731e3a019c00b80cd212e11541ea83ef117e51147e388e6819b23144038f1d0fba1e043b58647096a3d64066903f117e0f647f28483072a22ba066c0cd1b6208fc27340679e3a1f6c39787e30f621f743b5864711661ff403b807300ce12fc71c8405117e0f5430d861f07ba0f6c81f88e711a212d47ac87990fde4b3c1d580e705fe0c0433e8fcd0e920dbc72348d18c8e01dc03a807308aa198c4688203221e3aac75d48d991b2428445c84691b65236646c90a1911a01c4670812b100d2366462860108ba107400b800d1082201c7e188af0b6623643f2879b0fc61ad484ec8b51a2e12d4a3e5099872a120a816c45d1ff9009ea0581f4803701cc0388027003640b284bc07700e64a8a84ad16702d93aae34282be9d1b16bc2d14ddd9d1a3aac10e8ddc8ee711dc3b9508b861a444283fc4a722cd41e6254914aa0bb0e9c1b7505b88f60e3282cc5b51f85415e32185bb10611d361a783d50e9940ce2da916ca05b04c40b050299172116c459451b8bbe4dea28cc5190a35378610e8de0a04b16bc89a913aa0470fa408b501d8962) (ReplayFast.packedGroup 6 0x16de2db90b49aff08eca214d539aa635fc7b48c42991b491c90a4bc5a5e22f12626c4291df1302652b838314e922fe25388be978b4d6c62e4bc1989a316235dc6bb1a2d2b969ba8c14898f13542634ab39ebe391c8634aaf8cc20c12093c12727c9249e5d9835117891cde2de873728591f9e7be87e682330464598486f88f23ae2420c84110dd13ee1dd8d1709f622d42fe892704be067c7de489188b6201a08cc11917490af61529392853b024c04782528247418c6ec4119853a25bc08c8123053a0af42578ae508da191c5598aaf112219ba15ec29d12de048c14e81190cd612bc57280651efa191c54f82bd15512d0628b85cb221d2c2676985170b96404c3f1429d933a048c25781190c8e0a74a05866f08da12bc8fb8ba7175622463ed8f210fc61ad42de8b130e6f42a42fa429d972e0a743238ba1057b0af48e4429d82460464750834f1efa2c2414e89a68247267409181191efa32e2388c66b0afd048e844899d02322d04323866d1782048c5cf86470cda1f943cd87e30d6a19ac39b806511220fce2da90c50cbe1c4444f81f103de18ec58f80d307e60284291947f031a0bc4128489f98122c7c87880d282471f743b587270236048c09484091ef20d3c5e1889f270e3d7c7084bc38b6a2efa5e0cf7d17312d065a08647173244545d04b4182323df44ce4a33a20a1a7a518c5b5179d252e83190bf04a922be1118f5a82ef04ac0bb4367825637441b38124853b16d4256914884332d0414e8219266d046608c899c883312a4a054367855e08bc0cac2f91b1234a20bbc4af032a028c6a8847324b6407208cc3670c8e19bc3ee8419115e252c257818f032a1f9c73891f3153a467c33585b50232028c5188b9b0ed63d5c0bb936c94633f4c99e417782ee3d7a4a5c6470cde1f743b5811b191a2e6a457c7e70c76428c55047e7895e04ac239818f203a467c1ae894b1c751066323866f0fba1e043d08367083222bc5d04419895e3544095847324860f540c7901d02d60d3c92c8bdb1e4e2ed21b3cb9f08320d9c3f38b9917360f5c323866d0fca1e6c3f186b50e6e15c4152929317451f9e20c87e7146122be3b588af173128c63238367178a2f944038bb28fcf28c420c83670c8e19b43ee878114662f545da8ed90fcd28ce323866d0fba1e842889215056e4ea45198bc107be3b645e14a318236191c20c83670cda1f743b587a121ae28c490a4a338cda1f743b58807191a2eba20ccf1708311f9e9128bda88332e7c3358a33083201943f344199466191c33687dd0f0212c40958b9b17422e5c5d584bd08323c0c5ce4a33896204bca0587e78c8e19b43f2879b0fc61ad439bc88b111e2e9c5cb941f09f6345c45a85fd033e249c2df8fbc84fb0ea439b4213a616084c13e87e6946307a415b8a31191a28ca88ac807172d443627080d2a1ab04bc60c509385c2424a37ac0d70de942260b6896e82fb11cc86a402d805a05f23a6c51f0e9901d691780748a6b117c29a4fdf81d23f7a6d6c64b1b59393606b8e4c9c0f039c84441bf81ce06fa6a6c0df1a99372e25591469b5f135c6e54c4b825e312a64bc0891c0d0b3e1678dae890f0bc424341358ae204d2401c0d1192d1bd60248802834b069437a420d81ca08324efc19f13bd27962d789e4a1130e9c84441bf833e06fa027c08d009d196658a8ac688df19642374e019c022f5a0c0d43303013c6ea198f1a83bf077c5544bdd95f22f7287cc6371fda103465850eb9852116c60c4be3863a0c6c5f150db9ef2454c81d91f4a1af2f546468bc6a1ab04ac6a48f2f19c1425e122919096df059c84b82da96bf0c3469b4b5d96ba2dbc5af4b5d88be11745ae50d39702117c5b350cf870244e21a9c3530805425e0b4810702cd2dbe22d8b6e992b325422f91de9b6f16cc84b891a82fb00d400f8f1b1b6e08ac0be80d2a1934fd425050c5863a42e27e3c3d9241d2dae5c2845f16d536f684b824e9b1f05b44b844658a3e198c1f384651b1e36f41ad8fc6a1771974186943f018650c434d859d8362167266ed3c519b942ae07785889a0b049468250a9896a0ee4284415b82b60caa137d1e704dd017e02d805f0329429607782509a8705146a1431f863e1774368509b86b6426a581c4db2191079e31d8dcf0a4a079a4fac63b160627d4851c5b515e925ee0b6897aa14319c43ee876b0e4e4dbc15c4a6b81a2031414f426f84de083a1e9c0c707a5297e5358a5ea137147c1ae8f64994b25e40928c7685ab0f24853426f84de093a0a0c141062e0b5264acca508ba32521b3c36717a6116c5e241478cce051a84bc58904a1372629281248e9b148c6e443218cc20c843a65095895a18f40958473203a142c94d8ee90329342e2398d0aa1230314273508f818a13a281fc05d03293d9631e89791ec940e68a687f2a057100c4d04a5f94b6117452f4315862a0c5c0694db19e1236c2093c4b10c62049c20a502981a63eac88b4fa7849e3e9c1285019983e116c6074f099e12105280bc64109723d626a7c1b701a50b7e6a782dea01b17940695009861e499a7ffce470c6d1e663cc8bf4965f0eec5ff45e1884a17845998b2f01a53ff60978baa9d4311946de4d539afe12e42628c1c952747cc6a991768037006c94e4821904226d2218cea121a504f62eb85ab1a46344c3c8862f0c5604f417a412f9526)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c00d85b50c762bd43f2879b0fc61ad44ea865d213a30aa4eac9f517211c5e1a98821013e2b2c00d85b50c76191c57a89f50cda1f743ac85b50e2e24b65fa83a38f320e8a38bc34f0cda1f743da876b0b6a100c7f2861b125a31cc63c871713aa3bfa496c34f0cda1f743b58fe50eb216d41d1942718550d4e04f8acb0232006c2da863b10422bd44fa86470cda1f741528353069e340c28686330c56147c3e890fd0c8e19b43f187b1125a0f6465a8ad918c924b66758ce31682337a1a9c6470cda1f743da87810ed62b7c496830d06a632bc6508c9907064cc478c861b274e32421a9c30d28660d4c85c8ae99c363b4256fcfbd18e924b6323866d0fba1dac4968ad91fca30ca56ccca11932463480b4acb80360f4404f492d99d63f9465a48218036161e5e1809e80372b2c04f816d0232161c22b8d49077218ec57a8adf22ee0e4425a89f502b647cc323866f0fba1f6c3c0872f10422bfc6e98281065a0bf41849457003620644968add07062ca2410cb2515b22bac7e38b068b0f18ec04f89f5159604640b6815b15ea2b7c25786470cda1f743f1876b0f021ad44108aff15d2027c25783d91ef2351c9d4811b096a063c92b816b0772439c2fa8587158520865928ad915d620845834ae995de221c5744aff960a221c5854adf82da12bc0bd92071a66464c80d832f047e3522565c09f13ea2b4c3d1834f0b5a18ec58a8e930c8e19b43ee876b15be2bfc1088f5b15952bfe5758fe5160d2b7e57f8ae295a716b45e749f5813e19ac4fa83d1073a0462502ced100c927d631d809f0cd6257c2d88e3292bf16c431d87a300ca3a4c52749579c5a027a14fc63b02b712bc1868ed10c1e056c8688d9d01da3d7414f862f16592086a378ad31ef10e76845806484231f8c35a87dd0eb20e720f5c5210f4616b431d80651d26175c89585a1220e0f8a04fd0bb1042262c41090bb12be2b7c0f58a05027e432c14b89f512ae20842b890bb013e0844335908b16123e643f187b113c62d044f04b0998d215c42d8863b195a32cc78f8203274632741c883831bb9281685d882112e927d685d88210f4629444ba4821930e44c40f58adf1042422c4b84821a176208432381eb013e15c42d88adf0c7619ac4fa866d0fc61f6c3d88f21138e256c1088a05052e04fc48d90631bae11e4888868105fa0bbc2598f81096a4fd45734a0592fa2d044bd49f588be26ea410d13103d642ec410895795be07ac323866d0fb61cbc2b8897112b626fc1018ca3222120862b88adf0cd626fc4ad89c110422b6c58489c689071f743c0933083d7270c4c390bb136a26cc323866f0fba2b7c89a8781226242ec31d81eb12d2255c44385b512d64e8c56d8963170e51320f5d1311382191c33787dd226a1f8c3d8878115be42eca4d888703d6281456d80c3170e51344fa41eb8a3e191c89a89711a060d3c33787dd0f021dac3ac863b0b6a4e8c1d183b913720f647f2838308ae07ac24151359366191c4b8866f0fba1d642da83a3077626ea898c7a314a225c285dc97115be256c85d8571052e0cb417e89870c8e19bc3ed872f28ae080c4df50bb930e26cc323866f0fba1d644b885b5217626ec4e183bb074719ac6e9828104aa025c9fb83a2a25b175c19c50cd861a04f285dc4ad11fe42ec256940aa17725fc68585f1079e03d407790cd15be17c46858ddb17920f3c0608473095a18ec896913121761a0423284eb0a863bf2898c5f1172144b631d85ad22e91d0e32f87429ceb13640694adf82321e8c4b78a5193ca017468c4523855e148a527c5d715bd1f365278fe514a10e761ce8d1707021f32104d1e7041239d25bdc5651e9a236a3e6c5b911b5148e5e28b7a83cf18ec6e7852303cd02a60548c8b0f9944ae3028adea21f181c8874dbb8126023c06080cb1b75448e4ff85e2a24342ac90d511d818a139288bc65f08660634177869ca22b11a48a0444f822e4dc4227510f8c0a03dc75551058bae1974218c527086128ce7a88a329df73bec90a509789fa05822f1c5e301a53c0e8868bca94bb016c84b489f8b66227a52dca5b14c6293c7818a5c9bbf0f643e849678b5647aa188c3111bbd25964b3896512be14d44ae50d78706435a878c5b3018e0a4413b8dbc970f3e344ec83df13b52d965c38b6516fe14d45aa50d7a48a239ca4d4fdda4324ec4a4d49178a223f7448b4f8d87b20f5c4f548258292137c25247cd904a4bf4309431381a20c4c7c645fb89ee1f342fd50c587de4e327d1cfa30a95334e1be834c8b47334c01c40cd8b4603342d250a989be00ea809c9e500b234627decfe518c93e8e7f692c09f43343c2d14cd39fa2334a7afcc8b0a5d3d6e7f28ace8473034411c8d8899f3315c602838318690c8e1798d89064522e64da88b91379128e741933687eb05ec25583f50716128a1a6c62d0c560d32676c0c70bd9334e1c5834c92c3258412745a98b52289224fc4e9093d235646a8cf919da12dc6694ead8b62152a041c05301050d1e1a384509d2f4e7471391608c1f142c07a860f079d3a3e26b8a0e9bdb37b45214e3b98b630141dd8c409c2316c4292854a9bdb12f45264bc583ae34fc19c4bc1978a2f026f0c5ed0b450f762d185a5012a0f726ebcde11bda375c10d8e969bc33ab46f08e8e9ba303647dc4b6f96de0caa194cfa11f460ca22b4c5690385) (ReplayFast.packedGroup 6 0x29fc29a8a588033004c20d80710026006458e8b1715ba14d45774019802601c455f801304a63e643ee87e50f361e043b587a10c820c041558ad1108e21140f4902708be187428985150236047c08e8ed900322b3c37c90da86033e643ed8f210fba1e043d0864115c62a2c425884903d2409c30e853b0c36144c28a811b009a3b6457084b916c612141809476855735ac1a886ed0a75094e7cc87dd0f420aaa038c2530026106c0388a268837289c7cc87dd143e1e8450a8a1705430d4442042538542106c23982531305106e1508013163a07a454d8add15de191c1d1c35123950b2e1a890d485430b2c038c473179201c415042cb80262afc7cc87dd0f422adc55a835103d214ea155d2d925d614ea0abcf2f02ae106a150c4ad0c7a183c196425382562a4c670843f02ae43420adc27f0659004e009801b074617f42b88dbb04a6147c681835b13da056c155429f80ba0952129c3a30a3e17f468185b51eaa0d3c00986650ae2006c31d866b0552468c85890f912960f5402e8d1904a6095411582810542031414f93ff1a2a1b446e792d305951b4615491a30cca147c31d8fa3022e051488b8160859719cc3ee876b11a240aa14fca6107aa199415490b1053e115c0b48161028a0b2c6b2429f80ba0d3c3688dcb15e643440b5829e8da319cc3ee876b20551a867be896e8bfb006c54e45bb89aa1fa42b28d428747004c2dd85fd07461a845e182a906324fec9d288170da2356435bd11d00191a8635085fd00364222350c0130b7619ac2c086998cc23dca137c5e90d310826104826e8cdb03747f04129825240fa2fecb911c5a0e8a2ddc3a30cd601942c045878cc20aa4291c3190da2244c7e244158c7618dc6e48414892b049483c440787ce11a47e643a3803626721cec3191ab10d4e2d084950d41051e1f3835b028e0d741ad8ab28607310c22e8c28855704d484d429f8ce61f743b5878108060a7c3cc9302853f32bc6328f271931027e6368fce8107051404f846d0106059a0f0c16902be051423c415b845e3d9209ac2ab03c1027e236814502c5006e009946d05c2004e04f801b20b204d404f816d013e04d408c801b281a004c31d815b0746046209ac09f003616b47e1401b8026027c00d829f073a101c1818119178616d459a866b061a3b44a198281051e146ca18869b1f8a44342dc813516ba0d3c33991bf06a5146e32e85808607004c14f866b067e004c00d829f073a027c2038bc30a3616d433987dd0fc61f6c3f287b50d6a3c843cd85230b0e403ca16932d0b7a0a0412e81ab223e17d4127830301d20ea41118735227202fc436838310e9161e5c28b5b1112221427d452390fe22045aa84fb16fd146e5b38b8d16ae2e045c9946116ed0e7604f801b023219ac1ce84078036027c0b6829f813e18ec257915d013e006c08c8957053e006c4ab811900260e8e54b8a95110e2a6a00dc09f07a2006a1a9cb6721a61adc5bb401b8cda006c04f866b12be2f142c081eb8a422dec28d401b80261e8c1a7801b0cd6027c4af8a9703d6004c3d1834f003619ac04f895f152e0d4c7cc41eb96d62e145ad82110ce5004e04f81eb0b6a3f0c009840703d60e8c08c85230c8e161c38b830d1da20a0441885b90d3618ac715866f0fc61ad43ee87810ed617f441887cd0b7216ec34f90c30d3612d452f865d14e2296a38bc013080e0e8c29187168f9b29e41dd8a528e2f28f45268a4321e629022c3c647002607ac1d181190a4619bc3ee87810b0e422c5328a8114aa29cc1ec944c8b0f027c00984070746148c335806514ca2a045418a5514e6518453d45238b0e07aa1d1c09f07a207ae203809f02da0e8c33686470cd6027c0f584070cde1e8c1a7852113fe004c29187cd162a1c5a3e6c4b106ba0d6c74a8039081e2caa38bc7dd0ed61f345118211143919b604f863b0b5a3a4a203c09f0c7612bc8ae8957013e18ec00d811902b6006c4ab80130232288c5108887144d0e8e0098a10803716b45e7809e8027004c04f801b074641640b643a3813e1f9c009401b8026191c04f87a3069e2b4c00d866f14ee0d4e55e82111569006e04f89f5002629dc5624013854a191c04f863b003616d44108acb02322cd41a987170cde1f7457a80131a061434319862b0a3e101c1d18f5d061a205c70b44078c8e117c6ef866c8027027c00d85b50c76191c38b866f15ea1f743ac89f5002624b21d1c9f51596208404f801b0b6a18ec32387170cde2bd43ee875906a619ac5d68f1f074616f46418c6309723182009c821013e2b2c08c801b0b6a18ec59a871715ea0d4c22b89f5054a19ac22f845b0026101c188865d25a62324781440782320d3c323866f0fb61cbc3ee876b0b6a2cd433683d9080e046c85e816102660b0416182fd04060cb4661828f0cbe3f12009c35308be0d3c410809f1596006c2da863b0c8e1c5c3378af50fba1ed43c087590cd62eb478f8c2b17f60e0c2de8f2328260e84a37801322711c5e56589f506a6115c00d85b5013e046459a8ae5079e35221a9c01b06a616d433589f5251919b666b8fdd19a90d4e1a9809f003616d431d86470cda2bd43ee875913ea24b404f8acb02321c5c1a783531042006c2da8b350c8e19b43ee876b1eae3f944ea8c6b18e623b432f8fdd18e20c4478149d5869e191c33687dd0ed63f9438b83531042)) (q (ReplayFast.packedGroup 6 0x31da39ec5211bc11cce4738590882b12f438e43e987d23bf4784835b1c8e105238ec4f722fe4d82354c4b9179919f662584b918590766107803303b10d761ae840b06b63ffa30ec5bd1df517f622c8a3e823b172c08e91991df5130e3e491d284cf46142e088991f6e1e7c3d082671e421f149b085f50bee130c38e45efa4e20e4a2b6c3cb06be11e42b645d1a0723692291c2a9061e148a2b6c4bf25a638ec78543b78cc20eda29dcbff06a23042187c2a90632442a016c31500590b660a2930d061e1ccc66682d90ada418207ac0f501a51456123884485ab18a457a4277879209dc16a451381a217ba27dc7ad0fe619f21dbc31926250e8e31482c1861a205c7ca424984923e1a01bc0372675094e56b8b3283ff14c40ff8e3c84031f943cd87e30d6a1f743ac910109f507fe29881ff2116134a0ffc0e90a6207fc6b484d283ff17c428a82970746006419681e305fa187412985310c823e64791929d0fba1f6c1db87a10e4e1cbc90a85fd16ca0a94a2b9387275e3cac29d891f058208040ff804d01f6144c2e887bf0dd61aa44178905100e23c230ec515052e03a419680190a6232ac257805f1aba028459943a38a6219ac00c83a30afd145629884d383ea0062191c23325363a8c3148322898308cc19143bd861a05da1aac22b01a503a629880e884f700d40c1411da30a36e43cf40e981d209ec42281e309a6262432393af139e19bc79587dd0a2614546f4897313a6273443a884503c6191c33787dd0e4e0a9440682b9009a1f6c79087e30d6a1ae448f85af084a0f6c11985b913ae1a3464185f50982130c17f83bd13ee3f0439e811d06a9134e13d884503c6134c32393af139e0e8c41d44d384f62622074c27b133e09ec43a84d304f61e9c4c48647054a21140f186b9123e149c795866f0a2614543ee87e3101a25cc4e9861d1bd21ad40388d0107b601344e485b913ae04747918c83282617d435381ab05fe0ea407486d689a7134c13d88759312191c41dc84503c63cac28889d089a721142d587a71c4e36442ea81f51b360a5c1168d5d0a5e3eec011838d2222129c9d184d305de43ea3d3c27b108a078c9d789ce8e2f16e421243a38baa10940fa427b912221140f1827b023226c49d789a907b625ba13dc89104f621140f183a30e2e191c9d7887f0cde3cac3f185110d6a282c50089fb0cba0c347cb869b1ac2281a38bc84503c6266c4c793af132625b432e830d07b63e5c34d8995132e16e44469214874721140f183a30c8e221443a88448747078c4cd8eef131a19141d191cf13290e8e038896c84f721140f1827b02320e8c3d388ec8747191c3378f2b0fba144438b427b908a078c47b83a3130a26c4323883b275e09ec4d448f7908a078c4768647275e19bc3ee82a113c225d41ed89e891db262c29a898e87471e9c32393af074619bc3ee82a10a5627821d1c3a313d11e9e4cd898b06a214ec3d38adb0ee233044c648918c8221140f1887f110b3cac28889c090ff21140f193af12e226fc6888e3c90eb01c40fa486d8bae1fa2010c4c5004121263228890908b00644ce4841825e301a41dc9a11122268a41bc5ab1c4e075c882482185fa1b7213bc5ab01a209dc7d0408381060cba33ed361083e48da295c30d0cf90b2e29882ca826b14ac09a47e7812240a23aec4af1fd11cae0608f948da333bc9694619894e142a110c0e70441180e14b8db68603066468e4019802604bc00c427b89aa01ca0bbc2331d864e5a093c5170041006600986d1060200640bb827b0fce186452c88f718fa32140f485110c064ebc813903118de32043238457024e2d6a30cce190c3220ec41b8a7f15061cac22e8f7d14dd1cae33987e30fca1ad43cd84fa8c33386425881e90e56144490a90311e561e9c3d484570c3219143ae872d0572046c80e9151227e0d3c65f8cd1296e331a395ce1903d233dc67f83bb0e56046c7be8ccf1db240b467347e799e204ac7be90471db233240b58cdc84f7006418086d10fce094e12981e904f631f46348c8508be3ca213dc1e904f614448188f2b192a191c42d8b6a84f733dc29a8cb282ef1b444e34019904209ec0098177003109ee3688a4d10421f9c18086d103d209ec64285111e56191ca398b5a84f712bc13d8cb30a2248543958f2b0f3e046c30b877f1db2063ca0a8c9c84f70d4415081db0a761f7422b87a90cde3524396861907720ae413d811b012e4342410c7e706021b44410896b03d2282c288872b1e56046c322921713e520863f386d112d607a44eb89e906a2472c323947313351f9e368801318950c0600c91c7052e0c023e6c5af238e346459a808f16660922368c0131c7a1b4400c85b3166a481459991108e6b08cc4f28a512026007c01190790dda18cc9c7913a8da31b4418046ed871a2862368c0191236088c14b86d11f321f743d091c70f9a4f5439a86ed13a24d7c4ae46ed9f321f743da86411382144487490270dd91f367cc87dd0f42004c39a896503d2485429d89d106a2278a39ac01313790a863d082a08e2f278c4b4835103d237a2368c3010da20062376c38312c51b4690282970b66444417e8f230b7214bc59940718c7a01c22feca7914a614d453142498466092417b441b8b721b72180c0131c790aae14b8d0c80e316bc8ba4019a8e6004c038801912e2386471e425394d2) (ReplayFast.packedGroup 6 0xa3c62e864d054a2b141248e45152230543b78c3307b236aa124c329188e0a3c46e81ab0492115c2388c150ede523a124c4af0c7235248bb860f1bb613ac1968b3302f62eea014cac5174e0bf446e89c300520bdc2ea8c5517e6062412445d5851e31742ea8b4f13860bf401482f702f630cc0b58329188e300c152864d0a220e0c31081ab0d560f6460a87a589623912355d4751dd918861ef84c5215d00a61948c47051e31742ea8b4f174e270c60182fd149207a4152864d044608cc62a80291ed63052014c511238a1e7c3d586ab21d20f641c08029186517565d3859185c651b2194c591065251b45d3432986520a045d38591065d0ca65628591169e2e9c2b98c4f051e1e941948a490baa080c31084531d5118865a785910ae6188475e47a5969e16441478573189e175439885e71dba4c2c67e8a488e630f447c946218406313a30ac64d057e1cc47c045d58b7239ec5e0459185ce2e9a293c5b515890a3e6ea8ba684fb17347e241ab9736149ca238b9b03560b845a141ab9736149c13e8c1f061a164455c85cd051e43940d582e7184d06ae13e8c1f0a4e2e6c1868ab90b9a308c2c88c25035630847ee8a3e851f308c6128b9b0a4e06ac6108281051e3f1482b8655184d17361e881768b232ae4293908b1735149e4db852704fa307c29bc57700c9149e55c8527136e09f460f903304fa307c4db8bc3183630a46128c1d17ee50a41e88c228a4f06ac2c0428382324ff47d8427d835614c40978c291842143c13e8c23147e07a429b879f0f262d045a1811d8552047213ecb9b04fa309c0ff917d157109f613e8c250b5614c445e9065157207f62d58233052e246c7c38fa7261200dc02d8f5324fa07f213ec53120e606ae0d58ab9050618e45cd89b704fa308c29385af0f9a3a4c23ec0370dd909f65cd81ab183e04bc614827d184a28fc4db8bf703d211f42dc89cf191a18845a1838107060e5432682a5183636ac1ea8afa850706ac13e8995184909f60d5812f1852307c23e85b90baa308c2ba8c270c82258c791866f05fa1f743da949f044617320d5c47d0b721e942b98c2703561f143e387b50fbe19bc7cc86151852177c61193fd0b2106ae23e85b90f4a28fc2b98c270ae2309448985670cca0aec28f88bb116e17dc2fa8283050a1f3c6148f25190606ac13e47cf8f4a40245cd47a5957215c46128b430c7611f42dc85b50ae6309c90c87e30d6a26dc57a8bf71a2e307223ec47d084a2ae223eca3f184611f43e78c1f025e14440f48c2925da1e923e7c57108f91e962ba8c2688fb2e6c6128c2313360a04142828313a22d0c15289d3183e04bc28881e926be30a43cf87a50b7a19344db8f210f9e1a1c64683d508fa12d48948c1a93a715cc61389d321da30a24e9c5bd27563c8a4e8cb9b117622dc15d930d185216f44e78c1f0ae6309c7cc8f2319061f8c0d586b504fa17d24e7c1e9263a3bea4cdcb9b184630948768c290b7a403c2fb8c270f8a1e849af8573183d265661385f11c79264e2bb8993002626524c9c577132626560b289889327264c105c1650aee01942d8863b2746082c93c8982932705942b889930fc61ec42bb8065012a26fc4ad89c712e207c44cd82a91c7226544c3838b168227024cdc2f522163b549fa4995930605942bb8065041649e24c9c66f1f32190c629498382ca15dc03289710aee26544c9898302ca15dc0328d070232266c2c4896c939b181c11d83389337264c68381190aee059403280c7018a0e3401a8997846644624cad11105d1264e0b28577131301944e2498382ca15dc03280130aee27121c9c57700ca16c41058c7b1e661e8a105c53f04160e4c01a8183018a16244b68e9127e925b62d88e7b0466181c12843938dda0e4a3c8c1f103de00e224ac4a70932141a0b2c96d225a260c0e885470a42175c4b98d130caa1e44330862f1a46025431d816512ce125417490cd09fe134494d820a892b259c6898655225a3e5c33082150bae1e4469184950a02128a24accd909ca446c24a847925a64bfc725416583a208ec1668f9b03e6009c1c693d31d22137c26884791e9e05241748164930725b429087910b6218ec2a58cf522cd25ce2d889730a963cbc85f861292e74104821861292db4fd41c8848d281525ae6288c5f0b96315a4b4c57122c125960838fed1aed258e0ff811892bf07a4509420b9f360e32013c96302da257c01385d70baa082a013c9650956009a4b2c96302da2fa40fa4963895e009a2afc4410abd257e2bb81f492bb0c34124817689f3210c275442da27618cc50c436d87ae192425e84591b4a174442f87f30fea1fe43b587750f36460c21684f9009a1f4c1b68ca692af04ac7ea494b888a11040ea424b9ede092c79a492d87363cec41549138aca0df247bc3a5072a1f62476c6e70e8a10a41d98d8d257d239e021807d22e2037c73b403380660752218c5df0861226683f838e912349c41c742cb825e312c1658c06911b49c41c642398472060c9f54885818e0f3233cc65b0cf121fe75983b31d7521d627185e71782354c78340218a2e008209ac22f026915862da91e7041e15840638dbc907728fc25b8a40902f16f460045258b6a14940f7854a8a7b18c44f6897886bb198431d853d06b920361dd8bfc8f9312dc5c4435b895a11cc652897906b6104a3d3d0231a52))) (q (q (ReplayFast.packedGroup 6 0x3acc0fb8e0f1ce60874043806f139e3adc1d480d5033e01fc4ef86d90dae1d7c2b18709077e37641cb839b01e23ad47588ea900ae282a03fc21d139e3adc1d482211bb203c4754825d04b23abc753807f0ec21d4c365809d1d6a0cdc1cb8d3513a902764e78eb701aa0274352c39b25be0cf4758407f939e3adc06a8d9f077e0f141cb85f100fe3ad2110c0d5007a158c3668098843b273c75b83a901aa3af410e8ea901e2376411085c99d6a0e5c35283be84433af410e8ea901e23764739806f139e3adc11085c90e1e1a962b187628b9308747548e73033e03c46ec89cf1d6e0ea406a85c50b9224b475885630f1a133423d8f328ac71b046cc42219bb239cc04389cf1d6e277c35e8d98843b021c03789cf1d6e097c2f982211ce507de05d8eb300de3aec4e78eb701da3aa473985631d6a02340fb8ebd04be17cc11041f79d6a0cdc73980ed1d5203ac6ec806f139e3adc75d85b9043a07dc758421d8752010c47b839524ee1d8c3b08cfb043a1d043a9825906ae3bec16341f79d6a0234739819f01da3aa40758dd900de273c75b80c703ee3a9c12c86a5044215342f88ced0bd241f409741f780ba39cc07680eb139e3adc3c7807b048207da03dcdd9127a01ec745478f833e035480245639ce6067c0768ea900de273c75b83a901aa158c35e86c70d821d143b38e990f1e3f7c753833125be3af22b1ce73033e03b4754806f139e3adc1d480d51b3e27441e28fdf0be23af403f8ea71d3228743a4878e80ff4b7c03f856324e1287673980eb1bb20024647478f939e3adc0768ea91fbe3af41d480d50b360f142f88e73033e03ac6ec80c51b3e0dbc3de841d0852153471f807f19da3a9c3418d850f1e133423d8a37071a18dc01a86610291274673980eb1bb2273c75b80d50ec61d2450f80ed1d5203ac6ec89cf1d6e367c12e825f04b23abc75e8ea70b3e0e3c19892710f7a1a4c2a68d2a81773aec51089d11d6a0d0c05d8e0f01da287205dcebb1442274475a8343017637640788a1d9d52097c12c8ebd25be3a9a05dc9d11d6a02ec4e78eb7075203546cc86bd0d8e1e243b383bf07363d3450e8eb093a3273c75b83a914461d8c3b086c10ea6289c75480ed01e227447074a27939e3adc12e825f04b23abc75e8ea70cda3b5c23f89d49447273c75b80d5077e0e5c1ca8e0f1d6203b4754825f0df528864e78eb71d760ea40008e0f01d603b46ec8ea914423f7c36f8ebd1d6a1c6c47b8eb09443376473989cf1d6e035450fc0690ec61d7c36089df000601f236fcf4d139e3adc06a8d9f078a3f7c2f88ebd0aca166c1bf90c519d900064e78eb71d760ea406a8087000238fc03581a90daa1b7c3af8739077e0e6c1cb8eb11d6a3d3450ec47b0996285620e90e28003000473946fb8e363af2336c71b1d61000604389cf1d6e3aec1d486fb083a28544ef8001208a19b475a4a15939e3adc06a875f077e0e5c45bd0451d691bee75d819f010e273c75b83a901aa22dc36a90ad0ebe11ec1df83970df522de4e788b7118610f428446fb9e9a3ad22f5cfe31d390e1e0788ea900de273c75b83a71ce603ac7078087140e1b241068eaf0da61d9c39d87150d96015c06a8a150df63aec50e8eb5066e368c1c3847b0b0a4bec2f584ed0be23d0250ec0f11d5239cc0758e0f010e083475780d51b3e0d247538259142f1b5c0cd89f782a638fa37dce73033e27da1a4c59f05d60d2409c86fa942b273c75b83971d6a282e19e92df071e0d8c75385850a8e46847454a0780ae28041cb8eb5067a3e741b0840f1c51280673f89fb82b238a24fbc0eb1c1e39cc0788ea901aa05647148f9d13af275c36749f58e363aca4f6d03b1cbd27967488e5e93c314c409749d78e0606ea4eac2ef1cbd274e476814f1c7d27466cc8dd8939f03cc0778e0f1ce6376401e8c8f0d7e1b2c0798dd901de393470749c39c52103c24349b78dfa0384837499b82f640924cac5ed224617a246ec19d0da922f66798dbc827b088c86740cf8c6604f417580ce917708ac12844538b5e08cc36e861f1d864b8c67684531b791f3e2d7910b046618cc6f047c99ab62d8a3d5c8ff0af51dbe06f8fb88d573c1c6268e4e8c4315dc097460f8ca219245ca45279d8e3b8410d8df8890f151c1af43b5883e0ed216ec4bd05ba36921dac82d0e961df4231437581fa022403783b504be02fc37c905b02e10ca63678f1085830f7c3e4428f9632023c0fd4249a10e0dd477885531d61069623f81a48327017c0f9402994d60cb200dcba70326317409780291386316c601801b04922d3c323830d0cde1f743c08ac507a22f0c1968c551afe30cc7ae82f70706121a124c19318ba04bc0148c5b1386006c46e866127f60aa41cf82c1220643642c041938052316c71e89c30c76064c2938af48327270c1478c3f18062e9c0148c5b1f321f743938249138631540b68329186612ac0c943299f321f743da878109720e0c94e9249225e0bf430d816b27020bda0c9c1e3138623740bd91bd17762d3c9c38b3302360bdc7f98192851f0f4456242498052004c62d4029851e31741248c3f00520ca462389c30c1e06ac7ec87f30ed6300ca538c151ed62e9a307c859174d09264e18ba7095e16445a7824917e62b122eac4af0c7235248bb860f1bb613ac1968b3302f603bc0c842498652311c62a8511095e) (ReplayFast.packedGroup 6 0x423a04ec0050012031408882a9029100264e78eb7083a0024758809d1bb245c435e86c30e8a1b9c3818da11d6610dc2238eb91c7e02fc75781a71ce613d4910409d80123ac44e78eb701aa03ac04e8e0f1ce63acc21b84471d7238fc27a81710d9e1c0c6a5409d80123ac40758e0f0092273c75b839b083a36843a386cb01b500264e78eb700120eac1d389f51d79002620e8005139e3adc004809d1d7210dc21d8eb31c7e04e46ec8f8f1e8e02ea09cceb301aa03c47548e73033615ac12f8386813b027422b80050c5e18d406080570272114419d8e38827303ac7078057083a00144e78eb70182111c759814b1c52011477b8eb5067a38e204ec009083a00144e78eb71bb239cc09c8e3f088e3acc7c787031262066404e4139939e3adc739819b044a02fe20e8005017735c404ec2ed1cbd00267398eaf083a03540ce809d1bb203c4754832704ba002475c843708763acc2b58e3e801302746ec80f11d5209740ce80091c1e273c75b84f5010e222c6e8409d833a00247078087000a273c75b80d500d200f403f8eb909ea323c35e86c30daa1c0c1318d7505e2397a004c9cf1d6e035407580ed1bb23aa4739819d00fe3ae40048003069101fe21b82211d65002627a8de2800b273c75b80d500fe027475c80bf1bb239cc27a81c1017600140048c8f1d5e1b0c0ce8dfe8177367c1d583a7074a3af47598eb5088211149364009838207dc70780bb1d62017404e8eb9017e376473989cf1d6e13d40768ea900fe367c00286f10be217cc75e907723b604e2002c1c1083a02ec7588e73017e376403f89cf1d6e03046cf803f008238a474580051d7a00247598d4d1c7e11242218964801302ec3364005800a002400181c1083a027475c81f71c1e39cc4e78eb709ea03b4754807f04be3f7c96387631c7e1d24223836f1d65070605d8eb1013a3ae405f8dd903ee383c73989cf1d6e13d40768ea900d201fc06a80c50182367c10e8eb3074e070475e825f0be63f7c48486f10ebe38fc001803f0082083436a92ff1c523a2c7578199020e0b4c72f8fed1aee125c41c41c1939e3adc10e8eb3074e07dc707809d1d7202fc6ec8e7301da3aa403f81c1191e000c1a4828d1d5d0d26034819d041a26da0e0c9cf1d6e027475c8e7309ea01fc06a86c30e060a340e08eae851b1a5c356861914f9087605d90e31d6102ee04e8eb9017e37640fb8e0f1ce6273c75b84f501da3aa403f80bb11ce1b0c36387030ece23dc75a86df017a48820fbce73017e376401e809d1d7201fc4e78eb709ea323c35f86c30d961c0c6ba8e5f03ee3ac410e8397051907de05f8dd9007a323c35f86cb02e3273c8388eb6817f03ac70789cf1d6e02fc758839b013a3ae473984f501aa41c436786d30e061d9c1df80bd126102fe05f8eb300fe367c19d855f1e8902fe0758e0f1ce6027475c807f139e3adc06a80bf1d620d241cb8eb5067a3ccc357847b1cbe06641ba880f02e238a408181f686eb13d43798fbe8693273c75b83a71ce603ac707809d1d72381c3b187610e921b2c73f8e2901b600241b78301884607de0a58e3e81b703ac10e8e0e817f39cc0758e0f139e3adc1cd8e070ec61d243a088290aa238fc0a58e28813b01fc04e8eb303ee383c1a480bf1d62273c75b839b1ce603c475480db1d7a102c3f040db80de273c75b83a707360c0475780d501b64bec35684ed083a0efc79c8da0860339cc0788ea9010e08343648a0081b701244e78eb707360ccc23d80db1cbe126475a8ed71d021d5420e8741086627841ab40db939e3adc1cd8e73060203f44fd40bf869239cc0788ea903ee383c04389cf1d6e027475983a700de01fc06a805701b60e5c75a833d1e661abc1b0847b1cbe103c0cc8e29101e0dd437c8ebd017e1a947f740db869203c475481f71c1e273c75b809d1d660f1474580db0da61d9c3f08387870e3af21e2c34903ee383c04e8eb300fe367c1e284330a8e04ba219ce73139e3adc1d380d5211e13b41df840b8ec21b2c50043c580ae10e42198fed0c6e15041b1434980fe027475981f71ce605be7078dd9007a273c75b83a701aa158c11086cd0dee1c043b1906b1d6205bc1df8d75072e0d0672f828d9c823ad20b7c9cf1d6e13b488e847b043a0e5c75a84991cbe06640b7421d81aa026a0fbc09d00fe273c75b80d501d603b46ec80bb1d6207dc03d807d007e270a0fbc9cf1d6e01fc04e8eb301763ac41d380d50d7a1b1436387230ece07dc10e83c48443107421d8d4d1c7d087627687450e2a017473980ed1d5203ac4e78eb7074e01bc06280c10036071c757821d1d7a2c441108eb51ade151c009857717e108863a283811bee0d042a6828d086a3ff42a3893c843b282c34b8eb5211e107440a41f78e8a01fc04e80eb01763ac473980ed1d5237644e78eb71d660e9c0378d9f0be217cc75e81c71d5e41dc2a681392006102c8ab8eb4838f0bf41068327111d02ee73980ed1d5203ac6ec89cf1d6e3acc1d3806f01aa031c0218fb500fa153435e86c70d821cec3b380bb0be217cc75e90770bd23abc2c2819d038e0b1c753859f1d6902ee4e78eb70e8a368420e8e7301da3aa41d3806f01aa367c0a183c51d6a13b46bc8e5f0112066410689291d323abc75e83491d4d027603f8d9f086e15a41be407f80fe273c75b8ebb09e639ca03fcebb0176)) (q (ReplayFast.packedGroup 6 0x5646ec80411a4a3ac40828eb680ff040c0ac8dd900823ac403f8eb7017e04168358e0e817f061472f819902b202fa03fc07f020600040ac8dd901be042c082818b0796346c832410580823ac408181591bb2010c082410b80823ac408181591bb2010c0c281059c1e427c000839919b222147dd8eb480ff040c0208eb1022211e40ac8e731bb204142f8804301be000403e86c70ece070403f870f1d7504160208eb1020604440ac8dd9008639cc06f814f1c7e11e420e8457023601f435e86bf0dce1cfc3f587c1002a04142c1853106b210141e587711d6e1f9478e8e3a82073ae40888103197601047588eb902160444081916325a61fb40ff84be82173ae40888103021632ec9018658821704440208103037e3ac475c8dd900864b4c20e8d9f0cb21f5c29285b51c1e4a340478059048a34bc75480e100fa1af43a285810a9a198c08583731aee0ddc759410380023cfc08191ef040a3a0c27441039d7647bc79f866b1d7239cc0208eb1000213c41da8eb3208a3ad40818dd91aa611ec50d81c08207052c71f84210355010609c8eb3038e010475c81031d76107c0d54103808204440e38eb925a604e475981ab060219e4251404182b2376408881c71ce6037c0a78e3f08f2115c09c8eb300de01841a7811b1b3e32c41af8331067a3ad404683ad03a63adc6a684290856109c2bb879908121da43bf84870cea3a2c85880411ca60a8c35e86bf24521d1439d81cb0f7a1a9c28b8103090a0e220e9c5770795071e09c8eb3000210740e381591bb2053c7398e3f1a9a07020e3c41d1d7205446ec81391d6604440008cb1067a3ad403d88151c1e1d2c86f81850e0639cc72f8199126207061e68eb682a301840008f3c8217042c0888d9f0a3e3894636865725a621ba09cc111022b01848344111822204ac4dd411182723acc08a833b082210340758eb7037e376407181111d72054471f8d9f09de3aec1bd8f4506f210740e08e5f1ae23d1c3618d991ca6383c745808f129634120e0c061012204246d94115837e37640758eb702223ae409c8eb307f63ac408a91710d8e1d9c361877d08c223dc20e88b6837f00041024171829637620a8c1111d7203ac75b81391d6606fc75d84ef0256052c0b88dd902a241120dfd0b71dfa3d2a0b8ceb51d763654615937110e105460888eb901d63adc09c8eb307f610742238ebb09de11843bd8e730e021b8a09cc1111d7203ac75b815102720f9c0888eb901d63adc1b58e3f089a114425a86670cbe39cc27a890918862d1c17f816f854a18520a8c115027210740888eb901d63adc1fd846102961df47c78dd88273044475c80eb1d6e06ac20f84231d7638fc0da90851ce613d4464813909d212a4097866107d104e61db84e2822b13d4739411188d2103c75880eb1d6e0fec08a8eb302b241146ec8eb5008645c41ca8335022104562078eb101d63adc1fd8001066604ac0ac8d251bb2383c02191710736044691686be81d700041e640d59ae2397a03dd0111b31002606e8dc4800b0e6c34740018002383c0758dd901da3aa40048ebb1ce6273c75b80d500f60014753407b833e13cc1d48dff1b0900160008e0f01d6376403480ed1d52002475d8e73033e273c75b84f307520014319862f0c6a03546cf83fd05d6397c75780891c5d00060048ebb1ce6067c4e78eb709e60ea406a800102a20efa000c9cf1d6e0e6c7588001139e3adc1cb80479e663ad2000c47b1ce6011c70789cf1d6e002475d83a9000a0354279819f00023abc0888e3f022a3ac403d80091d76107421490e31d6504561cd8f6720e100060048ebb033e273c75b84f3008e383c06a81bd00123aec0cf89cf1d6e13cc04383a901aa1bf438287890ece133438783bf0d061a142f883971d7a298475a859f04c6000436a806f1d65011e4e78eb700123aec1d4800501aa03ac0768dd91d5239cc03484f3008e044475781bf038e1bf2088c19f059e107403dc4cb0e721c140de4047939e3adc0048ebb1ce613cc0768ea901d6376406a8e3f1a961c0437e87050d8223b43b388e71d663f7c37d8eb0801300140048e73013a011c758807b017d036e23d8ed6817f37640218ec880f7011c7588005001239cc04e89cf1d6e03540758e0f13ae41c2023c005001239cc04e89cf1d6e035403d8dd901e203ac7548e0f010e011c75c89071d6601bc1d380bf02b238a402280990d92071c36a8eaf04be07ec75e40bf9ce601ec6ec80eb1c1e011c75c80f11d52002400289cf1d6e02fc16782ed1c7e397c8258a06817f0c9c4ce404780f637640758e0f000a0024739809d139e3adc49887050ece02fc023833b067a3acc75a83971c0d02fe4e78eb71ce60014004809d09ea01ec6ec80eb2182383a04ec19d03363abc1678e3e808f03ac70780050c5e18d40608d9f008e01147458e290216362a03dc079013a01ec0b340bb856a397a03dce73013a38fc0cd807900d200144e78eb701aa241c75983a702de03b402e8ea900f61b0474c8ea703ba02ec04680891d6a397c08a89dc8177001403c8e73120e3acc0b780ed1d5201a404e8e3f0336273c75b83a701aa017403d86c11d323a9c05d82eb1d5d01ee03c8005139e3adc03d81d3235102ee03c8e73120e3acc0b780ed1d52273c75b83a7013a38fc0cd80690012083435e86fd00f648842a384ed025e) (q (ReplayFast.packedGroup 6 0x13b475b8eb10082018403d81971d6213b475b803d1c52411475a808d074a0e54739815301ce420471f8e0f00d6432c2578d4b1f72326c37f87050ea61d9c16383c30b0a16fc2f88a351d7901860208eb109da3adc739806100f7376402388b680c341144fb8eb11d6e3ad41ca83a5011a039c276803d1c520004035819b2102383c0478fb900b3095c0694047a2e23fec47b40419d623adc75c803d1c5210048228eb5072a2fd201ec0611d66011c01e804100b201ec2568ea108260fac7a2407b80fe38fc083814b00f6376202cc0611d6600f475c804109da1b0c3be809b1e8a1074231804700b201fc71f804100c23acc7a28ea1020e4bdc422409b80c23acc023803d00b201041a291731bdd01fe05f80611d66000402c8035013601fa05fc13300c23acc023803d00b201046cf80bf1bb2014c09884ad1d42104c3168635038502fe01e810280f701646cc83651c1d010e0218c8e80c3011c01e8eb900b20104276806107f612b4209810d00f638fc2118dfb0ef21d1437388ed102a35c475d89e51d6901ee0208061008e00f477e8eb100b213b400093711ce6397c0a58dd90086037c03e86c30e0635d403f4061808e3ac402c80011a4a383c0308eb500f638fc0a586f51bb101ee0308eb5075a000402c8d251c1e011c758839900920ccc01e8eb9008213b421190871d021d1c3a5847b0e7e3d1c3be83571ae2118c72f80e9028234a2030c00100b23494707836b007a3ae402084ed00f638fc211806110fe39cc05f90f51cbd02fe6e08d7480f700f475c80471d6201640a58dd91b321af43a2882d1d761a540df406180b200f475c80471d6201042768423210e1d2c7a3877d1ae2118c72f884502124bda023c04100c2129c05f8eb300f6011a05fc0610822016405f872480f7016400090df1c1e010401e8eb909da0eb403d80f91bb101ee1d680590002018486f8e0f007a3ae40208d9900f61b1c20f87671d76044427f8eb680c300f475c8059008213b400080d51d6601bc08a8eb721c2383c04380611d6a0eb40858dd91b32035c03d86bd0d86107420f84230e063aec71f81b51ce6128c6ba8e5f0122034c18a825711ba3aba085c0d51d66018475a83ad00b2045475b90e11c1e00f475c804109da03e60a58e3f1ce603640854061807a045475b8f2f1bb201648708e0f01aa3acc0308eb91b321af436186e70e061df407c83fb0262041c0848e3f1cbe108c6b840f9807a3ae402c804109da37ec2308e3f083e041c07c8eba822b00f41dc850b0081044602084ed01c6061408883be81ab00f475c8059008213b419d80bf022a3764392814b07f638fc2ae81370a1211840d587791b5e133c3738d2901a9045608a8eb7026f01840008150822b061470780bf0676018402c8041022a0e5c75a8095197a3cc4392906708ca3d1208acd990d8e1d9c361870301ae016402084ed077e0ea41d28ebb1d6a03e6748814f1cbd02fe05f81851c1d02fe19d809b820e38fc0848e5f034203e402084ed0aba04dc3758701029d00f605f803d1d62103c08a403d808205646ec81851c1e13b404d8eb70a0239cc75d819f038e3ad4910803d07321bfc36592b8813702fc0ac8dd901360ea41d28ebb21de3ad20e3c0bf008211b4822418580020164692413ba1de3aea05fc1591bb23acc05f8eb7074e026c758840f01363ac40718059008213b400090df1962383c19e85c8817f016405f8eb1081e36fa05fc0411ce6140475d81591bb2037c759804300fa274c35e409b80b2010427680bf22e23fec3ec4059808213b404d8e0f030a39cc72f819902763ac402c8eb701ce06f438086c122e237640e381591d71071e0208059095e115c285416781be378a02cc09b1c1e016402080011b3e029c96b8001079d04ee04d8e0f1ce6061472f819900b2010400081c702ce04ec0e5cf2f1bb104ee27680df037a1c0438186c10276394c745413b9dd2367c09d824104963aa4753887f1b09071e00081c7217a37620e3c09b1c1e39cc0c28e5f033201042768eb701ce06f438086c10002367c7298e8b1f662bd2082c0d71b3204143618dc71d75026e04d81718fae37620b3c4af02a340bca0583ce8217066c6a5842302161bf204dc09b02a23ac209ccebd04be3aa204dc09b01b239ca04dc04101363ae409c8e3f02b213b46ec8e731a96158c38041398272026e0b38e3f013605c40dfce5f008213b46cc86c30e06053e6ba8e72817b3d34225409b82ce38fc1a7804109da00046cf81ad1ce6026c759814f07360e6475b8eb51f76052c6ec87ff1b323aec35e86c31e6a12643a28703072206f411a8599017a4f64124841d2109053e024814f02e1026e7398091009201042768001037e026c36486cf0e761c0c0de80bd033e067475d8eaf24de14a458c8eb5247a09820dfc39b0395059e0b3841d08463acc020804909da071c04d81bf0d9d071e1cc88b682cf010402481c70e961b3c0b3907101363acc0e5ceb707323ad49ce8f4d008200046cf907f079d071e02084ed037f1c0c0c5cd4b1ce5059e199804909da0dbc05e90c11ce5053e6cc80d71fd504e60a78eb882230e5c707410b8e8a1b9c1b78015026d04160738d990d7e1b0c3658703236e35d41a0410380f2059a06dcd7903623ad406d84e4817f00041cd807f9a4a383a020ce7300020f34081807f0002) (ReplayFast.packedGroup 6 0x13941c881b71d5e1c34753859f23aa3af4754826b0be60a2a053c0d51d6e018c75880b11ce600f471491710d7a1bcc05384ed1af227b2053c0d51d6e018c75891710d861c0c1d3806f016239cc073809500020184069825701b6397c24c86af09d60e44011834b0bc6340405340db811206643b740b19ce6035475b80e71d76067c27981bd0dfa02c404b80631d621c0436091711bb21d2475d807b1b41035e86592d7087d0356739803b0002367c04d83431e9a03748c440b1883a018c758803b0e8a1b9c6d08eb3086e045475d4097a08a3aca031c0631c1e001401d80631c1e0414822810c80c7017400080a523c60cf41b090591add00ee01e80971c1e018c028803b01aa036c758403b81623aec75c8eb3083e00f4714803b1cbe03f404b8e0f00fe3ac408881aa80c702c475d83811bb2018c06f8e72816302c475880d59ce600f47148eb90076397c07e905f0dca041a058c0971c1e00046cf91e319ea0da4a17403b80763adc75c80d51d7612647998eb1007a38a40588e3f01f6417c370874510523d3475940b181aa3aec04b8e0f0d2a3a2404b8e0f00a23ae401d8eb701aa3aec73984f50932043c7998eb1007a38a420081b1012a000421f838d24de0e441988eb3118a02c42f1841d09d5035601d8eb7012e383c75c8381007a38a427780d71ce6067c07c80e7037a1c04375882f1c7e06b408780950002034c06a838e81af376407180628077038424d8d9f0002025c70780d71d763ae4081803b219643847398dd90ffe3ac2081c0e1092600f48a88001012e383c75c8e291f76040c05292fd21c216240118eb1108a0e3c2008bf313cd040e0708d9f0002025c70780d71d763ae404a838102f239cc0cf80f9071e03546ec80df00c503562c2825700a210fc01c822d038a08c4753822918ce035207cc4f1007a38a4198833d06863ac47598401083e02c2070cd9f0002025c70780d71d763ae401e8e291e663d341c68eb11d660cc473984011a71035e04a849903621abc1c880230a5a029c2d78d011e6a178c27340979d7200f47148001012e011473980d901ae001475d80e11cbe12640d88f331f763ac420080f91c7e3ebc2768ed51af2197c6e140f989321a541c8823521a23b543f783d281c339cc08386e501f1035e1c080d7007a3ae40008d9f01b2067c2788005037a040c3808eb10e9220b40708eb281af376406b806281c30d0c7a683cf01bb22641e640639d723ad404a803d1c52376401f80690002018c75b84ef075201f435e86c30e8a1b9c3a8877d105e38fc06e8eb1080220b42308eb3083a4e747a6837f0b0a11ec8a8854d0aca02ec75e80d304ae174c264804111fa1b5206eceb900c63adc2778dd9075200f4714803f00fa1b1c3b383bf0d7a1b9c4178e3f0d861df437885f1012a01a40008f3308f6454405d80d304ae1fc472f810f06be51a406e887d1d66004c20f8462817700f471481ad017639ca031c001079a376400080e100c60f3a070c4ed1d7200f4714803f1d62100403e86bd0d861d143be882d08c23acc20e904480c737640318e8b0be218443028ea9127a3af4070825f05120f1a031c0011b3e151c031860b02421a02031c54700c600f41af8e3720ce25e46aa858282430f34256835e800b00140b840dd8036036c1af90450776018c20e801308c50016098800481b70cf495d8f4c802b001473981531c7e066c75b803d1c52241c09b8ebb208a13cc75a83972101001675b8eb120e21b2439d906b1bb20e6c01e8e29008a025c0a08eb9000a0fec1ff801501ba3acc09b8041208a06ac75a8ed717f626cc25b818d01b63aea06ed0710d9a1d043a486c90736021c03783331b4220ac1ab86a30c9e0794153874e802b00f471480fb13ed001683886cd0dca03740228005002a04820a0d0710d9a1b9406e840120be00540024009874e002209bc03d1c52011421b843d1d7638fc08a80fb0dd21b2c7d6907102423ac41fd805720d100261cd80088263000485e4115807a38a420e843d039e38fa088c111000200f408a411188d2455a082c33d083a00f4714810521de10f475d8e3f03522db47a386c31b3204446ec4105820a3adc086c09b1ce504160828dd908d20432082c0dd1d660e9c01e8e29008a0cf420e807d0d7a1d141b78015026238fc21d8ebb1ce613cc08241319f1e3d1c6b892bf1cbe1abc75d4115a1be4acc8ab410d867a0432088c05708d20d82086c05706c1042e7378eb281d738fc05f819b007a38a40848eb10732420427680ea8213107471f803d21c6058c759842f206902fe01e8e291d3a3d1c194409b9d6600046cf809b0212376421783cf079a3aec05f8e0f00a2029c96b90ca8213037c08486c30e0600041e684ed0a0206f40cf8eba8213037c01e91ab1c51026e01e8e290136376401f80df1cf2026c6ec80df1cbe066400092c90379026e72f803d00020f34281809b1c1e01440c780a481f300f471480fd1d7203e482f8dd902063ac2083c03d1c521bdc81d40d584e603547544103867a015c95e40f9807a38a406f855b1d623ccc23d82b481ab03940dd40bf89da39cc04383b300de00f47148001033e03647dc81bd04ae1c047dd86eb035a38fc2148b6c813700f471484ed1ce635d482786fe80ff20b4590905e80f7107c21489f71d710106871804080c306d40c58e3e8083))))) (q (q (q (ReplayFast.packedGroup 6 0x675c80010ef200f4714803b1d6a002c00a8eb10062397c20084f1008211846cf841d083e467c7598f4506fa0d149cf400180763ad404680151d62002c1d7819f0056010c6ec83350002367c39d838507320262018c0fd08fe417c958880e80570004015841d00623764085803f80f6002a018c01500f200ac20e8257007a3ac40058001008a3acc7a2803101a600fc0af4045807a38a402680af00fa1af412b803b1d6a0ebc0008fb511da153471f80511d5200fc02286090bda265409740459d7a1714022801a807f00ec75a81ad10e202ea015c0af007a38a400a8eb1009a00ec75a802b1c7e00fc6ec804f00b246ec759405984ae000421e8f4506fa00c48538eaf0aca09ac75e404f807a05a201fc02b1c7e00f4714804f01fa00fc72f404f805638fc0288ea920863a2c05c80af002a3ac4005819f00763ad402c8ea704ca072475e804f0ab21c0c36d4059805638fc0288ea904ae0054758800b007a38a404980591d7a09ac75781b30f963acc03f81531d71016601d8eb500160ebc3598559035a13b40d28e5e80a3000412e825904be3abc7538ebd0126420a015c03d1c523a740288dd9017e00aa028cf470d8602bc01e8e29002a3ac4026807c808b18443028138807f06b4048800100b1005600a8eb900a2397c0488045035a018c01d8eb5001600f4714800100d200fc06f807d0d7a01643854045801600f47148e3f00c2376401f80df00fa1af437388ed008901860288e5f002a3ae401d8eb501d6383c8708189021206ac234846d06be502c1e54051802a3ae4005803b1d6a00f471480fd08fe0ad44078dd90dee1bac0a98e3f257e011674e8a151d650056005819f007a38a427881cb007e059a005cebb002a00ec75a800b075a3acc1d88ebd0082111c4894041807a058a005c00b1d7a0144757819d002a3ae475d803b1d6a023401e8e29000201146ec803f01be323c04e86bf0d86097413186cb0e063aa4006804100c206c470784f51cbe08f475b855b1dd23ac2022c00b1d7a014475780151d7600f4000808f00d6011413180b1001901ae00a8ebb00de3acc0358e3f088e3ae401e8e29216e3d147589275080222c2047cebb002a00f407380d901ca3adc7078ea9011e1acc058c1b502c501160288eaf033a00ec75a808d0dae1b2c0158041807a3c44714400b80a23abc0ce803b1d6a023401e8e2904d6002c75880411c1e011406c8005039602760348fc9191d01060058eb100a23abc13580151d723aec01e80011b3e0104759806f013a3adc7748a2b1e6a0f3204ec19d00763ad404680e709ea3ee2005c0511d5e09ac0ce80151d7200ec75a808d007a38a420080431bb20274005802b0732392204ec03b1d6a02340288eaf033a09ac0218dd9007a38a48318e0f01b20e6404bcdcd0dad010e03480df1f92010a028c015007a05a401e8e29002a3ae404b8eb108023aec01d8eb50002014475e8f891632383c04883991c9203f472f4051807a38a404b8eb1009a3aec0db800100a2361c753803b1d6a099404e8aad0122023c72f818d1c1e1fec1cc83e4813b00ec75a8ea70b1600f471480011b3e3aa48208e8b039241d404cce0f079a035c1e7409780a2072c06f803d1c5200fc75d8c8f0d7e1b2c04b80991c1d025e35e8715036e00046c38ea70076023c58c8d4f247a095c1134051802a3ae475d803b1d6a00f471480011d6e001427a8e0f011e2c6475e80511bb200fc0238c8f0de23ac435e85f300ba1c5475491d514ba3a9c74581c90c490146002802a808342dc0b1402ba0c6383a00acebb00024b0c01e8e291d76025c6ec803f01be01f435e86f3002a3acc0028e0f005638fc0cd80b1036227b2015cebb00a20014707805d011e01040d580151d6600ec75a83ad066e00f471480971bb200fc06f807d0d7a1d141b8864f00de115c04680011b3e06d40588199013a067472f8eaf021e467c58c82d31d7a3fb42a78039038a1a8c07f810120a200aa058c08f00763ad41d6806f011a000402c86d481374754753409782620146000805101360f32028c03b1d6a005475983ad066e0104758809b00a21d8435f809706e201bc0468eb711ce039c1ca81431bb2285c2f8854d007a38a4026803b1d6a095c2e28ebd0bd217b42c2812f0a623e1204dceb100763ad400a8eb3075a13b42808eb701ce0e5402383bf1bb21d9438181531a9638fa04bc04100763ad400a8eb3066e0eb43a387490ec6014427685011d6e039c1ca83be80a300f4714804d00763ad400081c10e7e1d4c1ca8ed706ae11ec298812f09c5010600a8eb300763ad401e8e29083a10ec40a80971c7d0056000803d258610dc4838f45068a00541e08040802b10dc7a28023233a014421b8f45068a008c000803d2586241c23c90791d0e3d2c052815f002a383a028c03d000215cc79e815f036a04bc274403b80760144058813a80a301447078e73000a026c01d40b19ce6067c0288e0f007a38a400280d900760004822841d087a38fc96485ea814f01ac0348e3f00c7054c6ec405181aa3adc73980631d6200ec01e8e290162014420e843708763acc71f83a7210e025e7a48e9c80a3025c058803b007a367c0538dd9219610fc02884fd031e0da424c839080a3029c6ec90cb00a2035475b83a700de02c473980e7007a38a46bc8e5f031e022407e81990956) (ReplayFast.packedGroup 6 0x2be76c818f28f230b2053cba11c7a312400d880d015e029c7b58c0e815f312c326801b1de613dc17e8795157e3c84589868708363112053c459013b21640d5409b897a06ac25a8de70cf90266a398ba0812302642bb809113f902662b880990c86444417e8091131e09d435c9456813327e4048c297065a0c3429b408f8a2e484203fc6550a4501de14888ba80a7014c398407385861cbc3cf403189a200c403980c300ee4e9408c407780ee020c06189ae80ef3b64041803109a2030c2538ea500ee01fc6ca90550a3e3f3c97b85b5108a2ac203bc4a709a23a940188f370bca01cc69b807724c6484c2398bb700fe128424e81af05de189c06986b301de05ec97b824d0b6d01fe01884d100e6197403f86270c6a224203fc03109a201cc03b8a8d012100c604184a71b0200c45db921300fe1602018c4d1104e00c434f8aaf01860c1431685c7035e1fa48cf84a7093a2edc18d8fbb01e64cf2018c07708ee023c01884a709a222cc752807708e636fc97b87a30af100c604784a709a23a9404c8031117d026603b84d1094e18b424e809181220e3a018c4d10d3a00c418281af0fce17a2048c4731bdd023e1f084a709a23a940188305011e12742e38d210fce09bc2cc8af520ca18ec2bc408f82f6189c182803109a2129c250808f04de166457a408f88aa22fa041c4a709a24ca2040c5bd05b901ee2f188c480f33aac26f8bca80470d4428792851a7a1e8427d401d8c7616c49d180231c5a00744e0402f96660c5408c401d80f200bc2b8807b1c5a26d400e89b9137e0af44c3401d9c5a007492a899c80f715dc03280790ae226cc4e389b9122a26fa03cc5770b6218ec57a89c480df172c037402f803a2f22005cc510016000200ec01d09b2008c2b885130b6218ec0478090803b00bc2758083003a16c458f807b0c263aac34b872b0c7616c40118081005e020c2bb85710c2601e434b86910bba4b5c72181d9012f0aa416f4079896a046403c8c5080ff0f24755407997da2f845ec8127177900be00e8571005e3a3c04b807900fd025e01185b109fe0cb4002861280f3181480f402f89aa007403c84d509ae008c2d88b1f005e15c47af402f89ae2c7c71685b10c76034c6de868104f213fc309401d8aee0074017809903e6025a04cc63b25ae202a04bc01311c5024679a861281030204047c63b01064b5c14b899c810718ec2d88af512e102062dc807f8b62184c03dc4ff281501e62bb808e80df145c3998554804701bc03c8081004601ec1c688db0c0a01fc2bb808300ca015402d89ff01ee343c03e896e811f01944b7408380f2008c31d85d711b641fc1c6408180f615dc009808112ce2622040c5210b62152c31d907f225501fe03c807b0a4216c40f8829f0a9501e631d807901ae25b42bb8ac70b6218ec00993a300fd01e603c85770a4216c404089930b4e3fc40098ac6810301e42bb807b0102259c03280ab0b62184c4ff80830a0e129c03f80131389020e07b8b18810301e429085b10c0a0ce446d8ff10e32390c4d240798a4227fc2d8863b25ae01e430288db132609dc83f8e43216a38341c6407980de020403d85b10c26444417e863b0b72259c96b80790aee01f4275850908ae271c7cf89c4810301bc398807b12ce18ec96b852114323e1c696820b014a0aa4547407f9f363fc4982407b967618ec83f807a80f301e459d85210b6201e467989ff00fe39740bf80f5092901fe03c807b8a4216c41c68f330e3227342a540798c7616c457a807b00f201bc1c680230e3202944b640798ae201ec29080790c7616c457a857710da0f2429785b90b3e01fc4c1838d1e660e4c17e82f9006a1c642a58ea105464bdc4b690cb08da058409989c517163c8c8fe8b5280ff129c267850680f7236c302807a80fb0c2c196407b91b627fc03d8daf1a1d01ee31d85210aee16c457a85a70792286405580f701023fc4009898080f318ec2d88af510da14844ff82a90cce18dc81b8dcf0dda15c405590b30b4e236c11b91e70c0a181c2d49471062a03dc02b80550a9501be31d907e80d74f044558cb680d31a0431482f280c705ec255929b0c522c8c5dd8be280c3180417c405d84a20bbc0c84015832234cc077801480b30c342e640538a4228640f781f114060e2c01c405184560c2417b404f85c2020a026c5110299011ea3981fe808b080c0004043a16602f2020d1ef1e7a007c02982db02c500fe255899a807b23344b7403b895e2112018c4d1060a09fc34e402b8c86183a005ce1514ae080c5ac40058d2e395a000ce7300020014707800b00d2048a005c00b00023adc27980e700763ad41d7819f011a3ee40158eb1008200f438d8ebd04be00c4754403d9d6600ec75a83370d821d240008eb701ce00f4714905d007e46ac6ec40418002002c75b84f301ce067c38081bc806300040028e0f00563ac402e8265013500ae00080051c1e002c75b84f300763ad40238122802b28ac80d4001805600f471480151d62013401d8eb500160ebc0cf808d0002383c02080311bb201a47d2404181be048a000c00100560054758803b1d6a002c1d7819f011a00f471480d90732029c04b4031800200ec75a90631c1e054c075400180763ad400a8eb1001600f47148eb9080200c472f800108f601040d6810f26e240740058eb909e212d46068fab0a09)) (q (ReplayFast.packedGroup 6 0x1d2437583710fa6153ca3a4105801a231c076892f096a12dc25c891d288a2552081c00d01da164c7e1881a81db230404e82e7288e022447492a126ad003600686390b263a4c404400d81da253440d84ab127600340b6817b00a22eec081894f2536432431488431705040e4aa810111e503b640d808507ea05ec42e82330f9a44ec5eb805b1c7103460bd84ab010a0224046808701161a043148d6d1ae6349c06892df01da03bc3094101811a021c045913321ed00366ea830d1ace206c0bd8afb07c242a417b869b001a167c70540ff913a22b401888a081fb481404940fb81d2258c066863d09620da40ff8a9c819b07fc0668b9903fe14d45cb40cd83fe19ac65d892703b63032065c03f17624f1478c816b070210b2058c5f5296613da04ac2e105b1024e049809501962d82021c0b10b5e010c7e183bc808702c42d78fc308d218f432f83e701621cd40ea8043095224446d88b02808702c402b82330b5e197c0bb80cd063a37ac2278043085902c607d80b101f6119c020899c81f703ec02b80f9023103ee7be89af01f3511418684e128662ba207bcf1b04f60bda05ec9af01d2269a005c2e90015015e02b80f7055202f46cb83770cce0f9c31e81d523fe4c240ba8406817b365c31e820706f5015e02b84691efa0514154866707ce18f48a08413025a19fc14e8961017a478409240579b2e11a40a280f720ce254c71b833b024a00e402b816081ef0aa4863814508d21d32079c38d0b4d03c607884db274903c607882fb0ae2402c18f854701e623fc44f84b306ba051a079c0f7212603c4079908881ef198430383190d3503ce1928a4e81e30c7c2b880f105520c64a3840f1841e477470840e79ff24292071cdf51d7e086c76f40d196660bd2061c1d72616093a020c2e7008101b610182a50ca2143c0f493110f3e1ea439787930e260afc161855700da087c0d3826b0b860a142b540b984aa01546bd4041a3de3e2c9ab8b6f065e03c4020408381e6039c01e8083179212b431e86810172034403e81b1061614546d440b988ae039c079803d1a16020c5e480c3095a02e4670812d01c618f434084eb1a523b4428a943e81c718f425686811dfa21142a4803706c5030e07980e7007a2f24a238bd101924834275403d81e6039c22b8119007a00c4330832105524ffc1cf87a702561d7201ec0f301ce12b40d5803d01c626c48f98d5101860fac075812906c5038e07980e701c6007400981ef03e216d4649835a81c703cc0738457133a354484a8e3101860d3c31a86450cde2f74322866f2392038c57c8cda81e739c4079901928e6258a079c63b01e603dc07c80fd12ee16d407389ef1396268ca3993a3110e26344f58f8d13e603ec90c40fd81f203cc4ec40f981ce03dc07980f908b618ec4e489a112ea51cc2da888713164e8c4f4921913b62e1c07dc383090503e622d80f313c503de07380f5803a006a079c0e7095e23fc3b640e781ce19ac96940e781ce258c0d5845d187206ac22e80e71e2a0a9432284570026078c33787dd0e4e0ae408d89bb02da207491a80eb87da0fac3c8801281cf51cc78b40e58cc24ffc18c93fb274a06c435b869a81c73e643f187db0d6a3c8439b40e18cee24f206fc5211d1a1cf467688bc81bb19fc9e3406182f6018206dc4af23ed03663c9806c81af43340b640d587be131474293610fe61e843c090992509014e4ff8052818712c44ab40bf8c5a0d4a05ec3f1068d02e60ae815680930314395400980920022041c4af02fa255a00ac0bd12b6029c04180b9095e45b46ab9179002a05cc43040b98106293405e81ab12b6029c5218ded01723f643fc879b145e284c1738f6b240628f451d801b0bfa22d205cc0a705fa4d5c5174083817a256c053808314523b9c7fb40838172291c053895b147604bc05e81ab0ae6291428b80bf010638b452088770b1d02fe09780a70ae6291405c8a470a2e02f40d58653054a256c51d8a4302da41645e18a3d1482232c41d83d7215d02e64ad80b9025d02f60538859145d02ee1e88098816312c4a088fc30a861e92053ca2f1496029c04c863b147602c452680bb142616d44ad8fc315ea2f0c51e8a431482232c1ec845f109a4cc205dc0b1149a029c04c8059142502e61e88a128163292c34180a7013218ec51d8f990fc61ad4509895b0b6a0f440328af5148e006ca358a42814f011c525402198be315c6288c05004230d204dcb530132026c00d8b3f130e029c5a88f990fc61ad405840a7814e006a058c63b150e16d41e88af5169a51ac5a340a7950e261c1e88bc320662d345a29429168d026e04c857700ca261a04ccabf1742026462482e7014d026604c8ba1052e16cc62580b1188a3e643ee8781137a3f0c60780b90c5202ec25a809b18720cb492b830906160a4a05dc7db1e42312c7c892ab05fa2c8c61640b9813216cc7e18c0f1d2602e46168fc717f902e657a809b187102c66888710815f08cc3148ea30981029e9018099814e02645a440a7814e12d471e8c49137a026c8bc8c388137026c62540a7937a38f4624812f014e30e4057847122ee352425786390d0200540bd81731c8a13aa057c0af05fa2e8471e9357189102be60780a7187212bc5d08e3d1892312c467812f1f021fcc3938781015e046c9c381e3157e1f346228bfd1f8e30b454884770ba9) (q (ReplayFast.packedGroup 6 0x1ac401782411669003e3ee87810006022404680b528e607fc0078924816b1f743c087b50006035c06d80b503fd036e044808b124a25044778f270c36482a05ac0b50f6a43fc59c885681af16ac7e19473000607fc40940b58032000a055c003008e250a054c01b015202ac40440b3891a4fd2055c003052e19ac50240a981521484001866b00f618ec2d886810112021c04580ab01661c6405a80f30926380a05ac0b3000619ac03d80ab0c7616c4340859f0ae225a405a849307c502d604480871c0a380470440b3800619ac03d80ab0a4216c42d0907d192e0bbc303832c815302cc001866b00f602d405480131ea235fc19640a98b620234043808b1c2615c405440b58e320e3a059c0030cd601ec31d85b10d02007418690cd287e000c009934902ca0b3480082f103a228cc247823880f7007406b806480d31f740088003015a07fc05a80db016601a402c87810eb2023404380ff125600c403d40ff81120234873848907be2414021891880d320440428941061a2574119817705ee062403440b38fba02d406d800303fe1f6c7908759011a021c07f887b1282251c32382331026040417e80b3126a43dc47741018d124c942dc911311a503fe31d800303fe02d43ee80db10221d64046808710122bd41e8807b80f624da06fc23301bd036e00181ff0f6a023404591390b2a512c88f861b11a616e487689470b6a18ec3c08089011a12244998e93103d02d63ee80b50f6a447c2dc808b2896234c046913921da218a05ac00303fe214c408863b016a213c423808d01121f743c090e710961d64880917510a102d631d87dd0eb2211c88093a310a102b6a3980108147011c001407ba1ee23c2008c83d100a028c03d88a70006023404580ad0fba1f6c3da8f21016a22b489c88a5200e0bf47919325002102d605687dd0f6a1e04051807b114e000c0428089011a0aa418793fb11a22294141822f113a43fc46990e71146225429e91a2815b000c05186731f3219bc22b88ad0c8a226c06d80571142117c44a40a3907a000c08c80a311460f4440240a3800621a4323811901120234074866f0fba1e0401f889d21ce122444a83df1efa226a03dc00301120234402807b09da007445180a30232224c41e8d69015a225445680ff10da39c49e440ad80061a0c03d80a3023220142578322814701ec40284af010a028c2d5883d06d20b540038f872216028418a40a380f6007445184ed100a000c044808d114a43fc41e87b70f7635a43ef8787112a3e6487380fe80f7028c056807b114502b60f180130005028e45088050146229405688a3016a1f743c08003023220140428089011a05b4154940d112a004c87381ef03e222740f38fd100c6327a05ac0030ce6117c0418f7d112902b690a915921fd028e45088050006028c45180fb107a0aa434c803f221622b444e82fd267d028e40283d1107901ee0f4882280bb19ec0724055a7fe123c9d2400d846616bc89d910b09260bf491185a48007000c006880480231c5c4694003801a22a4006805d107a000c043808d0146022c7098233192e0bbc0b9822b002201ec7a1805509ce3f142b9812e80ab021c046808b1c2608bc64b82ef02e608ac0428a2d030e139ca4e8f7507e6227c0fc8055221d01ee051808d010e000c0458e13192e0bbc96e807a8147004405182330721028e008800317ae05cc05680a3072102b61768639072222347c3865b0caa09c2051cd1907a21b742cd847c80f7000c043808d192e05cc00884e71c4222b444e84b91141004600184ab2505003e87389008007040400880a1014618e4056800f000602d40428089011a022c9ff807b020a0e447318241047a040c72d85731cd214c410a8e61042e07b43838721050d040e04286390022040408281031145041605084ab1b023a4c12182f70636034a081c0850146028403d8089011a022c1c88e6304863f0c081407ba27608cc15882f7063a01ea081c893113a225416b88a4820304042d98d6911f222b42bb88931146022404680870206248c60690e706a24552081c89d01120234043912f0f0a1d6c1d083511129040608088a7020a0224046893f126623d408191011efa1d5c99c890e820b004408088a70142028c45080850112022c082913b0b5e08cc158916507ba399417b8b191cb213cc7334105811a0414475912711e10406450801b007e224c452810111590416044808d010e43dc0808757198a24aa081c089011a021c4a88933124243dc8848fe68023062431c85930d010036006801101db11dc020405d8b2645b2008c81b010a004442e805d129a02de2d7823304a5017642e801105fa0034257808d01160c34185830706122554441864d2656253c94d85b3052e18a402e82930142495c147861280230034257808b0022255442e911111fe253c41a894503d202cc30e894c81672c3c314910a80230034042859310ba0e8c57a400d801a03b4008830d01662172008c08d0112003446380ed125e040c48590e70f0e1fe44aa81050022247442d88830c9a1a1c2dc8b6305fa217436e9111129a465c4a740b3801a231c076808d011224bc081890b21ce1e143ad8087222223cc87b894e8023231c00680ed020a0234044892f0206242c87387810f2e1e0c3ba83d9015a004405b80b308b221543258f71121a36b482681bb0e02) (ReplayFast.packedGroup 6 0x19e7658ecd0b964d02015c09f220e02cc1dc908b0a6e15dc2b8801d012200142da863b027e1e8c2a580ef0c6218cc3408801014a12cc4228cd9003e105c628818308ae369c01582f505fa357c5bc8a7500ce3392059d08b0a6e151c870813e813f422c0448571204208cc044c01d0122001484582970b6a18ec298891b04a215c42bb85370b1244448559091232a1a0417e861320fa34b425985b907023a5c51b82a30c5e005404d93e90356354c0448c5118be080c30a40899906347c61b4005978616d431d868121160a5c002921b0c0602242b880532329001690182e12222027c2da8bc327aa007417380b30ae204fc00290630c620fbc1fb854b05b60412059c09f240a07c40f78fd10ae20016845911105de0014252859f1cad00160298004813f2f0c2da863b0d02444487882fd003a4f548459205220e15dc1dc805305d6027c15580b305de08bc0488ae7096a20646c1813f03c607c429f8fd70c7e3ea408d80d91de63d6450640d99e3e0cfc3458f7b270d027e845863b003a441c66c85b509d24f542bb84790ae22f0c3409111055602cc1778669094a18c40898973013e0582044c2972242246a02ac055003a03c2025c0890a3e0aa4586863b0096041c512407381ce0462036c2a50ca2080c03681e926ba1d3c039879f084e0362073c3d11341002e08c800a805f06ac62b8517005d009e1f5903c802300440138419149d009e0088fcb0e3244b42908ead1fe24f4c1c640118a4203ac7568027190e039c00840eb9f961c642eb878b1f961c64658801181d60074866801081d715dc00e84788023007434c85d70aee0ba48968571042a00047e5837f01d63144969801081d715dc00e92d3225a15c434c82151f960dfc2eb85210b0a19ac2d885f10d060ba471a80011dea3c142a982690b9e1efc36080eb19e60862075c5d70a423b6c4b9871f1be1039e7e587190bae1e2a05fcf9b059a0fe2054c63b0a3e19941548637015202fc58680890a7902a605f804b8ae2012a044c1ef0269012e332851f05522c3408481070b6a03ac31d863707aa14c42a6866b002642c40f78fd7015208ec7f981ab009611e41e580e70d0602249ff80851efe2e7a073c1ab1aa6138c7868f131c46364c3bb404b809e1f743c0804b133a47c40b58b97173a2e94a378b988097012c9b540a98cca147c1548b0d021218ec083801303de3f5c2f790b10b6a18dc17c8d89022e070c9ec82a905e64fec8c78b0d0cca423427c83150ade028407382c505a202a470a801b102e301a084c63b021103ae154851f0c76199404180eb0eda04261198a191d8a2232075c08313fe18ec28f8665055218dc07580bfa8e62a7204ac2ad0f2101c62ef85ad0a3e0aa418c80bf2345013e0388673009e020c33786450212436404a410980e219cc02780830cde190c322830f15ed02561878aa280e319cc7cc804f21d6013c7cc866f0c8a2bf4339808300e20c0a027c095009e015c7cc8ac8812b042433984570129042602780570d41013e3398109009e32e2084c10b0b760422085c39d0213013c7cc8baa820f07c4009404f809e19cc22b8f990cd6025478f403d8d3200f204fc63b013d04163928bee8007000c133410380061462080c1e9002903fe2bf801d0b01015600e940b00aa0392061d307018503ce73e8de50ffe3b3a06dc475008102e683180b881a3080c33b8000810b30dc04280d101b633a46ea8bde81b730dc04280d10c4230d2068c66b01a2006c06d8571185e190c55d8297014e3b4c3ed872f05562d14152820327560afa06dd00903fe422c58040ad861a28c405640d181a22a9206bc03d0ce5034600d812f003a24e408c80f101c9021661b8abb01a202145ce40ab840219ca042c085025e23fc25789b8810b17c41869433010a02ac0978c311856029c06b94310d3612d42dc89b920b20cb45e68c0b0502117c2fd40d78cc219745a28fdd185d034661b80ab186902d63e285f905023b42042c30d010a0f6c22940ad95a60cb42578d7f28b2064a055cdd5173902a63558ef11c3e3c047c18ef88147197c00c8182811717c4045408d8caa271200cc0190146023432e862f05ea442c179848f04561f52051c019011a195432e87aa8033023400c862f164625fa00cc0a30032020c00c80310cba18bc4bd83e105e622bc4be4019803207d431185ad0d0218fc31782f50926236c2dc8d62814719541f089c4811b0caca19832d0536028c34f8eab011a05540bf81b8811b188c196943301461a7c6a084ab0caa02344e240a389be283a046d1110032023420c81f4811b0cb414d8623222200640fa82cd0b6205947498c87011a3f4c0b0408d8cc218b48cf88248117195428d40798d3601e4806858080e746141018072811350c442188d8810f0c2c0b9807d031e06448eb82f6810b0c344ae8233272e1b7405082f70362178a034c2330bc1019e5a087ad0f621ed43fb919a805f301461a8c5705823102008c0671de9003e0298d2c8007000c007866f0006190c46986410c8a191c30b802f00220224046808b015a21e4439888916be0c3425a90c3091616e42ef9485110100be0088003015a00bc32386450c8221cc3a18888805f003c3378002801f004403480a90156003c0518003010a022404680870116204c255817b0b261a0469380d10c5235cc6b683f51646)))) (q (q (ReplayFast.packedGroup 6 0x7c0028aa9100e076c5668a890a66502200fd0a115524604555400f805a007c31185ad15ea014c002802d0c5e003c4b74053803e00b409785ad0c462bd4046402d8cc200ec016865d0caa15fa01dc005023100b601680f5003d00b600f8655005a2c9c5188a08805b195400f80310cbe322432e8c510cc218fc28b8031005a2a645188998804319540108aed004200a60028aa0804300843308029000a01ca014c01f004228c432a89e68043007c01886550cc2197432f802118a232245b48ca90ffa299a010c021003e1984002811901d212bc3118369154100860028bc6803f00840148b99004200a433080cd00ae2f9400f80210cc2033402b80290c7e19c43ee87810ed6197c01d80531fc900ee0108661019a015c01d863f003e19c402c8683010a01941f0899080cb1f6c39782a5123e080202cc0291769015e010863f003e00a401d86710fb61cbc3ee87810ed6198408c865f0c5e015c20280590566019c032891f0402003c55340679766267c0658a9e80cb21941008b3680b32f4c5d788970401015e00981e307ae42841ff8bd304222eba01dc01f00421984066803b0052015c5ed83e1134d015e3308029023200445ef83e1135900ee3308029023200ec008801a80770f64014865f0c7e19c43ee876b0f02100c01d8053976a2f5425b88e11e3100ee0148be4805f18ac317910b0d263402016c2a50f5e1f443db87ad248a526c60440218116008400d401180120042010c021001200440b6808c80431954010865f0ada1954016908b17d500b632a8b1a80430084016865514ce197c53682a5003e295c32a865d18a2143c31f858c805b195432e8c510cbe1ff464483e113ce0f5c4f840218caa1974628850f003e198432f8b6916e634f45ac401f8cbe19549694005803e008447f8029007607c4518802b000a00bc186802d065a0c4c14a826d01ed00be0108059003d00a6010801f005600a432e8b90805300a4010801f00560c34002943111b2447419681b105ee09b4009402981f2007e01080130052007c0b6852b0cd601ec2c0401f8042004c014801f061a1a6ca18863b000a19ac2ce8f4f287e033c29585808053007c186869b2862008431d9009000a02b456d84d90b3a3d3ca1f8f530c6a0ac42d687b91caa052484b8680803f0084317802f003a004c02b830d1e9e014c014801f0145015e0108013015a00ba029cff11eb900be01080530b5a0044330865f0cd600ba029c021002600143178f5d0346440a01ac27302b500b6188830d16be50cc0248e7480431c4471e830d1f2d006626f817f2765001600284d30e860c34a1980192862137c7ca40058e86001431d80210cd60c34a19868100321a7426f848f1c1601e2002c005004219ac016802f978a160432e8430800b0014008402d93fe19ac775802781521602010c5450025002e0d584bd18bd00262bb80530012015402b8571260e00ac03b400980a6015c2a3853f03de07c42b8801d0c7600240058b0d055228947eb802f00420b2466981808043007402b80530012002c154853f161a07c431d81ef144a00bc2da85711fa2008429b85770056151c5cb802719b200b2017cb7d27e900b62749053094a4b6c0f040279fb6162470a4021a082410c83d8fd28017015c029802b0ae2151c0f785370ac215dc08c857105d200ba004c57100ae151c0f785370ac2014c2bb802b00ee002c06280c7018214dc01580570a7e07c431d82a9004200241209063032a0be488c9371022e00d42cb815e80130084005857100ae14fc06081f10c7607bc1548a2506fa014c1c8801d21220a642a385370aee17c42da825105de00b401392d3096641b46a98f131c463c340048f0e804f015c0f785470a7a009c7e6402d855207bc23c853d004e0d9c04a4021801615c402b853f018207c431d81ef0552289415d801d21220a6401085470a6e1584015857700a649e49b8802d2082019446a896b0ddd00b6005829900cd002e2b880570a8e07bc29b856100a614fc0f885770056007431d858900de032466c839100160c5c154802d012e2894669879080df015c29b85710a8e07bc2b080530aee00ac037807785d20464017406f8b6a015c29b858900ee2c34069406580ca035a033c5b50c2600862b8853700a6007431d8c8b1ec60084259405380ae00ac1e880531cf625b450189390bb21624062899680cb1f6c79087dd0f6a26a44d8919b1355015e2bb806700ae015403240678aee00ac17485b5003a15c410980130aee15c400a800118a2080c5a84057908a15dc01589ae804300ac2bb8571004204641748d3f005f31440008a3904062cf2010c5b520a6015c2b8801d0a6e15dc2dc8021108a00bc628402180563fd490e81ef03e2007431d85770a7e151c80a8fd3004218142f882a91cda289423c92d3002a354c29380e31bfa3b2c12d8ee2804315dc2a3853f0ae248742dc81ef003a18ec02b853d12264a6c1548d2d0c6e0e441a68fcd08ae369c0d58d53259e0082015c2ab222202241198089000a422c29b82fd0b6a18ec340809f220e00ac820853f03c602cc292857123ce15dc111801d240a14c41758391096614f431b863f0cd20f348488407222a11a4013811b06d60054033866f0fba1c9c9c3809a80cf31440338b8f00de2e52033c203141a019c04885cb268205ba048c0f31d81) (ReplayFast.packedGroup 6 0x40018005008e02ec5644009800626740048005138d00260018641000226744b885af0466011c04c80091cf6006c2dc8f2310620bf414080491b790006007800b1382000c007800b12e200044b1899d231e088c02787dd0f6a34ec155801a801f000c0008963009e1f743d08531025e3164008921480170004001800b0a22190481380a68017000c0008963009e2e948de82a918622be442d81aa8003000c04c800b1b1e000461e8ba5138200140158c59003630047cc83bb0fc61f9435a879b0bea003c34284f727be2eb2007c903253a06ac25a84b91bce30c2000c0030002267400289c70132000c0058d8f000226747cc87e30d6a00ac00d89bb28d626ca000c0030016363c04c80090032046402787e30d6a000400780128033000c002800f00261f1c3ef804f2432026a009c0030016363c04c80090036310c60383bb11ca004c0f885f5178200640d5808301522dd48168f59010a12d403a40199efa3c7c055400f8006002c6c780990012006c00981f103de078c00a863b1f32403c2de81cd0fba1f8c14082851e46320c39387810f6a1ad490e82fd096a508424080750752354c7be87990d52230c5fd8c3b18563db4796946f054639ac15c400b8132007400d863b0006002c00c85b5001e00ec08c8af5110e271a00cc003153a00144438ac8801f000c02787dd0f6a002c00e801b0c7616d4518899d000a4e8c8c789c7136626e411185bd1e59002e31d89c121462b0a000c0010086009a001cba9138a007c001816d18ae002c0978c5f1882006400d8c05285230d40078f611bce15b2001c00b025e317c04c80190036007c62088e311be51cc5a88ac704661f342d78ad703c601a4628806d0005002e0058c5707a22b1a005c01f1882006400d858502da16d46028e3b001600a461a8cf9004250a4922878118be3144186865d0d3616e405a4029803e16140b680190036003c255886b2632415409e8c5e8017007c2c2816d1882006400d87bb0f661e1c3fb8021001e46f4255886b1bce2d4462f800b1625008600f8c41180a161400c801b186a33e4a148c5f1f864cc41ec8c16803f51cc5a8801f061a317c32682fd0032006c4718ac71462005404c81e9224a02dc62b401f865a12bc04388e31c362b1a00cc01928e62ea200ccac70b66006460b8fc31389006600f812f18be006461a8021188212e400a8ac717520a5c5a882a50c9a02641ec87fd18a2344462b8511275623ea010c01f013200540f48b51054a2b1c2d9812f18be193400c8c351c86305c1ec87fd18a2344462b85112949007e004801f00f625c200fc009156100665638ba90b66003c99789c4801f003c26784db09ba27140bd84ab00a22eec5c1400f801e18a400c85b300560a5c9d1812f00fa13a200cc1ab001e0aa45a88653055e18cc31786290c6a238c25a801b004231044e2817b09561b440288bbb01a634cc00c8e3b003e317c0408c568043006c01884a711fe0da462f809918ae16f4288925307022bec4e2400f8356238c25a8843001e00c425388ff18be008404c864b05fa1a2c3f987a1002a4d7c62b80b71389003e0148843138a05ec2558f4f2276003c24f4029975216cc42188e300564f5409784e9097e0d7c25393a31b6a008459983c90a1608fc4e2402185e601241aa400f87aa317c25a801b00420fbc00740218b0616d431a862716fa4e8c27c401183d2029a007cc3519f2147462b4007813203ec57a80e88003000400880070a6200ec02787dd0f6a001401740078042001c00280112112003c008802d007600a418c82a9073e09f2016c05500750086000802080230004002866b005a19ac00885810053000400280290072177c73d896e807300a400380050076012c844402d805a02f2014c001000a00a401d804f0fba1ed4017c9ab009a269a014c001000a00a4016c30f12dd00a63358005000202f200fc3f51c723f5a000c01f007600a4016866b0b0627fc0098f9b059a0004255817b1ea634c401c4001800a007c014802d0cd6160c174803b178a00040f58a851556080c508402d807619ac1e883db0af500a600f803b0052001400380cd007600445544029807e24e200fc0290d32007a014c66b0b06007c9fd800710ce234418793ff05520c64007863b0a420ff4009807123ba51c405f401f805200b400f804b0b0d00b602787e50f361f8c35a87dd0f02001c002800f00520c649ff88d102d600b463f8be5178e117c05883bb176900b600380051732013c3ee876b000a1a0c1508bb3010a2ee422f8f79056e3ca2014c01f000e018c18c80e51f2e356200fc0052112001e00f8029000e19ac25788ff0b0500a600f8af1005200b40028aa310922a7a016c01f005a00ec5698005155100b6018804f0fba1e0468493a527fe12d40b58683010a12442424007803e00b4017831f06420074257889f25ae32ac00380d300be02842ff402d8cd600b401d402f85f6007400f8005098e00f434c81de803f001400f896e805b21b441b80fe803f007c187802d003e00c4007831910061a6c2f48567012d00b600e8cab0b66007c18f800f064200c458f80d30a5e176c42291dd0632025a00fc01f01d2008600289a6803f001401d83db178a19ac1748985135201144ac400f80a6008432f800f08b606aa007c02d005e003c02980050042198432e865f0c7e)) (q (ReplayFast.packedGroup 6 0x115c06d85750ae6006c0048e9313760d7c4d988b907961dca004c0010016003c17385730132002400a80db03d2216432b86391aa6138c74f91ff261200dc01983f91b1607e46f9805b0fae3872007c99d001e2e64258801980064194000400f96622e7c0048bab0016006404c8a9d054a19340078729003d003e00e87830f6e008c5ce800f26a247d417e838102d60bdc30f8223174a482c5cb401f8c9a2a7400e879d28ea040429c9386803b14342888ba5007e109450c8b9d0b720e049c140198016005e2b98000801f12e400c400b800a2e8c0058099000a2d2c004800f000a26fc0028c3b18a6000431c80031d2630bc608804108ae4d5c17e853b0f91003e06d8000801700145a58009000215dc005800518a619344df80010082115c00d80051876314c00186391d264d5c61782fd165e357a005c00517450026000812f0ae600140048ba2800f00042c88b46800b00540028007000216444c3800f0082153400180c301a1001e4ce8005800200142bb8099002e00540f4800f000e0aac00e811d1749001600b80010a9a001c00e800b0bce2f0400d800505c6000c8b686391d260092002c001000645b400d83cb1e02164400240178002000c8b68021000e007c00d801d004600947e1802718022fe45fd8bf50a2e12e41ec801726c1009e000804108ae002c003854d1782006c00e8027186230f425c94250e39009e00d8517004e30ac35d8014804f145ca14808f181a1edc1ec9474804b2e945ce8b9f28522e5a011c00311f20002010c007003e006c00e8003000218e45a68b3f22da2d1ca148e931689007e00e8003000223e40108b45003e12d425c9179168d007e000800311f200845a2801d003e172c2bb80990a1e19249298383167d008600e801f0b96000400780150aee026400188f90406245c0358297173a45b425c8b9e803f00040078007002a15dc04c800311f22d346188d6918260f643fe401d80162eac00e800b000e316428b8003000218e474980850b223f0c8b68b531832301c6218651054a0f641c190af10b23da200ec00b138d001e003800b1756001c00580010082115c00e80990a1e000c31c89c71d263f0c0428c1905960f647f287690b224eb45a9401d801e002c2a68003000215dc006c3d101bd001e0078007001600342a6801d05fa1f3c01a86dc803b001c006801b264a1fcc3d085c1001e002c2a68003003e037c00e401f87a21f348248098800f003400d85c1001e001c99287f3133a1e841e8801d813246146be84c2800f0074006801b0b82003c005854d05fa13b40018093000208cc3e7910b0dba187c17b82730c660ac415791611daa05ac8e38f8710fa016c2d18f1b173a11bc003401d803a003c0008639173e2c3c4ce401d801e007404c801f07a226ea00fc00d0002003c04c800b0006153481980de803b0004020800f00064194006801b0c7200747218b0f08d6129c0d589b301aa008c605401d8002000c31c8bfb003a30ac74989ba803b006c00080d501390036007800b000600042bb800d20ca03f40fe400d8002000c31c800f0d0215dc04c8015003a078c32491850f3e3c8400f900705524f0c17e800d173e39445ce401f8f261cbc00085770132003c5988d450b7220847bb401d802a00042bb8099001e15340018639003a4d744ce879f20ca252474982331e422e7c5ce80dd27ae394200ec0010aee000c0209065052e246c05c91e701c100661ec88fa8027000432d867b05ca332c2718d531d3d003e54e800101b6003c55b80010aee006c0058ac90b8220fc298804108ae216423b81ab157a0f5c25e88d7082a174442f87f30fea0eec3b5836d230612eca3a811f0205003e000804108ae02642878ab710b206ac69e8ab480170004097800b0aee00242a6807f1539002e0048a9d00120004097857700361a0c00a800b178602141e88b31172e435c5d2400b933a00266ea8000800b2e5c1dd8b9e800719fc0028099000623fc54e400580062a7429880031ffa16bc0018ba5000219fc516801b0b7a0014001801503d23bec6468223133a0e041c18061173900165cb80038002010423b80010cfe0014516801b0b6a026400185af002a07a460083cb187a0eec1738e9b048e0cba002c0150006001404c85ad1585001629881f503d2000c000804115862ad42d5800507962af456a90dc800b11dc00040038002000c00d82e70c1a0cba001c001000600146ea867f11fe2b22002c003002a51cc000804108ae04bc04c8b5303d24d7c3d4872d138e4e1c08d88411db20214a4880db1831000e00180990cfe23fc002400790aa06aa002c5850002010423b8d8e800716f4a398015000607a477d8c8d04460e0459f8383168a01844c34003802a193400182fd03d24492001c0150b7a4d7c3d087c5106617da000c003000200142d585ad1c790016001800f000e013c3ed8f210fba1e8400580050d060024000802504660f4404c8007200e004417e8d190d1a48ea003c0090002002c1e880050d06000c71e80af000d00460508315200d003e0058009000202ec02380028017000c00286410012000454e8047013201ec569801b157a002c55d84b9001e3d641dd8ab4801f00240008a9d0006011c04c8ad3157a117458a8f7d0355002e0048a9d0006011c5df8098800b00240008005153a0f447fe40058012) (q (ReplayFast.packedGroup 3 0x1c5cf4003801a000c0078ffc8007002c004800328e62e72001c0090002164400180050036002c0124005800a15d40004003800a00042ba80090002000c2c8899c800712e400980050e2e00145b880090036000c11990070022094417e87c2802700340058009013204bc0fa895f002500160068009000a2b040028ba31a1a0a5c2be400d800a005c560800100120b9400580170aee000c00a801d0b2200341048be710e90076000805d001100560008009001601740f7800100120b9400b801505523b9200ac017000215dc0058003001a21d2007d4730011002e004947300462672004c003000218e4005800f0082) (ReplayFast.packedGroup 0 0x3000203b400193c30031000e00482bb0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33611 : (runProg 6 (evenMask 217) (s33611,get4 s33611 0) p33611).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h36 h64 h76 h80 h84 h90 h93 h100 h102 h103 h116 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33611 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4055 u14 14) u22 22),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z922,(R Z5047 u14 14),Z922,Z922⟩,⟨Z2151,(R (R (R Z5659 u36 36) u100 100) u102 102),Z2151,Z2151⟩,⟨Z2907,Z6919,Z2907,Z2907⟩⟩,⟨⟨(R u76 Z178 76),Z4355,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1182,(R Z5187 u84 84),Z1182,Z1182⟩,⟨Z2313,(R Z5746 u102 102),Z2313,Z2313⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7449 u28 28) u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z396 1),Z4567,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1572,(R Z5286 u22 22),Z1572,Z1572⟩,⟨Z2485,Z5871,Z2485,Z2485⟩,⟨Z3471,(R Z7762 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4935 u14 14) u22 22),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1871,Z5491,Z1871,Z1871⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z6314 u80 80),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4123 u22 22) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5069 u22 22) u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2196,(R (R Z5675 u36 36) u100 100),Z2196,Z2196⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7024,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z287,(R Z4443 u32 32),Z287,Z287⟩,⟨(R Z1233 u84 84),(R (R Z5237 u22 22) u32 32),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2345 u125 125),Z5771,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R Z3263 u125 125),(R Z7530 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),Z4619,(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1598,(R Z5304 u22 22),Z1598,Z1598⟩,⟨(R u121 Z2538 121),Z6026,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3547⟩,⟨⟨(R u7 Z716 7),(R (R Z4981 u14 14) u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5592 u32 32) u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z6418,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4206 u22 22) u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R (R Z5130 u36 36) u84 84) u100 100),Z1108,Z1108⟩,⟨Z2226,(R (R Z5691 u36 36) u100 100),Z2226,Z2226⟩,⟨(R u57 Z3019 57),Z7220,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4483 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5253 u22 22) u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,Z5796,Z2409,Z2409⟩,⟨Z3353,Z7611,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z525 76),Z4679,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1695 65),(R (R Z5444 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,Z6118,Z2596,Z2596⟩,Z3635⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R (R Z4998 u14 14) u36 36) u100 100),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R Z2053 u36 36),(R Z5608 u32 32),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2830,Z6582,Z2830,Z2830⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4250 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5152 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5709 u102 102),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u121 Z3057 121),Z7326,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4506 u36 36) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1426 76),(R Z5269 u22 22),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2446,Z5830,Z2446,Z2446⟩,⟨Z3412,Z7723,Z3412,Z3412⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4912 u14 14) u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5467,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u116 Z2643 116),Z6214,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3690⟩,⟨⟨Z859,(R Z5016 u14 14),Z859,Z859⟩,⟨(R u57 Z2099 57),(R Z5630 u32 32),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2864,Z6814,Z2864,Z2864⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4075 u14 14) u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z954,(R Z5052 u14 14),Z954,Z954⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5663 u36 36) u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2914,Z6931,Z2914,Z2914⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4367,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u22 22),(R (R Z5211 u22 22) u102 102),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5752 u102 102),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7487 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4582,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1581 93),(R Z5290 u22 22),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5966,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3498,Z7791,Z3498,Z3498⟩⟩,⟨⟨Z687,(R (R Z4955 u14 14) u102 102),Z687,Z687⟩,⟨Z1897,Z5497,Z1897,Z1897⟩,⟨Z2732,(R Z6338 u80 80),Z2732,Z2732⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4150 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5090 u36 36) u84 84) u100 100),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2207,(R (R Z5679 u36 36) u100 100),Z2207,Z2207⟩,⟨(R u121 Z2953 121),(R Z7097 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4463 u32 32),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5241 u22 22) u32 32),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z2380 126),Z5777,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z477 76),Z4634,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5309 u22 22),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6042 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3566⟩,⟨⟨(R u7 Z723 7),(R (R Z4986 u14 14) u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),(R (R (R Z5596 u32 32) u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2771 u125 125),Z6462,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4213 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1118,(R (R (R Z5135 u36 36) u84 84) u100 100),Z1118,Z1118⟩,⟨Z2234,(R (R Z5696 u36 36) u100 100),Z2234,Z2234⟩,⟨(R u57 Z3029 57),(R Z7252 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4488 u36 36) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1374,(R (R (R Z5257 u22 22) u36 36) u100 100),Z1374,Z1374⟩,⟨Z2420,Z5806,Z2420,Z2420⟩,⟨Z3372,Z7626,Z3372,Z3372⟩⟩,⟨⟨Z545,Z4706,Z545,Z545⟩,⟨(R u65 Z1703 65),(R (R Z5448 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,Z6138,Z2605,Z2605⟩,Z3645⟩,⟨⟨(R u1 Z817 1),(R (R Z5002 u14 14) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2076,(R Z5612 u32 32),Z2076,Z2076⟩,⟨Z2834,Z6626,Z2834,Z2834⟩,Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4319 u32 32),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5156 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2272 76),(R Z5716 u102 102),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3069,Z7347,Z3069,Z3069⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4511 u36 36) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5273 u22 22),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2452 u103 103),Z5835,(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3424,(R Z7738 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z4917 u14 14) u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1764 u100 100) u102 102),Z5471,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨(R u116 Z2647 116),Z6238,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3707⟩,⟨⟨(R u26 Z879 26),(R Z5020 u14 14),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u121 Z2115 121),(R Z5634 u32 32),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2874 u103 103),(R Z6829 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4095 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5060 u22 22) u32 32) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2180,(R (R Z5667 u36 36) u100 100),Z2180,Z2180⟩,⟨(R u116 Z2923 116),Z6966,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4424 u32 32) u36 36) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1212,(R Z5215 u22 22),Z1212,Z1212⟩,⟨Z2326,Z5758,Z2326,Z2326⟩,⟨Z3254,Z7506,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z427 65),Z4590,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1588,(R Z5294 u22 22),Z1588,Z1588⟩,⟨(R u57 Z2512 57),Z5982,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3509,Z7837,Z3509,Z3509⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4960 u14 14),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1921 u102 102) u103 103),Z5505,(R (R Z1921 u102 102) u103 103),(R (R Z1921 u102 102) u103 103)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6370,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4159 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,(R (R Z5117 u32 32) u84 84),Z1056,Z1056⟩,⟨Z2213,(R (R Z5683 u36 36) u100 100),Z2213,Z2213⟩,⟨(R u121 Z2961 121),Z7124,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4473 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5245 u22 22) u32 32),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2393 126),Z5784,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z491 u90 90),Z4646,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1659,(R (R (R Z5431 u32 32) u36 36) u100 100),Z1659,Z1659⟩,⟨Z2560,Z6070,Z2560,Z2560⟩,Z3575⟩,⟨⟨(R u71 Z746 71),(R (R Z4990 u14 14) u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1993 7),(R (R Z5600 u32 32) u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2809 126),Z6502,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4227 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1126 u94 94),(R (R Z5140 u84 84) u102 102),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2239,(R (R Z5700 u36 36) u100 100),Z2239,Z2239⟩,⟨(R u57 Z3033 57),Z7262,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4494 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1384,(R (R Z5261 u22 22) u102 102),Z1384,Z1384⟩,⟨Z2430,Z5815,Z2430,Z2430⟩,⟨Z3378,(R Z7647 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z580 76),Z4727,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1729,(R (R Z5452 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2629,Z6166,Z2629,Z2629⟩,Z3661⟩,⟨⟨(R u65 Z843 65),(R (R Z5008 u14 14) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z5617 u32 32),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨Z2848,Z6761,Z2848,Z2848⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4334,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5167 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2280,(R Z5727 u102 102),Z2280,Z2280⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7407 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4539 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u93 Z1490 93),(R Z5277 u22 22),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2461,Z5842,Z2461,Z2461⟩,⟨Z3430,(R Z7747 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R (R Z4925 u14 14) u22 22) u36 36) u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1788 u36 36),Z5475,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 Z2693 116),Z6258,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3713⟩,⟨⟨Z909,(R Z5027 u14 14),Z909,Z909⟩,⟨(R u121 Z2123 121),(R Z5651 u32 32),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2878,(R Z6844 u28 28),Z2878,Z2878⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4114 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R (R Z5064 u22 22) u84 84),Z973,Z973⟩,⟨Z2187,(R (R Z5671 u36 36) u100 100),Z2187,Z2187⟩,⟨(R u57 Z2941 57),(R Z6996 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4434 u32 32),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1224,(R Z5220 u22 22),Z1224,Z1224⟩,⟨Z2336,Z5765,Z2336,Z2336⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7525 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z436,Z4607,Z436,Z436⟩,⟨(R u93 Z1592 93),(R Z5299 u22 22),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2521 57),Z6006,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3524⟩,⟨⟨(R u7 Z707 7),(R Z4964 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1931,(R (R (R Z5588 u32 32) u36 36) u100 100),Z1931,Z1931⟩,⟨Z2748,Z6386,Z2748,Z2748⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4186 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1072,(R (R Z5125 u32 32) u84 84),Z1072,Z1072⟩,⟨Z2221,(R (R Z5687 u36 36) u100 100),Z2221,Z2221⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4478 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5249 u22 22) u36 36) u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2404,Z5790,Z2404,Z2404⟩,⟨Z3339,(R Z7593 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z518 u12 12),Z4666,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1675 1),(R Z5438 u32 32),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6090,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3613⟩,⟨⟨(R Z754 u80 80),(R (R (R Z4994 u14 14) u36 36) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z2030,(R (R Z5604 u32 32) u102 102),Z2030,Z2030⟩,⟨Z2825,(R Z6550 u28 28),Z2825,Z2825⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4243 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R (R Z5147 u84 84) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2243,(R (R Z5704 u36 36) u100 100),Z2243,Z2243⟩,⟨(R u121 Z3047 121),(R Z7295 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4502 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1390,(R (R Z5265 u22 22) u102 102),Z1390,Z1390⟩,⟨Z2437,Z5821,Z2437,Z2437⟩,⟨Z3385,(R Z7692 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z4908 u14 14) u32 32) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1736 u36 36),(R Z5462 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2637 u52 52),Z6186,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3672⟩,⟨⟨(R u65 Z851 65),(R Z5012 u14 14),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2089 57),(R Z5623 u32 32),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2855,(R Z6808 u28 28),Z2855,Z2855⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4339,Z141,Z141⟩,⟨(R u71 Z1171 71),(R Z5174 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2289 u100 100),(R Z5731 u102 102),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3120 u128 128),(R Z7419 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z387,Z4554,Z387,Z387⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5281 u22 22),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5852,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3446,(R Z7753 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z632,(R (R Z4931 u14 14) u22 22),Z632,Z632⟩,⟨(R (R Z1813 u100 100) u103 103),Z5486,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6298 u80 80),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3725⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5037 u14 14),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2131,(R (R (R Z5655 u36 36) u100 100) u102 102),Z2131,Z2131⟩,⟨(R (R Z2902 u54 54) u64 64),Z6874,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4062 u14 14),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z926,(R Z5049 u14 14),Z926,Z926⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5660 u36 36) u100 100) u102 102),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2908,Z6920,Z2908,Z2908⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4363,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1189,(R Z5191 u84 84),Z1189,Z1189⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5748 u102 102),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3211,(R (R Z7450 u28 28) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z398 1),Z4570,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5287 u22 22),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2491,Z5954,Z2491,Z2491⟩,⟨Z3472,(R Z7763 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z647,(R (R Z4936 u14 14) u22 22),Z647,Z647⟩,⟨Z1879,Z5492,Z1879,Z1879⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z6318 u80 80),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4139 u32 32) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5070 u22 22) u84 84),Z1023,Z1023⟩,⟨Z2198,(R (R Z5676 u36 36) u100 100),Z2198,Z2198⟩,⟨(R u121 Z2949 121),Z7031,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R Z4447 u32 32),Z290,Z290⟩,⟨Z1235,(R (R Z5238 u22 22) u32 32),Z1235,Z1235⟩,⟨(R Z2346 u125 125),Z5772,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3317,Z7557,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z467 76),Z4623,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1604,(R Z5305 u22 22),Z1604,Z1604⟩,⟨(R u121 Z2541 121),Z6030,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3550⟩,⟨⟨(R u7 Z719 7),(R (R Z4982 u14 14) u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5593 u32 32) u36 36) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z6430,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4207 u22 22) u36 36) u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,(R (R (R Z5131 u36 36) u84 84) u100 100),Z1112,Z1112⟩,⟨Z2228,(R (R Z5692 u36 36) u100 100),Z2228,Z2228⟩,⟨(R u57 Z3020 57),Z7223,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4485 u36 36) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5254 u22 22) u36 36) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2411,Z5797,Z2411,Z2411⟩,⟨Z3355,Z7614,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z526 76),Z4683,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u65 Z1698 65),(R (R Z5445 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2598 116),Z6122,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3641⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z4999 u14 14) u36 36) u100 100),(R (R (R Z784 u12 12) u14 14) u32 32),(R (R (R Z784 u12 12) u14 14) u32 32)⟩,⟨Z2054,(R Z5609 u32 32),Z2054,Z2054⟩,⟨Z2831,Z6586,Z2831,Z2831⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4251 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z5153 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5710 u102 102),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u121 Z3058 121),Z7337,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4508 u36 36) u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1427,(R Z5270 u22 22),Z1427,Z1427⟩,⟨(R Z2448 u103 103),Z5832,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3413,Z7727,Z3413,Z3413⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4913 u14 14) u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5468,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u116 Z2644 116),Z6218,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3691⟩,⟨⟨Z864,(R Z5017 u14 14),Z864,Z864⟩,⟨(R u57 Z2100 57),(R Z5631 u32 32),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2866,Z6815,Z2866,Z2866⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4076 u14 14) u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,(R Z5053 u14 14),Z958,Z958⟩,⟨Z2164,(R (R Z5664 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u116 Z2916 116),(R Z6949 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4421 u32 32) u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5212 u22 22),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R Z2321 u61 61),Z5753,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7491 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4583,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1582 93),(R Z5291 u22 22),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z5970 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3501,Z7808,Z3501,Z3501⟩⟩,⟨⟨Z696,(R Z4956 u14 14),Z696,Z696⟩,⟨Z1914,Z5502,Z1914,Z1914⟩,⟨Z2735,(R Z6346 u80 80),Z2735,Z2735⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4151 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1051 93),(R Z5092 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2209,(R (R Z5680 u36 36) u100 100),Z2209,Z2209⟩,⟨(R u121 Z2955 121),Z7100,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4466 u32 32),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u121 Z1276 121),(R (R Z5242 u22 22) u32 32),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),Z5781,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,Z7582,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z479 76),Z4635,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5310 u22 22),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),Z6046,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3568⟩,⟨⟨(R u7 Z725 7),(R (R Z4987 u14 14) u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z5597 u32 32) u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2800 126),Z6474,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4215 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1121,(R (R (R Z5136 u36 36) u84 84) u100 100),Z1121,Z1121⟩,⟨Z2236,(R (R Z5697 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u57 Z3030 57),(R Z7253 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4490 u36 36) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,(R (R Z5258 u22 22) u102 102),Z1375,Z1375⟩,⟨Z2423,Z5809,Z2423,Z2423⟩,⟨Z3373,Z7627,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z574 76),Z4711,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1704 65),(R (R Z5449 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z6146,Z2611,Z2611⟩,Z3647⟩,⟨⟨(R u1 Z821 1),(R (R Z5003 u14 14) u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),(R Z5613 u32 32),(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2836,Z6678,Z2836,Z2836⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4322 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5158 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2274,(R Z5717 u102 102),Z2274,Z2274⟩,⟨Z3071,(R Z7357 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R Z4523 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1484 93),(R Z5274 u22 22),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2453 u103 103),Z5836,(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3425,(R Z7742 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z599,(R (R Z4920 u14 14) u84 84),Z599,Z599⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨(R u116 Z2649 116),Z6242,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3708⟩,⟨⟨(R u26 Z884 26),(R Z5021 u14 14),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u121 Z2117 121),(R Z5641 u32 32),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2875 u103 103),Z6833,(R Z2875 u103 103),(R Z2875 u103 103)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4099 u14 14),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z968 u84 84),(R (R (R (R Z5061 u22 22) u36 36) u84 84) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2183,(R (R Z5668 u36 36) u100 100),Z2183,Z2183⟩,⟨(R Z2928 u128 128),Z6976,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4427 u32 32) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1217,(R Z5216 u22 22),Z1217,Z1217⟩,⟨Z2330,Z5759,Z2330,Z2330⟩,⟨Z3255,(R Z7512 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z428 65),Z4594,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1589,(R Z5295 u22 22),Z1589,Z1589⟩,⟨(R u57 Z2515 57),(R Z5990 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3515,Z7843,Z3515,Z3515⟩⟩,⟨⟨(R Z703 u94 94),(R Z4961 u14 14),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1923 u103 103),Z5507,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6374,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4163 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1058 93),(R (R Z5118 u32 32) u84 84),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2216,(R (R Z5684 u36 36) u100 100),Z2216,Z2216⟩,⟨(R u121 Z2962 121),(R Z7128 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4474 u36 36) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u30 (R u26 Z1294 26) 30),(R (R Z5246 u22 22) u32 32),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R Z2396 u102 102),Z5785,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3333,(R Z7590 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z493,Z4647,Z493,Z493⟩,⟨(R u1 Z1663 1),(R Z5433 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,Z6078,Z2570,Z2570⟩,Z3579⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z4991 u14 14) u36 36) u100 100) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1995 7),(R (R Z5601 u32 32) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2813 126),(R Z6534 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4231 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1127 u94 94),(R (R Z5144 u84 84) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2240,(R (R Z5701 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u57 Z3034 57),Z7275,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R (R Z4495 u36 36) u100 100),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1386,(R (R Z5262 u22 22) u102 102),Z1386,Z1386⟩,⟨Z2431,Z5816,Z2431,Z2431⟩,⟨Z3380,(R Z7649 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z581 76),Z4730,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1732,(R (R Z5453 u36 36) u100 100),Z1732,Z1732⟩,⟨Z2632,(R Z6174 u80 80),Z2632,Z2632⟩,Z3663⟩,⟨⟨(R u65 Z845 65),(R (R Z5009 u14 14) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z2081 u100 100) u103 103),(R Z5618 u32 32),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z2851,(R Z6796 u28 28),Z2851,Z2851⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4335,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5169 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2281 76),(R Z5728 u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7413 u28 28) u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4547 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5278 u22 22),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2463,Z5845,Z2463,Z2463⟩,⟨Z3441,(R Z7749 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4926 u14 14) u22 22) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1789 u36 36),Z5479,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2694 116),Z6270,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3716⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5028 u14 14),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2125 121),(R Z5652 u32 32),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2888,(R Z6845 u28 28),Z2888,Z2888⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4115 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,(R (R Z5065 u22 22) u84 84),Z976,Z976⟩,⟨Z2188,(R (R Z5672 u36 36) u100 100),Z2188,Z2188⟩,⟨(R u57 Z2945 57),(R Z6997 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4435 u32 32),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1228,(R Z5221 u22 22),Z1228,Z1228⟩,⟨Z2339,Z5766,Z2339,Z2339⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7526 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z440,Z4614,Z440,Z440⟩,⟨(R u93 Z1594 93),(R Z5301 u22 22),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2522 57),Z6010,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3525⟩,⟨⟨(R u7 Z710 7),(R Z4965 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1937,(R (R (R Z5589 u32 32) u36 36) u100 100),Z1937,Z1937⟩,⟨Z2757,Z6390,Z2757,Z2757⟩,Z3762⟩⟩,⟨⟨⟨Z35,(R Z4187 u84 84),Z35,Z35⟩,⟨Z1103,(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),Z1103,Z1103⟩,⟨Z2222,(R (R Z5688 u36 36) u100 100),Z2222,Z2222⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7148,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4479 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1341,(R (R (R Z5250 u22 22) u36 36) u100 100),Z1341,Z1341⟩,⟨Z2406,Z5793,Z2406,Z2406⟩,⟨Z3341,(R Z7594 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z520 76),Z4667,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1689 65),(R Z5439 u32 32),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6102,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3620⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z4995 u14 14) u36 36) u100 100),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨Z2044,(R (R Z5605 u32 32) u102 102),Z2044,Z2044⟩,⟨Z2826,(R Z6554 u28 28),Z2826,Z2826⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4246 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z5148 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2245,(R (R Z5705 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u121 Z3048 121),Z7314,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4503 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1391,(R (R Z5266 u22 22) u102 102),Z1391,Z1391⟩,⟨Z2439,Z5825,Z2439,Z2439⟩,⟨Z3386,(R Z7693 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R (R Z4909 u14 14) u36 36) u84 84) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1746,(R Z5463 u102 102),Z1746,Z1746⟩,⟨(R Z2638 u52 52),Z6190,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3675⟩,⟨⟨(R u65 Z853 65),(R Z5013 u14 14),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2091 57),(R Z5626 u32 32),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2856,Z6811,Z2856,Z2856⟩,Z3858⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4347,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5175 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,(R Z5736 u102 102),Z2295,Z2295⟩,⟨(R u126 Z3204 126),(R Z7420 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4562,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5283 u22 22),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5857,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3447,(R Z7754 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4932 u14 14) u22 22),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5487,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6302 u80 80),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3727⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5038 u14 14),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2136,(R (R (R Z5656 u36 36) u100 100) u102 102),Z2136,Z2136⟩,⟨(R (R Z2903 u52 52) u64 64),Z6877,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z3898 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4071 u14 14) u32 32),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z938,(R Z5050 u14 14),Z938,Z938⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R (R Z5661 u36 36) u100 100) u102 102),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z2910 116),Z6925,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z194,Z4365,Z194,Z194⟩,⟨Z1201,(R (R Z5209 u22 22) u32 32),Z1201,Z1201⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5749 u102 102),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3231,(R Z7471 u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u1 Z402 1),Z4575,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5288 u22 22),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5958,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3475,(R Z7765 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z683,(R (R Z4953 u14 14) u32 32),Z683,Z683⟩,⟨Z1893,Z5493,Z1893,Z1893⟩,⟨Z2719,(R Z6330 u80 80),Z2719,Z2719⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4142 u36 36) u84 84) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5071 u22 22) u84 84),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2200,(R (R Z5677 u36 36) u100 100),Z2200,Z2200⟩,⟨(R u121 Z2951 121),(R Z7078 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4455 u32 32),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5239 u22 22) u32 32),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2347 u125 125),Z5773,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3318,Z7561,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z470 76),Z4627,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1637,(R Z5307 u22 22),Z1637,Z1637⟩,⟨(R u121 Z2542 121),Z6034,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3563⟩,⟨⟨(R u7 Z720 7),(R (R Z4984 u14 14) u32 32),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1981 7),(R (R (R Z5594 u32 32) u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2769 u125 125),Z6446,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4209 u22 22) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R (R (R Z5133 u36 36) u84 84) u100 100),Z1114,Z1114⟩,⟨Z2232,(R (R Z5694 u36 36) u100 100),Z2232,Z2232⟩,⟨(R u57 Z3021 57),Z7224,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4486 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,(R (R (R Z5255 u22 22) u36 36) u100 100),Z1372,Z1372⟩,⟨Z2413,Z5800,Z2413,Z2413⟩,⟨Z3357,Z7615,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z529 76),Z4687,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1700 65),(R (R Z5446 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2599 116),(R Z6130 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3642⟩,⟨⟨Z811,(R (R (R Z5000 u14 14) u36 36) u100 100),Z811,Z811⟩,⟨(R Z2055 u36 36),(R Z5610 u32 32),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2832,Z6602,Z2832,Z2832⟩,Z3827⟩⟩,⟨⟨⟨Z87,(R Z4317 u32 32),Z87,Z87⟩,⟨(R u7 Z1145 7),(R Z5154 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2269,(R Z5714 u102 102),Z2269,Z2269⟩,⟨(R u121 Z3059 121),Z7338,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4509 u36 36) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1430 76),(R Z5271 u22 22),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2449 u103 103),Z5833,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3415,Z7731,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4914 u14 14) u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1762 u100 100),Z5469,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2645 116),Z6230,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3692⟩,⟨⟨(R u26 Z873 26),(R Z5018 u14 14),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u57 Z2102 57),(R Z5632 u32 32),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2869,Z6817,Z2869,Z2869⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4079 u14 14) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R Z5056 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2171,(R (R Z5665 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u116 Z2917 116),Z6953,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4422 u32 32) u36 36) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u32 32),(R Z5213 u22 22),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2323,Z5754,Z2323,Z2323⟩,⟨(R (R Z3235 u61 61) u64 64),Z7495,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4586,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u93 Z1583 93),(R Z5292 u22 22),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2507,Z5974,Z2507,Z2507⟩,⟨Z3503,Z7812,Z3503,Z3503⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4957 u14 14),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5503,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨Z2738,Z6358,Z2738,Z2738⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4154 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,(R Z5100 u84 84),Z1053,Z1053⟩,⟨Z2210,(R (R Z5681 u36 36) u100 100),Z2210,Z2210⟩,⟨(R u121 Z2956 121),Z7103,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4467 u32 32),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1277 121),(R (R Z5243 u22 22) u32 32),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),Z5782,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3324,Z7584,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z481 76),Z4639,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5311 u22 22),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2550 121),Z6050,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3570⟩,⟨⟨(R u71 Z742 71),(R (R Z4988 u14 14) u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1990 7),(R (R Z5598 u32 32) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2803 126),Z6478,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4222 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z5137 u36 36) u84 84) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2237,(R (R Z5698 u36 36) u100 100),Z2237,Z2237⟩,⟨(R u57 Z3031 57),(R Z7254 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4491 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1377,(R (R Z5259 u22 22) u102 102),Z1377,Z1377⟩,⟨Z2425,Z5812,Z2425,Z2425⟩,⟨Z3375,Z7629,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z575 76),Z4715,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1706,(R (R Z5450 u36 36) u100 100),Z1706,Z1706⟩,⟨Z2613,Z6150,Z2613,Z2613⟩,Z3649⟩,⟨⟨(R u1 Z823 1),(R (R Z5005 u14 14) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),(R Z5615 u32 32),(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,⟨Z2839,Z6690,Z2839,Z2839⟩,Z3831⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4325 u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5163 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2275 76),(R Z5723 u102 102),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7358 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4524 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1485 93),(R Z5275 u22 22),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2454,Z5837,Z2454,Z2454⟩,⟨Z3427,(R Z7743 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4922 u14 14) u22 22),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1779,Z5473,Z1779,Z1779⟩,⟨Z2658,Z6246,Z2658,Z2658⟩,Z3710⟩,⟨⟨(R Z887 u22 22),(R Z5023 u14 14),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u121 Z2119 121),(R Z5648 u32 32),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2876 u103 103),Z6835,(R Z2876 u103 103),(R Z2876 u103 103)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4102 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z969,(R (R (R Z5062 u22 22) u84 84) u102 102),Z969,Z969⟩,⟨Z2185,(R (R Z5669 u36 36) u100 100),Z2185,Z2185⟩,⟨(R u57 Z2939 57),(R Z6993 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4431 u32 32),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1222,(R Z5218 u22 22),Z1222,Z1222⟩,⟨Z2332,Z5760,Z2332,Z2332⟩,⟨Z3256,Z7516,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z430 65),Z4595,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1590 93),(R Z5296 u22 22),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u57 Z2516 57),Z5994,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3517⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4962 u14 14),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1925,Z5508,Z1925,Z1925⟩,⟨(R (R Z2744 u54 54) u61 61),Z6378,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4183 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1064 93),(R (R Z5119 u32 32) u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2219,(R (R Z5685 u36 36) u100 100),Z2219,Z2219⟩,⟨(R u121 Z2963 121),(R Z7133 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4475 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u26 Z1296 26),(R (R (R (R Z5247 u22 22) u36 36) u100 100) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2401,Z5787,Z2401,Z2401⟩,⟨Z3335,(R Z7591 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z514 u12 12),Z4651,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u1 Z1666 1),(R Z5435 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6082,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3610⟩,⟨⟨(R u71 Z749 71),(R (R (R Z4992 u14 14) u36 36) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1996 7),(R (R Z5602 u32 32) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2816 126),(R Z6538 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4237 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1128 u94 94),(R (R Z5145 u84 84) u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2241,(R (R Z5702 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u121 Z3045 121),Z7287,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z334,(R (R Z4498 u36 36) u100 100),Z334,Z334⟩,⟨Z1388,(R (R Z5263 u22 22) u102 102),Z1388,Z1388⟩,⟨Z2433,Z5818,Z2433,Z2433⟩,⟨Z3382,Z7673,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z582 76),Z4731,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1734 u36 36),(R Z5460 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2634 u52 52),Z6178,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3665⟩,⟨⟨(R u65 Z847 65),(R (R Z5010 u14 14) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2083,(R Z5619 u32 32),Z2083,Z2083⟩,⟨Z2852,Z6800,Z2852,Z2852⟩,Z3839⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4337,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2284 76),(R Z5729 u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u116 Z3105 116),(R Z7416 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4551 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5279 u22 22),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2472,Z5848,Z2472,Z2472⟩,⟨Z3443,(R Z7750 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z629,(R (R Z4927 u14 14) u22 22),Z629,Z629⟩,⟨(R Z1790 u36 36),Z5480,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2697 116),Z6278,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3719⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5031 u14 14),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R (R (R Z5653 u36 36) u100 100) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6860,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4118 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z982,(R (R Z5066 u22 22) u84 84),Z982,Z982⟩,⟨Z2189,(R (R Z5673 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u57 Z2946 57),(R Z6998 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z4439 u32 32),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1229 u84 84),(R (R (R (R Z5235 u22 22) u32 32) u36 36) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2342 u125 125),Z5767,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7527 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),Z4615,(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u93 Z1595 93),(R Z5302 u22 22),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2525 57),Z6014,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3545⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4979 u14 14) u32 32) u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5590 u32 32) u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2758,Z6402,Z2758,Z2758⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4203 u22 22) u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R (R (R Z5128 u36 36) u84 84) u100 100),Z1105,Z1105⟩,⟨Z2224,(R (R Z5689 u36 36) u100 100),Z2224,Z2224⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7155,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4480 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R (R (R Z5251 u22 22) u36 36) u100 100),Z1358,Z1358⟩,⟨Z2407,Z5794,Z2407,Z2407⟩,⟨Z3351,(R Z7596 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z522 76),Z4670,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1692 65),(R Z5441 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2589 116),(R Z6110 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3632⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R (R (R Z4996 u14 14) u36 36) u100 100),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z2050,(R (R Z5606 u32 32) u102 102),Z2050,Z2050⟩,⟨Z2827,(R Z6558 u28 28),Z2827,Z2827⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4247 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5149 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2248,(R (R Z5706 u36 36) u100 100),Z2248,Z2248⟩,⟨(R u121 Z3055 121),Z7316,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4504 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1392,(R (R Z5267 u22 22) u102 102),Z1392,Z1392⟩,⟨Z2440,Z5827,Z2440,Z2440⟩,⟨Z3388,(R Z7696 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4910 u14 14) u84 84) u102 102),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1758,Z5464,Z1758,Z1758⟩,⟨(R u116 Z2640 116),(R Z6194 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3677⟩,⟨⟨(R u65 Z854 65),(R Z5014 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2093 57),(R Z5628 u32 32),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2860,Z6812,Z2860,Z2860⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4350,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1174 71),(R Z5176 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2306,(R Z5737 u102 102),Z2306,Z2306⟩,⟨(R u126 Z3205 126),(R Z7422 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4563,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z5284 u22 22),Z1553,Z1553⟩,⟨Z2481,Z5868,Z2481,Z2481⟩,⟨Z3469,(R Z7755 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4933 u14 14) u22 22),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5488,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R Z6306 u80 80),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3729⟩,⟨⟨Z917,(R Z5040 u14 14),Z917,Z917⟩,⟨Z2140,(R (R (R Z5657 u36 36) u100 100) u102 102),Z2140,Z2140⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6878,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z3927 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4074 u14 14) u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z940,(R Z5051 u14 14),Z940,Z940⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z5662 u36 36) u100 100) u102 102),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z2911 116),Z6926,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4366,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R (R Z5210 u22 22) u36 36) u100 100),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5750 u102 102),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7483 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4579,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1580 93),(R Z5289 u22 22),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5962,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3491,(R Z7767 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z685,(R (R (R Z4954 u14 14) u36 36) u100 100),Z685,Z685⟩,⟨Z1894,Z5495,Z1894,Z1894⟩,⟨Z2731,(R Z6334 u80 80),Z2731,Z2731⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4147 u84 84) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1047 u22 22) u29 29),(R (R Z5072 u22 22) u84 84),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨Z2204,(R (R Z5678 u36 36) u100 100),Z2204,Z2204⟩,⟨(R u121 Z2952 121),Z7091,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4459 u32 32),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R Z5240 u22 22) u32 32),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u126 Z2377 126),Z5776,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z473,Z4630,Z473,Z473⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5308 u22 22),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2544 121),Z6038,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3564⟩,⟨⟨(R u7 Z722 7),(R (R Z4985 u14 14) u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1984 7),(R (R (R Z5595 u32 32) u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2770 u125 125),(R Z6454 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4211 u22 22) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1115,(R (R (R Z5134 u36 36) u84 84) u100 100),Z1115,Z1115⟩,⟨Z2233,(R (R Z5695 u36 36) u100 100),Z2233,Z2233⟩,⟨(R u57 Z3022 57),(R Z7250 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4487 u36 36) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,(R (R (R Z5256 u22 22) u36 36) u100 100),Z1373,Z1373⟩,⟨Z2415,Z5801,Z2415,Z2415⟩,⟨Z3359,Z7623,Z3359,Z3359⟩⟩,⟨⟨Z535,Z4691,Z535,Z535⟩,⟨(R u65 Z1701 65),(R (R Z5447 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z6134,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3644⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5001 u14 14) u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2056 u36 36),(R Z5611 u32 32),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2833,Z6618,Z2833,Z2833⟩,Z3828⟩⟩,⟨⟨⟨Z88,(R Z4318 u32 32),Z88,Z88⟩,⟨(R u7 Z1146 7),(R Z5155 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2271,(R Z5715 u102 102),Z2271,Z2271⟩,⟨(R u121 Z3060 121),Z7340,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4510 u36 36) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u76 Z1439 76),(R Z5272 u22 22),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2451 u103 103),Z5834,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3422,(R Z7737 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z4915 u14 14) u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1763 u102 102),Z5470,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2646 116),(R Z6234 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3696⟩,⟨⟨(R u26 Z878 26),(R Z5019 u14 14),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u121 Z2112 121),(R Z5633 u32 32),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2872 u103 103),Z6823,(R Z2872 u103 103),(R Z2872 u103 103)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4086 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z966 u84 84),(R (R Z5058 u22 22) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2177,(R (R Z5666 u36 36) u100 100),Z2177,Z2177⟩,⟨Z2920,(R Z6961 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4423 u32 32) u36 36) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1210,(R Z5214 u22 22),Z1210,Z1210⟩,⟨Z2325,Z5755,Z2325,Z2325⟩,⟨(R Z3237 u61 61),Z7497,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z4587,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1586,(R Z5293 u22 22),Z1586,Z1586⟩,⟨(R u57 Z2509 57),Z5978,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7827,Z3505,Z3505⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4959 u14 14),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5504,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6362 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4158 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1054 93),(R (R (R (R Z5115 u32 32) u36 36) u84 84) u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2212,(R (R Z5682 u36 36) u100 100),Z2212,Z2212⟩,⟨(R u121 Z2957 121),Z7104,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4470 u36 36) u100 100) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5244 u22 22) u32 32),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2390 126),Z5783,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,(R Z7588 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z484,Z4643,Z484,Z484⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z5312 u22 22),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2551 121),(R Z6062 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3572⟩,⟨⟨(R u71 Z745 71),(R (R Z4989 u14 14) u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1992 7),(R (R Z5599 u32 32) u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2807 126),Z6490,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4223 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u94 94),(R (R Z5138 u84 84) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2238,(R (R Z5699 u36 36) u100 100),Z2238,Z2238⟩,⟨(R u57 Z3032 57),(R Z7256 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4492 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1379,(R (R Z5260 u22 22) u102 102),Z1379,Z1379⟩,⟨Z2428,Z5813,Z2428,Z2428⟩,⟨Z3376,Z7631,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z576 76),Z4723,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1712,(R (R Z5451 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2625,Z6154,Z2625,Z2625⟩,Z3651⟩,⟨⟨(R u65 Z840 65),(R (R Z5007 u14 14) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u103 103),(R Z5616 u32 32),(R (R (R Z2079 u100 100) u102 102) u103 103),(R (R (R Z2079 u100 100) u102 102) u103 103)⟩,⟨Z2847,Z6744,Z2847,Z2847⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4330,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5164 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2278 76),(R Z5724 u102 102),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7392,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4531 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1487 93),(R Z5276 u22 22),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2459,Z5841,Z2459,Z2459⟩,⟨Z3428,(R Z7744 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R (R (R Z4924 u14 14) u22 22) u32 32),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R Z1787 u36 36),Z5474,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2665,(R Z6254 u28 28),Z2665,Z2665⟩,Z3712⟩,⟨⟨Z897,(R Z5025 u14 14),Z897,Z897⟩,⟨(R u121 Z2121 121),(R Z5650 u32 32),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2877 u103 103),(R Z6843 u28 28),(R Z2877 u103 103),(R Z2877 u103 103)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4111 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,(R (R Z5063 u22 22) u84 84),Z971,Z971⟩,⟨Z2186,(R (R Z5670 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u57 Z2940 57),(R Z6995 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z247,(R Z4433 u32 32),Z247,Z247⟩,⟨Z1223,(R Z5219 u22 22),Z1223,Z1223⟩,⟨Z2334,Z5761,Z2334,Z2334⟩,⟨Z3257,Z7518,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z431 65),Z4602,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1591 93),(R Z5297 u22 22),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u57 Z2518 57),Z5998,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3519⟩,⟨⟨Z705,(R Z4963 u14 14),Z705,Z705⟩,⟨Z1928,(R (R (R (R Z5587 u32 32) u36 36) u100 100) u102 102),Z1928,Z1928⟩,⟨(R Z2745 u61 61),Z6382,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4185 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1067 93),(R (R Z5120 u32 32) u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2220,(R (R Z5686 u36 36) u100 100),Z2220,Z2220⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7134 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4477 u36 36) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R (R (R Z5248 u22 22) u36 36) u100 100),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2402,Z5788,Z2402,Z2402⟩,⟨Z3337,(R Z7592 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R Z515 u12 12),Z4659,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u1 Z1672 1),(R Z5436 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6086,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3611⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4993 u14 14) u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1997 7),(R (R Z5603 u32 32) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2821 u102 102),(R Z6546 u28 28),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4239 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5146 u84 84) u102 102),Z1129,Z1129⟩,⟨Z2242,(R (R Z5703 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z7291,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4499 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1389,(R (R Z5264 u22 22) u102 102),Z1389,Z1389⟩,⟨Z2434,Z5819,Z2434,Z2434⟩,⟨Z3384,Z7675,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1735 u36 36),(R Z5461 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2635 u52 52),Z6182,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3671⟩,⟨⟨(R u65 Z849 65),(R (R Z5011 u14 14) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2086 57),(R Z5621 u32 32),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2853,Z6802,Z2853,Z2853⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4338,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5171 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u76 Z2287 76),(R Z5730 u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u116 Z3117 116),(R Z7418 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4552 u102 102),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5280 u22 22),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5849,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3445,(R Z7751 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4928 u14 14) u22 22),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1805,Z5485,Z1805,Z1805⟩,⟨(R u116 Z2703 116),(R Z6294 u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3722⟩,⟨⟨(R Z913 u84 84),(R Z5036 u14 14),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2128 121),(R (R (R Z5654 u36 36) u100 100) u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6866,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4119 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5067 u22 22) u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2194,(R (R Z5674 u36 36) u100 100),Z2194,Z2194⟩,⟨(R u57 Z2947 57),(R Z7000 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4440 u32 32),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1231 u84 84),(R (R (R Z5236 u22 22) u32 32) u102 102),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2344 u125 125),Z5768,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7528 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z460 26),Z4618,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1597,(R Z5303 u22 22),Z1597,Z1597⟩,⟨(R u121 Z2535 121),Z6018,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3546⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4980 u14 14) u32 32) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5591 u32 32) u36 36) u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2761,(R Z6410 u28 28),Z2761,Z2761⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4205 u22 22) u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1106,(R (R (R Z5129 u36 36) u84 84) u100 100),Z1106,Z1106⟩,⟨Z2225,(R (R Z5690 u36 36) u100 100),Z2225,Z2225⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4482 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5252 u22 22) u36 36) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2408,Z5795,Z2408,Z2408⟩,⟨Z3352,Z7609,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z523 76),Z4671,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1694 65),(R (R (R Z5443 u36 36) u100 100) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2590 116),Z6114,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3633⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z4997 u14 14) u36 36) u100 100),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z2052 u36 36),(R (R Z5607 u32 32) u102 102),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2829,(R Z6566 u28 28),Z2829,Z2829⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4248 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5150 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,(R (R Z5707 u36 36) u100 100),Z2254,Z2254⟩,⟨(R u121 Z3056 121),(R Z7322 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4505 u36 36) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1393,(R Z5268 u22 22),Z1393,Z1393⟩,⟨Z2443,Z5829,Z2443,Z2443⟩,⟨Z3390,Z7709,Z3390,Z3390⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z4911 u14 14) u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5466,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u116 Z2642 116),Z6198,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3689⟩,⟨⟨(R u65 Z856 65),(R Z5015 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2095 57),(R Z5629 u32 32),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2862,Z6813,Z2862,Z2862⟩,Z3860⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4353,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1175 71),(R Z5177 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2310,(R Z5740 u102 102),Z2310,Z2310⟩,⟨(R u126 Z3207 126),(R Z7428 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4564,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1571,(R Z5285 u22 22),Z1571,Z1571⟩,⟨Z2482,Z5870,Z2482,Z2482⟩,⟨Z3470,(R Z7760 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4934 u14 14) u22 22),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1817 u103 103),Z5490,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R (R Z6310 u28 28) u80 80),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3733⟩,⟨⟨Z919,(R Z5045 u14 14),Z919,Z919⟩,⟨Z2145,(R (R (R Z5658 u36 36) u100 100) u102 102),Z2145,Z2145⟩,⟨(R u116 Z2905 116),Z6882,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4050 u14 14) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33611 ok33611)
