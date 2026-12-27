import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s31549 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864776899690758172) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 8633995046589074866204) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 8191102041038283653128) (lf 114912724033677) (lf 114912724033677)) (lf 16040943791)) (node (node (lf 614411) (lf 900825483422728203) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 1035953265466703912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262711230532) (lf 882787997316579350) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 210014640521278)) (node (node (lf 1286291) (lf 1035953265466703883) (lf 1286291) (lf 1286291)) (node (lf 8338874188302428700867) (lf 8412670160794827784246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 761885) (lf 936857579513495588) (lf 761885) (lf 761885)) (lf 3277119)) (node (node (lf 4228112411) (lf 981896874993221656) (lf 4228112411) (lf 4228112411)) (node (lf 48933166948361) (lf 9150539935839179931724) (lf 48933166948361) (lf 48933166948361)) (lf 131407143526567) (lf 3506539))) (node (node (node (lf 1597575) (lf 100064618266664) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 9150638988642703196188) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 891787499989942280) (lf 7449731147) (lf 7449731147)) (lf 140753461969072)) (node (node (lf 112710479093893) (lf 1116998268757737479) (lf 112710479093893) (lf 112710479093893)) (node (lf 1556650) (lf 8043645201829859950636) (lf 1556650) (lf 1556650)) (node (lf 14967005383) (lf 936836688792289312) (lf 14967005383) (lf 14967005383)) (lf 3260681)) (node (node (lf 12282159251) (lf 900805692213133336) (lf 12282159251) (lf 12282159251)) (node (lf 125907840311491) (lf 8412616123096857378880) (lf 125907840311491) (lf 125907840311491)) (node (lf 14967070927) (lf 8191327237512327004198) (lf 14967070927) (lf 14967070927)) (lf 3293511)) (node (node (lf 35736342732825) (lf 1053968763756265496) (lf 35736342732825) (lf 35736342732825)) (node (lf 7969930299079227113608) (lf 8634103163766457532500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 66527500754985) (lf 3391869))) (node (node (node (lf 13221568645) (lf 126450682626059) (lf 13221568645) (lf 13221568645)) (node (lf 129753983303820) (lf 1035927976698888232) (lf 129753983303820) (lf 129753983303820)) (node (lf 5436465225) (lf 747674506507878412) (lf 5436465225) (lf 5436465225)) (lf 958549)) (node (node (lf 1302663) (lf 954875280248963148) (lf 1302663) (lf 1302663)) (node (lf 12953575599) (lf 8633995055385167888428) (lf 12953575599) (lf 12953575599)) (node (lf 66526426865689) (lf 7674728328156437577760) (lf 66526426865689) (lf 66526426865689)) (lf 3490073)) (node (node (lf 120407194837147) (lf 126450682626072) (lf 120407194837147) (lf 120407194837147)) (node (lf 8412670172895966150788) (lf 8486484164185122619456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 7674737355146901635140) (lf 7181492323) (lf 7181492323)) (lf 3391829)) (node (node (lf 15235080355) (lf 7379472334386467536924) (lf 15235080355) (lf 15235080355)) (node (lf 129206509461699) (lf 747674511809495052) (lf 129206509461699) (lf 129206509461699)) (lf 129207851638955) (lf 85763786211335))) (node (node (node (lf 22541666230281) (lf 1053936877918584843) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040452263) (lf 1117002666804314152) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 8191264172823892541452) (lf 5704933395) (lf 5704933395)) (lf 1693419988264583272)) (node (node (lf 9731940489) (lf 1053958868151468039) (lf 9731940489) (lf 9731940489)) (node (lf 17248559281) (lf 9150638997438796218412) (lf 17248559281) (lf 17248559281)) (node (lf 121510733373595) (lf 999887085186564128) (lf 121510733373595) (lf 121510733373595)) (lf 3457321)) (node (node (lf 10478164998020239958028) (lf 900825483422728216) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 8486430125394151096454) (lf 8634031099575349706824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678058756990325784612) (lf 972888577166475338) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3514795)) (node (node (lf 819750800901554310) (lf 8043645193033766928412) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162573) (lf 8191075019440519381000) (lf 59928820162573) (lf 59928820162573)) (lf 15906726061) (lf 119855827861528)))) (node (node (node (node (lf 286731) (lf 918820090991050763) (lf 286731) (lf 286731)) (node (lf 96218878664867) (lf 8486457122796149047324) (lf 96218878664867) (lf 96218878664867)) (node (lf 8707854109071898132676) (lf 7969786148149640167432) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1076488969238724782)) (node (node (lf 1663115) (lf 918839882200645643) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578646) (lf 1117019159478976552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832836821) (lf 891795196571336726) (lf 14832836821) (lf 14832836821)) (lf 2105537)) (node (node (lf 14295474309) (lf 1053968763756265483) (lf 14295474309) (lf 14295474309)) (node (lf 46734412161093) (lf 8412697182392592056374) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 122052770775076) (lf 14832853205) (lf 14832853205)) (lf 3440961)) (node (node (lf 10805829787) (lf 981901273039798296) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874249) (lf 9150566957436944203852) (lf 57729796874249) (lf 57729796874249)) (lf 131407143297191) (lf 3482023))) (node (node (node (lf 1335443) (lf 109960223064104) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 918828887084204072) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 936823496263729160) (lf 14027448523) (lf 14027448523)) (lf 958547)) (node (node (lf 7526974222789667537028) (lf 954873081225707592) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4362575917) (lf 9150449846254446313516) (lf 4362575917) (lf 4362575917)) (node (lf 1108007568621060294) (lf 7010510433512864399392) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3244301)) (node (node (lf 48930482233367) (lf 1026906483658555416) (lf 48930482233367) (lf 48930482233367)) (node (lf 112713432342661) (lf 7822338327135587500096) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376103969) (lf 7969786166841337839658) (lf 6376103969) (lf 6376103969)) (lf 3490121)) (node (node (lf 4362346521) (lf 819740897712603164) (lf 4362346521) (lf 4362346521)) (node (lf 972891882211803272) (lf 9150639019429028773972) (lf 972891882211803272) (lf 972891882211803272)) (lf 57731139051561) (lf 3506557))) (node (node (node (lf 1105927) (lf 819749693805658123) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 954868679756480552) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 747674510937079820) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147447)) (node (node (lf 1695903) (lf 1026932874287022156) (lf 1695903) (lf 1695903)) (node (lf 864796144030826654) (lf 8486457131592242069548) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66526426767385) (lf 8781532972581023940640) (lf 66526426767385) (lf 66526426767385)) (lf 3375389)) (node (node (lf 10671579283) (lf 864785690750451736) (lf 10671579283) (lf 10671579283)) (node (lf 12027628456416746422278) (lf 8634103152771341254720) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789603) (lf 7969903274725300846660) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 55528357437477) (lf 8412490002516081475612) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634004080183119200394) (lf 675614713312362504) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1062978719843958954) (lf 9328459800))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274916986924) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 35737416622121) (lf 1035940071326973992) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698586323) (lf 7305631311597431685142) (lf 14698586323) (lf 14698586323)) (lf 140754200477912)) (node (node (lf 11879456905) (lf 1117009263874179083) (lf 11879456905) (lf 11879456905)) (node (lf 5033730115) (lf 9150449851752004452406) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 936839987327189028) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391789)) (node (node (lf 10537361549) (lf 1026926274868150296) (lf 10537361549) (lf 10537361549)) (node (lf 57729259987013) (lf 8634058121173113978952) (lf 57729259987013) (lf 57729259987013)) (lf 15839568098) (lf 3424613)) (node (node (lf 26940786663461) (lf 9150449837458353291292) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344237589254090412032012) (lf 882780298319003656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906676941) (lf 128651921014808)))) (node (node (node (node (lf 548899) (lf 981870486713761803) (lf 548899) (lf 548899)) (node (lf 129204227498147) (lf 8486484144393913319452) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 7305793433487435923464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248936113)) (node (node (lf 80999653353768227677749252) (lf 954868683447631936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282290327) (lf 7822239236948668891180) (lf 12282290327) (lf 12282290327)) (node (lf 14967054547) (lf 7674566195271317061658) (lf 14967054547) (lf 14967054547)) (lf 3260675)) (node (node (lf 1237015) (lf 1117019160754192486) (lf 1237015) (lf 1237015)) (node (lf 55530505150469) (lf 8486529194683838267446) (lf 55530505150469) (lf 55530505150469)) (node (lf 14832803997) (lf 7305793449980110340134) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 10671579287) (lf 1117009263874179096) (lf 10671579287) (lf 10671579287)) (node (lf 114912455614661) (lf 8634112166567665778764) (lf 114912455614661) (lf 114912455614661)) (lf 1071983720075411622) (lf 3424633))) (node (node (node (lf 872488965) (lf 116557292929064) (lf 872488965) (lf 872488965)) (node (lf 90673421238057828838834188) (lf 1035922479140667432) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198023) (lf 1071931485487693832) (lf 13893198023) (lf 13893198023)) (lf 811091)) (node (node (lf 1187979) (lf 1026930675263766600) (lf 1187979) (lf 1187979)) (node (lf 1564735) (lf 8412616112101741101100) (lf 1564735) (lf 1564735)) (node (lf 1108007568620961942) (lf 7969741125347505913888) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3260687)) (node (node (lf 10330573015638421454856) (lf 94560953106456) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 125908377247941) (lf 8633995066380284166208) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585318752055656528) (lf 7674728336952530599984) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3391821)) (node (node (lf 106113677893777) (lf 954848888546983964) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291179273090748661770) (lf 8634112174264247173210) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13355938164705535475786) (lf 3408255))) (node (node (node (lf 581639) (lf 918828887084204043) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 1053947873035026472) (lf 11879702699) (lf 11879702699)) (node (lf 14027432137) (lf 7969786150348663422988) (lf 14027432137) (lf 14027432137)) (lf 16712130791)) (node (node (lf 3288473613) (lf 1053954470104891403) (lf 3288473613) (lf 3288473613)) (node (lf 1441187619047702560) (lf 8486484153190006341676) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136903762026697) (lf 891800694129475616) (lf 136903762026697) (lf 136903762026697)) (lf 3490077)) (node (node (lf 8043492070650799079562) (lf 981879282806915096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12027736546106338197510) (lf 7822338331533634011208) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15772442819) (lf 972885278631592004) (lf 15772442819) (lf 15772442819)) (lf 3473755)) (node (node (lf 1368103) (lf 7379517370382741323804) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 675614717875765256) (lf 1679437) (lf 1679437)) (lf 7315742797) (lf 105562176487448))) (node (node (node (lf 900799099506311300) (lf 954863182198259723) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215841098488869093392) (lf 1026937269984591912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728707) (lf 972859988789985302) (lf 1728707) (lf 1728707)) (lf 1711431637323710524)) (node (node (lf 14027202705) (lf 1035947770123173978) (lf 14027202705) (lf 14027202705)) (node (lf 13624713411) (lf 8412616117599299239990) (lf 13624713411) (lf 13624713411)) (node (lf 999919527894007962) (lf 1071947978161569828) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 14832378013) (lf 918844280247222296) (lf 14832378013) (lf 14832378013)) (node (lf 44535120453641) (lf 9150611991234194735176) (lf 44535120453641) (lf 44535120453641)) (lf 1892455) (lf 3359079)) (node (node (lf 57727649128487) (lf 8412616103305648078876) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912724082885) (lf 999873890375467016) (lf 114912724082885) (lf 114912724082885)) (lf 7449960551) (lf 136347495104523)))) (node (node (node (node (lf 1335429) (lf 1035913683047514123) (lf 1335429) (lf 1335429)) (node (lf 15771984035) (lf 8634103132980131954716) (lf 15771984035) (lf 15771984035)) (node (lf 6376005711) (lf 8781532959386884407304) (lf 6376005711) (lf 6376005711)) (lf 140753462198480)) (node (node (lf 95118293082253) (lf 1026926274868150283) (lf 95118293082253) (lf 95118293082253)) (node (lf 2039991) (lf 9150404810258172526636) (lf 2039991) (lf 2039991)) (node (lf 16577716441) (lf 891797395594592282) (lf 16577716441) (lf 16577716441)) (lf 3383707)) (node (node (lf 10256524826167014998022) (lf 1117021359777448042) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 112713432342723) (lf 9150639002936354357302) (lf 112713432342723) (lf 112713432342723)) (node (lf 778331) (lf 7969885243834116915238) (lf 778331) (lf 778331)) (lf 3162439)) (node (node (lf 14966579351) (lf 1117012562409111576) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013061) (lf 8486484175180238897236) (lf 119311039013061) (lf 119311039013061)) (lf 66527500755045) (lf 3539321))) (node (node (node (lf 4630618117) (lf 119856096297000) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 918834384642424872) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 7231844329804901122060) (lf 16040714439) (lf 16040714439)) (lf 1859795)) (node (node (lf 1695889) (lf 1035937872303685643) (lf 1695889) (lf 1695889)) (node (lf 4228309039) (lf 7822338316140471222316) (lf 4228309039) (lf 4228309039)) (node (lf 8120901717) (lf 7969786161343779700768) (lf 8120901717) (lf 8120901717)) (lf 3227927)) (node (node (lf 10404098780955983101962) (lf 112155286634520) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8412670172896167502018) (lf 8486457142587358347328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585317652275527712) (lf 972874283515314224) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3539277)) (node (node (lf 105563922071696) (lf 1053928081825529884) (lf 105563922071696) (lf 105563922071696)) (node (lf 120410282221763) (lf 9150639028225121796196) (lf 120410282221763) (lf 120410282221763)) (lf 13355938164155175485482) (lf 3539327))) (node (node (node (lf 1630343) (lf 981879282806915083) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 981894675969933352) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 7969876222341210996748) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577781943)) (node (node (lf 5435957257) (lf 981901273039798283) (lf 5435957257) (lf 5435957257)) (node (lf 12953575601) (lf 8634103141776224976940) (lf 12953575601) (lf 12953575601)) (node (lf 12765570287955625000986) (lf 936836690403262496) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195173)) (node (node (lf 10478164982626875817996) (lf 1116987273641295896) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127007486189767) (lf 9150503904843137646664) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731139018789) (lf 936857581124190278) (lf 57731139018789) (lf 57731139018789)) (lf 3375457)) (node (node (lf 88859811120682653817520134) (lf 9150404801462079504412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 7231844327605877866504) (lf 59928551710789) (lf 59928551710789)) (lf 7315497005) (lf 109960491499544))) (node (node (node (lf 1138699) (lf 1035927976698888203) (lf 1138699) (lf 1138699)) (node (lf 106114751766673) (lf 1026940568519524392) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 747680008495218710) (lf 1744981) (lf 1744981)) (lf 17181802716)) (node (node (lf 1269907) (lf 1117012562409111559) (lf 1269907) (lf 1269907)) (node (lf 14161600707) (lf 8043699250522946633782) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 96764002959396) (lf 6241869901) (lf 6241869901)) (lf 3424567)) (node (node (lf 2214846491) (lf 1035937872303685656) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852101) (lf 8043735291414593568844) (lf 48933703852101) (lf 48933703852101)) (lf 61029808136231) (lf 3359083)) (node (node (lf 57727112224777) (lf 7822338307344378200092) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 7231871349203642138632) (lf 112713566560397) (lf 112713566560397)) (lf 7449927727) (lf 774704900767711243))))) (node (node (node (node (node (lf 286725) (lf 900805696441352220) (lf 286725) (lf 286725)) (node (lf 58827026571307) (lf 9150503880653881835548) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510062301325) (lf 747672311913824264) (lf 121510062301325) (lf 121510062301325)) (lf 16040911055)) (node (node (lf 1155211) (lf 900825487919087680) (lf 1155211) (lf 1155211)) (node (lf 1499191) (lf 1053967664244621352) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 7674737329858134196246) (lf 14564368595) (lf 14564368595)) (lf 210014103650366)) (node (node (lf 14295474323) (lf 1053967664244621323) (lf 14295474323) (lf 14295474323)) (node (lf 1613893) (lf 8486457137089800208438) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 108858631045156) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 4228112407) (lf 1026932871938015256) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 8412697194487219961932) (lf 57729259970569) (lf 57729259970569)) (lf 127008828350631) (lf 3539307))) (node (node (node (lf 1204363) (lf 100059182333963) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 819749693805658152) (lf 33538124898341) (lf 33538124898341)) (node (lf 6375989319) (lf 8781541966586139164680) (lf 6375989319) (lf 6375989319)) (lf 140753327751344)) (node (node (lf 112711552835717) (lf 1116998269764829248) (lf 112711552835717) (lf 112711552835717)) (node (lf 1556634) (lf 8412580083304722071596) (lf 1556634) (lf 1556634)) (node (lf 14161600663) (lf 972865486348124192) (lf 14161600663) (lf 14161600663)) (lf 3293449)) (node (node (lf 12282224791) (lf 918820090991050776) (lf 12282224791) (lf 12282224791)) (node (lf 125908377182403) (lf 8486403099391829803072) (lf 125908377182403) (lf 125908377182403)) (node (lf 14967070879) (lf 972868785957175334) (lf 14967070879) (lf 14967070879)) (lf 3342663)) (node (node (lf 2214830105) (lf 1117019159478976536) (lf 2214830105) (lf 2214830105)) (node (lf 936859236700815496) (lf 9150611997831264501844) (lf 936859236700815496) (lf 936859236700815496)) (lf 57731273269289) (lf 3416479))) (node (node (node (lf 1155205) (lf 136348502523944) (lf 1155205) (lf 1155205)) (node (lf 129754184654988) (lf 1116992771199516712) (lf 129754184654988) (lf 129754184654988)) (node (lf 5436448841) (lf 972854491231846412) (lf 5436448841) (lf 5436448841)) (lf 2023543)) (node (node (lf 1433735) (lf 954875276826345483) (lf 1433735) (lf 1433735)) (node (lf 12953575583) (lf 9150503889449974857772) (lf 12953575583) (lf 12953575583)) (node (lf 8120901705) (lf 7969876233336327274528) (lf 8120901705) (lf 8120901705)) (lf 3522841)) (node (node (lf 10537361555) (lf 128649974317080) (lf 10537361555) (lf 10537361555)) (node (lf 8412670172896167501956) (lf 8634058116775067467840) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 7969885260326791331908) (lf 15504023779) (lf 15504023779)) (lf 3424597)) (node (node (lf 15235113123) (lf 7527046286976412385308) (lf 15235113123) (lf 15235113123)) (node (lf 129207314800843) (lf 909815093511405600) (lf 129207314800843) (lf 129207314800843)) (lf 1071986469458690250) (lf 85770966892568))) (node (node (node (lf 40133852274697) (lf 1053936880133685292) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040583343) (lf 954875276826345512) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 909804097522712588) (lf 6107586627) (lf 6107586627)) (lf 1693419988264583256)) (node (node (lf 10805715085) (lf 1053958870097805396) (lf 10805715085) (lf 10805715085)) (node (lf 17248559265) (lf 7379562420672666271798) (lf 17248559265) (lf 17248559265)) (node (lf 122610245066907) (lf 1071944679627227168) (lf 122610245066907) (lf 122610245066907)) (lf 3522857)) (node (node (lf 10805813403) (lf 918839882200645656) (lf 10805813403) (lf 10805813403)) (node (lf 1646665) (lf 9150539933640156676168) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 972891875701358672) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539297)) (node (node (lf 1035923583015338118) (lf 8412580074508629049372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 720650714149552136) (lf 51132458639373) (lf 51132458639373)) (lf 1941733) (lf 125353386082328)))) (node (node (node (node (lf 548875) (lf 954848888546885643) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 8634031075386093895708) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 792708308187611144) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040960209)) (node (node (lf 1155085) (lf 954868679756480519) (lf 1155085) (lf 1155085)) (node (lf 12819292327) (lf 1117021358502264872) (lf 12819292327) (lf 12819292327)) (node (lf 14564368581) (lf 936831192845123606) (lf 14564368581) (lf 14564368581)) (lf 3187075)) (node (node (lf 1745053) (lf 1117019159478976519) (lf 1745053) (lf 1745053)) (node (lf 55530505183301) (lf 8486484158687564480566) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832853197) (lf 130849266532388) (lf 14832853197) (lf 14832853197)) (lf 3473729)) (node (node (lf 10805829783) (lf 1026937269984591896) (lf 10805829783) (lf 10805829783)) (node (lf 57730333745161) (lf 8486529206778466173004) (lf 57730333745161) (lf 57730333745161)) (lf 135805189808295) (lf 3252619))) (node (node (node (lf 1597587) (lf 109960491499560) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 954857684640038952) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027448519) (lf 8191327221019652587528) (lf 14027448519) (lf 14027448519)) (lf 958515)) (node (node (lf 7527046280383705464964) (lf 981894678989979720) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362575901) (lf 7527172396562072010796) (lf 4362575901) (lf 4362575901)) (node (lf 999917878626533526) (lf 7231871362397781671968) (lf 999917878626533526) (lf 999917878626533526)) (lf 3162383)) (node (node (lf 48929945346057) (lf 1035913683047514136) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377215173) (lf 8043699256020504772672) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376071201) (lf 792726999885283370) (lf 6376071201) (lf 6376071201)) (lf 3195211)) (node (node (lf 4362346513) (lf 864776894657396764) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 8486529214475047567450) (lf 1663051) (lf 1663051)) (lf 66527500509225) (lf 3539325))) (node (node (node (lf 73735) (lf 864785690750451723) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 981890277923356712) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 7453250294686092181516) (lf 114912858317001) (lf 114912858317001)) (lf 974951)) (node (node (lf 1695919) (lf 1026932871938015243) (lf 1695919) (lf 1695919)) (node (lf 1581121) (lf 8634031084182186917932) (lf 1581121) (lf 1581121)) (node (lf 14564368585) (lf 7674737335355692335136) (lf 14564368585) (lf 14564368585)) (lf 3391773)) (node (node (lf 120407194820755) (lf 900814488306286616) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217785703672605851654) (lf 9150611986836148224064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772475619) (lf 7969930296323065118788) (lf 15772475619) (lf 15772475619)) (lf 3359067)) (node (node (lf 55528088969221) (lf 8486276978811053899804) (lf 55528088969221) (lf 55528088969221)) (node (lf 8634058124478226456714) (lf 6493929528659879837704) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1071985919098699946) (lf 94567060045848))) (node (node (node (lf 79791760605864921497911300) (lf 864791193073483830) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416605737) (lf 1053954470104891432) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916739) (lf 7969714098252183502870) (lf 14295916739) (lf 14295916739)) (lf 893021)) (node (node (lf 14026940553) (lf 1026940568519524359) (lf 14026940553) (lf 14026940553)) (node (lf 5570601027) (lf 7527172402059630149686) (lf 5570601027) (lf 5570601027)) (node (lf 999920078253867162) (lf 972868784883023908) (lf 999920078253867162) (lf 999920078253867162)) (lf 3457325)) (node (node (lf 14832345243) (lf 1035933474257109016) (lf 14832345243) (lf 14832345243)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (lf 15369781444) (lf 3457381)) (node (node (lf 22542605918217) (lf 7527172387765978988572) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 891787497707962376) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906676909) (lf 128649974185995)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658555399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 8634058096983858167836) (lf 15772000427) (lf 15772000427)) (node (lf 8707854109071898083468) (lf 7674728314962298044424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040730801)) (node (node (lf 81000833945388945089052676) (lf 981890280943468608) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16577388711) (lf 8043600165833586163756) (lf 16577388711) (lf 16577388711)) (node (lf 14564352199) (lf 7305793443383040573466) (lf 14564352199) (lf 14564352199)) (lf 3318163)) (node (node (lf 30238247673875) (lf 1117021358502264839) (lf 30238247673875) (lf 30238247673875)) (node (lf 55531042021381) (lf 8634103147273783115830) (lf 55531042021381) (lf 55531042021381)) (node (lf 14832738461) (lf 7674728331454972461094) (lf 14832738461) (lf 14832738461)) (lf 3178821)) (node (node (lf 12819095707) (lf 1026940568519524376) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125765) (lf 9150621000632472748108) (lf 119310502125765) (lf 119310502125765)) (lf 1108012517094375590) (lf 3449251))) (node (node (node (lf 2483101701) (lf 116553870016523) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 1053936877918584872) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 7969669056758351577100) (lf 14966972619) (lf 14966972619)) (lf 679987)) (node (node (lf 1187975) (lf 1026930672914726923) (lf 1187975) (lf 1187975)) (node (lf 4362592311) (lf 8486403088396713525292) (lf 4362592311) (lf 4362592311)) (node (lf 1108007568218308758) (lf 8191102054232423186464) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3293455)) (node (node (lf 1261056276323049480) (lf 100059182333976) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 117111747289221) (lf 9150503900445091135552) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585318752055656480) (lf 7969876242132420296752) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3440973)) (node (node (lf 88521290514576) (lf 981870486713860124) (lf 88521290514576) (lf 88521290514576)) (node (lf 99740291233317385788735498) (lf 9150621008329054142554) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13355938164705535475754) (lf 3441023))) (node (node (node (lf 1122439) (lf 954857684640038923) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 1116998268757737512) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 792710507210866700) (lf 114912724066449) (lf 114912724066449)) (lf 2040055)) (node (node (lf 5435957261) (lf 1117004866834595916) (lf 5435957261) (lf 5435957261)) (node (lf 11806208975238779502624) (lf 8634058105779951190060) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 136354006204616) (lf 7674755349754201849888) (lf 136354006204616) (lf 136354006204616)) (lf 3522845)) (node (node (lf 1286173) (lf 1026915279751708696) (lf 1286173) (lf 1286173)) (node (lf 113812943986883) (lf 8412634141893413404744) (lf 113812943986883) (lf 113812943986883)) (node (lf 15772442787) (lf 8781650085962545086532) (lf 15772442787) (lf 15772442787)) (lf 3490139)) (node (node (lf 56628540153895) (lf 7822239228152575868956) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 720650709586149384) (lf 44535388921925) (lf 44535388921925)) (lf 7315742765) (lf 105557411430411))) (node (node (node (lf 900799099506311300) (lf 981884783385329718) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783085) (lf 1035944469373550632) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 999881586956861462) (lf 1728659) (lf 1728659)) (lf 2105581)) (node (node (lf 7674638256168252833928) (lf 1035947767908483083) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 14161584323) (lf 8486403093894271664182) (lf 14161584323) (lf 14161584323)) (node (lf 1810525) (lf 972870983906312228) (lf 1810525) (lf 1810525)) (lf 3244337)) (node (node (lf 14832345229) (lf 954873077803057176) (lf 14832345229) (lf 14832345229)) (node (lf 57730333745223) (lf 8634112164368642523208) (lf 57730333745223) (lf 57730333745223)) (lf 61029942616135) (lf 3408231)) (node (node (lf 57727112241161) (lf 8486403079600620503068) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301387) (lf 74773770305544) (lf 121510062301387) (lf 121510062301387)) (lf 7449960527) (lf 136348770959384)))) (node (node (node (node (lf 1597573) (lf 1053928081825431563) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 9150611967044938924060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449747535) (lf 7674737322161552801800) (lf 7449747535) (lf 7449747535)) (lf 140753462198448)) (node (node (lf 112710479126669) (lf 1035933476472012864) (lf 112710479126669) (lf 112710479126669)) (node (lf 2040001) (lf 7379562415175108132908) (lf 2040001) (lf 2040001)) (node (lf 14967054487) (lf 972862188887408666) (lf 14967054487) (lf 14967054487)) (lf 3178761)) (node (node (lf 10256632915856673923078) (lf 85764591550488) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 117111478853827) (lf 7527172407557188288576) (lf 117111478853827) (lf 117111478853827)) (node (lf 778319) (lf 8191246172719034187814) (lf 778319) (lf 778319)) (lf 3211591)) (node (node (lf 14966841503) (lf 1035953265466703896) (lf 14966841503) (lf 14966841503)) (node (lf 114912455598217) (lf 8634058127770183745620) (lf 114912455598217) (lf 114912455598217)) (lf 57731273498697) (lf 3187075))) (node (node (node (lf 4630814725) (lf 125353386082344) (lf 4630814725) (lf 4630814725)) (node (lf 96768634470540) (lf 954863182198259752) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040845519) (lf 7674566187574735667212) (lf 16040845519) (lf 16040845519)) (lf 16510632146)) (node (node (lf 1302667) (lf 1053952273028038728) (lf 1302667) (lf 1302667)) (node (lf 4228309023) (lf 8043699245025388494892) (lf 4228309023) (lf 4228309023)) (node (lf 5973385241) (lf 792721502327144480) (lf 5973385241) (lf 5973385241)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 116553870016536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 7822338331541218279556) (lf 8634031095177303195712) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1859683) (lf 7305793463174249873470) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 2617548835) (lf 1116978477548240924) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 9150639029324633423974) (lf 129206375243971) (lf 129206375243971)) (lf 130307900137643) (lf 9059893259))) (node (node (node (lf 1122313) (lf 1026915279751708683) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 1026930672914726952) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 882782499758440460) (lf 1728595) (lf 1728595)) (lf 2023607)) (node (node (lf 3288604689) (lf 1026937269984591883) (lf 3288604689) (lf 3288604689)) (node (lf 12953575585) (lf 9150611975841031946284) (lf 12953575585) (lf 12953575585)) (node (lf 12765570287955624935450) (lf 8191327234213792120864) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162407)) (node (node (lf 10478164998020239958042) (lf 900819985864507416) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 15503794375) (lf 8043735289215570313288) (lf 15503794375) (lf 15503794375)) (node (lf 59930162274341) (lf 8191327255104513048646) (lf 59930162274341) (lf 59930162274341)) (lf 3408225)) (node (node (lf 88859811120685952419553286) (lf 7379562406379015110684) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 7305631303900850290696) (lf 42336231399437) (lf 42336231399437)) (lf 1941739) (lf 112159246352408))) (node (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 1035947767908483112) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632900) (lf 7969786155846221561878) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7449862207)) (node (node (lf 1728659) (lf 1117012563415990362) (lf 1728659) (lf 1728659)) (node (lf 15235342531) (lf 8412634131997808754742) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 936856480001851428) (lf 6241869853) (lf 6241869853)) (lf 3244349)) (node (node (lf 2214846487) (lf 1053952271081603096) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874309) (lf 8412670172889455689804) (lf 57729796874309) (lf 57729796874309)) (lf 108203214782563847118798886) (lf 3391851)) (node (node (lf 57727649128457) (lf 8043699236229295472668) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871693) (lf 7305658325498614562824) (lf 130305886871693) (lf 130305886871693)) (lf 13503516619794991923246) (lf 819740903148535836))))) (node (node (node (node (node (lf 548869) (lf 900805692213133323) (lf 548869) (lf 548869)) (node (lf 58826892337187) (lf 8043735265026314502172) (lf 58826892337187) (lf 58826892337187)) (node (lf 121509793800333) (lf 8781397851398063046664) (lf 121509793800333) (lf 121509793800333)) (lf 16040911023)) (node (node (lf 1269899) (lf 918839882200645639) (lf 1269899) (lf 1269899)) (node (lf 34638307581975) (lf 1117018059967332392) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916741) (lf 7969885235038023893014) (lf 14295916741) (lf 14295916741)) (lf 2105593)) (node (node (lf 1745043) (lf 1117018059967332363) (lf 1745043) (lf 1745043)) (node (lf 55530505150531) (lf 8634031089679745056822) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241820701) (lf 114356189265956) (lf 6241820701) (lf 6241820701)) (lf 3375425)) (node (node (lf 6375596055) (lf 1053954470104891416) (lf 6375596055) (lf 6375596055)) (node (lf 57730333810761) (lf 8486484170782192386124) (lf 57730333810761) (lf 57730333810761)) (lf 135805726941383) (lf 3285391))) (node (node (node (lf 1335435) (lf 105562176487464) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 864785690750451752) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 7969930263337716285448) (lf 7449731143) (lf 7449731143)) (lf 974965)) (node (node (lf 112711552966797) (lf 1116998268757737483) (lf 112711552966797) (lf 112711552966797)) (node (lf 12752076954) (lf 8486367059599694495788) (lf 12752076954) (lf 12752076954)) (node (lf 16577716423) (lf 87967909838880) (lf 16577716423) (lf 16577716423)) (lf 3178765)) (node (node (lf 819742003734659206) (lf 954848888546885656) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 117111747322053) (lf 8633977051981774651456) (lf 117111747322053) (lf 117111747322053)) (node (lf 122610177917086) (lf 999890383721447462) (lf 122610177917086) (lf 122610177917086)) (lf 3408201)) (node (node (lf 4362346525) (lf 1117021358502264856) (lf 4362346525) (lf 4362346525)) (node (lf 972888033719779464) (lf 8634112170965712289876) (lf 972888033719779464) (lf 972888033719779464)) (lf 66527500738633) (lf 3441021))) (node (node (node (lf 13221601413) (lf 136347495235595) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 900825483422728232) (lf 3288719399) (lf 3288719399)) (node (lf 5436448785) (lf 76972793561100) (lf 5436448785) (lf 5436448785)) (lf 991351)) (node (node (lf 1695879) (lf 981896874993221643) (lf 1695879) (lf 1695879)) (node (lf 12819292335) (lf 8043735273822407524396) (lf 12819292335) (lf 12819292335)) (node (lf 5973286937) (lf 8191237162221244547104) (lf 5973286937) (lf 5973286937)) (lf 3162395)) (node (node (lf 120407060603027) (lf 136347495235608) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 9150566950839874437184) (lf 1630279) (lf 1630279)) (node (lf 15772459235) (lf 8191246189211708604484) (lf 15772459235) (lf 15772459235)) (lf 3473749)) (node (node (lf 124256223805603) (lf 7822194192156302082076) (lf 124256223805603) (lf 124256223805603)) (node (lf 129207314768067) (lf 107759992111172) (lf 129207314768067) (lf 129207314768067)) (lf 1071986469458690218) (lf 9060024344))) (node (node (node (lf 40134926082057) (lf 1116987274648551468) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715651750) (lf 981896874993221672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586579) (lf 972854492306014220) (lf 6107586579) (lf 6107586579)) (lf 1693419988130267224)) (node (node (lf 11879456909) (lf 1053958868151468043) (lf 11879456909) (lf 11879456909)) (node (lf 1153027620231053472) (lf 7822284278442500816950) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 122610245001371) (lf 792724797103849508) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 88521223397517) (lf 954868679756480536) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453701) (lf 8412697192288196706376) (lf 44535120453701) (lf 44535120453701)) (node (lf 107598678076773038304034852) (lf 999917871512141912) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3375461)) (node (node (lf 1035927981061849222) (lf 8486367050803601473564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 747672307484622856) (lf 59928551661581) (lf 59928551661581)) (lf 1941709) (lf 126452897726488)))) (node (node (node (node (lf 286739) (lf 954848892238331932) (lf 286739) (lf 286739)) (node (lf 129204361732267) (lf 9150539909450900865052) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707800064226900869260) (lf 7231979435594699227144) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16040960177)) (node (node (lf 42333143932933) (lf 954868683179196480) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819292311) (lf 7379517379178834346028) (lf 12819292311) (lf 12819292311)) (node (lf 14832804037) (lf 972859989864153110) (lf 14832804037) (lf 14832804037)) (lf 3195139)) (node (node (lf 1745029) (lf 1117019160485757030) (lf 1745029) (lf 1745029)) (node (lf 55531042054213) (lf 8634058111277509328950) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832853149) (lf 7969786164642314584102) (lf 14832853149) (lf 14832853149)) (lf 3506497)) (node (node (lf 12819112095) (lf 1035944469373550616) (lf 12819112095) (lf 12819112095)) (node (lf 99135754527527676485877828) (lf 8634103159368411021388) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1108016365720846534) (lf 3375481))) (node (node (node (lf 1597603) (lf 112159246352424) (lf 1597603) (lf 1597603)) (node (lf 90673421238059478307651620) (lf 981879282806915112) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966989007) (lf 972852293282758664) (lf 14966989007) (lf 14966989007)) (lf 974947)) (node (node (lf 7527046286980775231620) (lf 981894679258415176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4094009373) (lf 7822320301741961707564) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568621060246) (lf 7305658338692754096160) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211535)) (node (node (lf 48930482233353) (lf 1053928081825431576) (lf 48930482233353) (lf 48930482233353)) (node (lf 117111478853765) (lf 8412634137495366893632) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376005665) (lf 7969876238833885413418) (lf 6376005665) (lf 6376005665)) (lf 3244363)) (node (node (lf 87045020344130017658339344) (lf 900805692213231644) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 8634103167064992415834) (lf 58829979623499) (lf 58829979623499)) (lf 1925227) (lf 3359103))) (node (node (node (lf 188423) (lf 900814492534374444) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1026926274868150312) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 7969759128750899150860) (lf 14027448525) (lf 14027448525)) (lf 974903)) (node (node (lf 7600842271574581133446) (lf 1035940073541779532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356260897) (lf 9150539918246993887276) (lf 35738356260897) (lf 35738356260897)) (node (lf 16711885013) (lf 7969885240535582031904) (lf 16711885013) (lf 16711885013)) (lf 3440925)) (node (node (lf 14698143899) (lf 918828887084204056) (lf 14698143899) (lf 14698143899)) (node (lf 12027736542807803314182) (lf 9150620994035402981440) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504007363) (lf 936856481612562500) (lf 15504007363) (lf 15504007363)) (lf 3391835)) (node (node (lf 10773096719422698307588) (lf 8633850931400998748188) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058123378647646346) (lf 7231799291609604079624) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1941613) (lf 94560952975371))) (node (node (node (lf 110510650499205) (lf 900819990092513334) (lf 110510650499205) (lf 110510650499205)) (node (lf 35737416572945) (lf 1117004865827602472) (lf 35737416572945) (lf 35737416572945)) (node (lf 14295916691) (lf 8191075027137100775446) (lf 14295916691) (lf 14295916691)) (lf 892989)) (node (node (lf 11879587985) (lf 1026940570868416602) (lf 11879587985) (lf 11879587985)) (node (lf 5033746499) (lf 7822320307239519846454) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253801626) (lf 999890383049900068) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522861)) (node (node (lf 121506572230797) (lf 1053947873035026456) (lf 121506572230797) (lf 121506572230797)) (node (lf 48933703852103) (lf 8486529204579442917448) (lf 48933703852103) (lf 48933703852103)) (lf 129757741859012) (lf 3506533)) (node (node (lf 57727112241189) (lf 7822320292945868685340) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939107644646129676) (lf 936823494652755976) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906480301) (lf 136347495104519)))) (node (node (node (node (lf 1106053) (lf 1026906483658555403) (lf 1106053) (lf 1106053)) (node (lf 11745452195) (lf 9150566931048665137180) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 7969876220142187741192) (lf 5436465227) (lf 5436465227)) (lf 15906513073)) (node (node (lf 81000834017446539126980612) (lf 981890277923356683) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974220062870) (lf 8412535047308448284716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564352151) (lf 7969876230037792391194) (lf 14564352151) (lf 14564352151)) (lf 3350935)) (node (node (lf 30238650343447) (lf 1117021359509012586) (lf 30238650343447) (lf 30238650343447)) (node (lf 97926090784102505085681668) (lf 9150611981338590085174) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 995415378645057692) (lf 7969876236634862157862) (lf 995415378645057692) (lf 995415378645057692)) (lf 3195205)) (node (node (lf 14966579355) (lf 1035947767908483096) (lf 14966579355) (lf 14966579355)) (node (lf 110514274869385) (lf 9150639015030982262860) (lf 110514274869385) (lf 110514274869385)) (lf 1108016365720617126) (lf 3473785))) (node (node (node (lf 4630585349) (lf 119855827861544) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 1116987273641295912) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 7453178237092054122508) (lf 16040714443) (lf 16040714443)) (lf 2023651)) (node (node (lf 1302673) (lf 1026930675532202056) (lf 1302673) (lf 1302673)) (node (lf 4362592303) (lf 8633977040986658373676) (lf 4362592303) (lf 4362592303)) (node (lf 1777753) (lf 747685506053357600) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 1269787) (lf 105557411561496) (lf 1269787) (lf 1269787)) (node (lf 125907840311429) (lf 8043735284817523802176) (lf 125907840311429) (lf 125907840311429)) (node (lf 1585318752055590944) (lf 882802290967740464) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3457357)) (node (node (lf 105563922088092) (lf 1026906483658653724) (lf 105563922088092) (lf 105563922088092)) (node (lf 120410416455883) (lf 9150639022727563657306) (lf 120410416455883) (lf 120410416455883)) (lf 13355938164705535279146) (lf 3473791))) (node (node (node (lf 1237127) (lf 981879282806915079) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 918844280247222312) (lf 12819243183) (lf 12819243183)) (node (lf 14027432081) (lf 7969849200743446724620) (lf 14027432081) (lf 14027432081)) (lf 16712130743)) (node (node (lf 2214731785) (lf 1117004865827602443) (lf 2214731785) (lf 2214731785)) (node (lf 1441187619047604256) (lf 9150566939844758159404) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1794139) (lf 7969903254934091546656) (lf 1794139) (lf 1794139)) (lf 3244321)) (node (node (lf 18143888236557) (lf 1035922479140667416) (lf 18143888236557) (lf 18143888236557)) (node (lf 13490512067) (lf 8486421118188385828936) (lf 13490512067) (lf 13490512067)) (node (lf 8634112179769926238370) (lf 1071964470836527172) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3539291)) (node (node (lf 88858040197222780681601030) (lf 8043600157037493141532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 6125039683181291503624) (lf 44535388921869) (lf 44535388921869)) (lf 7315693645) (lf 105562444922904))) (node (node (node (lf 109960357789828) (lf 981884780365135883) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702701) (lf 1053958868151468072) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 7969741119849947774998) (lf 14698569923) (lf 14698569923)) (lf 2105565)) (node (node (lf 1812127763) (lf 1053962168632688730) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 8633977046484216512566) (lf 15235326147) (lf 15235326147)) (node (lf 761947) (lf 93465468026916) (lf 761947) (lf 761947)) (lf 3326257)) (node (node (lf 990879889489084556) (lf 981894675969933336) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964745) (lf 9150620998433449492552) (lf 48933166964745) (lf 48933166964745)) (lf 61029942616103) (lf 3424615)) (node (node (lf 26940786647049) (lf 8633977032190565351452) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849541) (lf 1071931485487136776) (lf 121509793849541) (lf 121509793849541)) (lf 7449960495) (lf 85770966990876)))) (node (node (node (node (lf 1204359) (lf 1116978478555529244) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 8634112140179386712092) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7969885227341442498568) (lf 5302214727) (lf 5302214727)) (lf 130857723101360)) (node (node (lf 112711552868493) (lf 1035933474257109003) (lf 112711552868493) (lf 112711552868493)) (node (lf 16644571318) (lf 7527136367765052981292) (lf 16644571318) (lf 16644571318)) (node (lf 16577667271) (lf 747685501624156192) (lf 16577667271) (lf 16577667271)) (lf 3211529)) (node (node (lf 10256632915856606773254) (lf 774704900767711256) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 125907571876035) (lf 7822320312737077985344) (lf 125907571876035) (lf 125907571876035)) (node (lf 778271) (lf 891803992664358950) (lf 778271) (lf 778271)) (lf 3227975)) (node (node (lf 1318945) (lf 1053967664244621336) (lf 1318945) (lf 1318945)) (node (lf 119310502109321) (lf 9150566961834990714964) (lf 119310502109321) (lf 119310502109321)) (lf 57731273498665) (lf 3219847))) (node (node (node (lf 9463472261) (lf 125351036780555) (lf 9463472261) (lf 9463472261)) (node (lf 129754184655018) (lf 981884780365135912) (lf 129754184655018) (lf 129754184655018)) (node (lf 1712209) (lf 7969714092754625363980) (lf 1712209) (lf 1712209)) (lf 991349)) (node (node (lf 1433739) (lf 1053952271081603083) (lf 1433739) (lf 1433739)) (node (lf 11732417495893667069982) (lf 8412634126500250615852) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 66526426865737) (lf 7969849211738563002400) (lf 66526426865737) (lf 66526426865737)) (lf 3293463)) (node (node (lf 10404368998033136959498) (lf 119852807553048) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412634141899923931268) (lf 9150539929242110165056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6913040483) (lf 7969876249829001691198) (lf 6913040483) (lf 6913040483)) (lf 3342673)) (node (node (lf 2885984291) (lf 6715389547731715719196) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 720650715021967368) (lf 129207314784459) (lf 129207314784459)) (lf 131407411962027) (lf 105562176487435))) (node (node (node (lf 22541666164741) (lf 1026915282369413164) (lf 22541666164741) (lf 22541666164741)) (node (lf 16040452267) (lf 1035937872303685672) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 891789699013197836) (lf 6107603027) (lf 6107603027)) (lf 2039929)) (node (node (lf 5436088337) (lf 1035944471588290644) (lf 5436088337) (lf 5436088337)) (node (lf 17248559295) (lf 8634112148975479734316) (lf 17248559295) (lf 17248559295)) (node (lf 12765561280206010400794) (lf 972865487422292000) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227943)) (node (node (lf 85837127663781805736280076) (lf 981884780365135896) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15503777987) (lf 8412670170690432434248) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076773038304280644) (lf 972886378143219782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440993)) (node (node (lf 127005875298467) (lf 7527136358968959959068) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162629) (lf 7674566185375712411656) (lf 59928820162629) (lf 59928820162629)) (lf 15906726117) (lf 112159514787864))) (node (node (node (lf 221195) (lf 1116992771199516683) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 1053962166686400552) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 7305793441184017317910) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 210014640652382)) (node (node (lf 10403111059) (lf 1117012562409111563) (lf 10403111059) (lf 10403111059)) (node (lf 14161633475) (lf 9150503894947532996662) (lf 14161633475) (lf 14161633475)) (node (lf 761941) (lf 972885277557686308) (lf 761941) (lf 761941)) (lf 3277117)) (node (node (lf 4228128799) (lf 1117002666804314136) (lf 4228128799) (lf 4228128799)) (node (lf 44535120437257) (lf 8486457149184428113996) (lf 44535120437257) (lf 44535120437257)) (lf 108203214755541699262988326) (lf 3441003)) (node (node (lf 10920940892388331929636) (lf 8412634117704157593628) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 121510062301381) (lf 7674593206973476683784) (lf 121510062301381) (lf 121510062301381)) (lf 16040943847) (lf 819740897712504843))))) (node (node (node (node (node (lf 155659) (lf 918820090991050759) (lf 155659) (lf 155659)) (node (lf 10994466657705893576714) (lf 8412670146501176623132) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886822541) (lf 7231916385199915925512) (lf 130305886822541) (lf 130305886822541)) (lf 131407411994799)) (node (node (lf 1400971) (lf 918839886160166976) (lf 1400971) (lf 1400971)) (node (lf 11437512784544503578662) (lf 1053968763756265512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510599237829) (lf 8191246163922941165590) (lf 121510599237829) (lf 121510599237829)) (lf 17249018049)) (node (node (lf 1286277) (lf 1117018061242564708) (lf 1286277) (lf 1286277)) (node (lf 55531042021443) (lf 9150539923744552026166) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241755165) (lf 118754235842596) (lf 6241755165) (lf 6241755165)) (lf 3408193)) (node (node (lf 6375858207) (lf 1117004865827602456) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852041) (lf 8634058123372137234508) (lf 48933703852041) (lf 48933703852041)) (lf 135805726941351) (lf 3342703))) (node (node (node (lf 1597579) (lf 105557411561483) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 900814488306286632) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449862223) (lf 8191291192222633558024) (lf 7449862223) (lf 7449862223)) (lf 958563)) (node (node (lf 6346382602072256233604) (lf 918844284206678088) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1392794) (lf 8633941012189639344172) (lf 1392794) (lf 1392794)) (node (lf 14966907031) (lf 6494001599448057430048) (lf 14966907031) (lf 14966907031)) (lf 3195149)) (node (node (lf 18143619768329) (lf 981870486713761816) (lf 18143619768329) (lf 18143619768329)) (node (lf 125907840344261) (lf 9150485886046581620800) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376104025) (lf 1071947978162110502) (lf 6376104025) (lf 6376104025)) (lf 3457353)) (node (node (lf 2214797329) (lf 774704900767809564) (lf 2214797329) (lf 2214797329)) (node (lf 972891882211819656) (lf 9150621005030519259220) (lf 972891882211819656) (lf 972891882211819656)) (lf 66527500738601) (lf 3473789))) (node (node (node (lf 1613957) (lf 136348770959400) (lf 1613957) (lf 1613957)) (node (lf 7449485359) (lf 918839882200645672) (lf 7449485359) (lf 7449485359)) (node (lf 5436416017) (lf 7969741114352389636108) (lf 5436416017) (lf 5436416017)) (lf 8121147495)) (node (node (lf 1433759) (lf 981896878281670732) (lf 1433759) (lf 1433759)) (node (lf 12819292319) (lf 8412670155297269645356) (lf 12819292319) (lf 12819292319)) (node (lf 8120901657) (lf 882793494874718240) (lf 8120901657) (lf 8120901657)) (lf 3244315)) (node (node (lf 14698127515) (lf 819749693805658136) (lf 14698127515) (lf 14698127515)) (node (lf 56630151028807) (lf 8486529200181396406336) (lf 56630151028807) (lf 56630151028807)) (node (lf 15369789635) (lf 891820485338775620) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 55528088969251) (lf 8043555121041219354652) (lf 55528088969251) (lf 55528088969251)) (node (lf 8043708269824413548682) (lf 108859503738950) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1071986469458493610) (lf 2684551179))) (node (node (node (lf 79790579942186610048679940) (lf 1116987273641295883) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1450033) (lf 1026932871938015272) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 6125039690877872898070) (lf 1745107) (lf 1745107)) (lf 17249018073)) (node (node (lf 14026940557) (lf 1117009264881107028) (lf 14026940557) (lf 14026940557)) (node (lf 4765294659) (lf 8043645207327418089526) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 891803990382395428) (lf 120410684874907) (lf 120410684874907)) (lf 3375405)) (node (node (lf 121506840682651) (lf 981890277923356696) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933166964805) (lf 8486484168583169130568) (lf 48933166964805) (lf 48933166964805)) (node (lf 129757741859012) (lf 1071975465952804952) (lf 129757741859012) (lf 129757741859012)) (lf 3391845)) (node (node (lf 1035927981531652230) (lf 8633941003393546321948) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100344827939109294114947140) (lf 792708304429416456) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1941677) (lf 126450682494987)))) (node (node (node (node (lf 548883) (lf 981870486713761799) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 8412697168098940895260) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132620) (lf 7969849198544423469064) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248936145)) (node (node (lf 42334217805837) (lf 954868679756480523) (lf 42334217805837) (lf 42334217805837)) (node (lf 16577454263) (lf 7527091331768779194412) (lf 16577454263) (lf 16577454263)) (node (lf 990910679573217476) (lf 999881587628425238) (lf 990910679573217476) (lf 990910679573217476)) (lf 3227907)) (node (node (lf 116558702723204) (lf 1117019159478976523) (lf 116558702723204) (lf 116558702723204)) (node (lf 55531042086981) (lf 9150566945342316298294) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832804045) (lf 792724800862027814) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 14966595743) (lf 1053958868151468056) (lf 14966595743) (lf 14966595743)) (node (lf 99135754527527676485861384) (lf 9150611993433217990732) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1108016365720846502) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 112155286634507) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1026915279751708712) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730831) (lf 999873891047030792) (lf 16040730831) (lf 16040730831)) (lf 974931)) (node (node (lf 81605370723245044590002182) (lf 1026930672914726919) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1423172670715166748) (lf 8043681230626878980140) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1108004269683425430) (lf 7674593220167616217120) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3244303)) (node (node (lf 1261056276323049494) (lf 1116978477548142616) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 125907571875973) (lf 8486421113790339317824) (lf 125907571875973) (lf 125907571875973)) (node (lf 5973352481) (lf 8191264189316566958122) (lf 5973352481) (lf 5973352481)) (lf 3375437)) (node (node (lf 106113677910173) (lf 918820090991149084) (lf 106113677910173) (lf 106113677910173)) (node (lf 99739700883462732043010058) (lf 9150612001129799385178) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 61030211084363) (lf 3383707))) (node (node (node (lf 319495) (lf 918828887084204039) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1035933474257109032) (lf 7449600047) (lf 7449600047)) (node (lf 14027448521) (lf 765688909446594572) (lf 14027448521) (lf 14027448521)) (lf 7986798647)) (node (node (lf 1140957193) (lf 1035940071326973963) (lf 1140957193) (lf 1140957193)) (node (lf 1441187619047702576) (lf 8412697176895033917484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16711885001) (lf 8191246169420499304480) (lf 16711885001) (lf 16711885001)) (lf 3473693)) (node (node (lf 14698111123) (lf 954857684640038936) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106405347334) (lf 9150639008433912496192) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504007331) (lf 8781587035567761784900) (lf 15504007331) (lf 15504007331)) (lf 3440987)) (node (node (lf 10773348921001831055364) (lf 9150359765465805717532) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 7969669054559328321544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7315742821) (lf 100064618266648))) (node (node (node (lf 79174032212100) (lf 954863185621057590) (lf 79174032212100) (lf 79174032212100)) (node (lf 91880723694654925561987088) (lf 981901273039798312) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1794259) (lf 720658410730946582) (lf 1794259) (lf 1794259)) (lf 761917)) (node (node (lf 14027071633) (lf 1026940568519524363) (lf 14027071633) (lf 14027071633)) (node (lf 13356277955) (lf 8043681236124437119030) (lf 13356277955) (lf 13356277955)) (node (lf 990912328639266970) (lf 91266444738596) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801)) (node (node (lf 10805813389) (lf 1116998268757737496) (lf 10805813389) (lf 10805813389)) (node (lf 57729796874311) (lf 8634103157169387765832) (lf 57729796874311) (lf 57729796874311)) (lf 15839568068) (lf 3539301)) (node (node (lf 26940786663433) (lf 8043681221830785957916) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114897932) (lf 972852292208590856) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1957999) (lf 136348502523928)))) (node (node (node (node (lf 1204357) (lf 1026906486276390940) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 8486529180390187106332) (lf 15772016811) (lf 15772016811)) (node (lf 5436465223) (lf 882780300735184904) (lf 5436465223) (lf 5436465223)) (lf 17248690353)) (node (node (lf 112709673787525) (lf 1026926277217255488) (lf 112709673787525) (lf 112709673787525)) (node (lf 1581239) (lf 8633895976193365557292) (lf 1581239) (lf 1581239)) (node (lf 14967054535) (lf 882790196339834906) (lf 14967054535) (lf 14967054535)) (lf 3514795)) (node (node (lf 84022336846697872777953286) (lf 1117021358502264843) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97926681079912863791333380) (lf 9150620988537844842550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 882796793409601574) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 12819095703) (lf 1053962166686400536) (lf 12819095703) (lf 12819095703)) (node (lf 119311039013063) (lf 8412697198885266473044) (lf 119311039013063) (lf 119311039013063)) (lf 9076870067985174806694) (lf 3506553))) (node (node (node (lf 2483134469) (lf 119852807553035) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577771) (lf 900819985864507432) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966972615) (lf 6125039685380314759180) (lf 14966972615) (lf 14966972615)) (lf 2023635)) (node (node (lf 1433745) (lf 1035937874518523976) (lf 1433745) (lf 1433745)) (node (lf 4362592287) (lf 9150485875051465343020) (lf 4362592287) (lf 4362592287)) (node (lf 5973385289) (lf 7969759139746015428640) (lf 5973385289) (lf 5973385289)) (lf 3162391)) (node (node (lf 50029859676187) (lf 109955994943512) (lf 50029859676187) (lf 50029859676187)) (node (lf 125908377182341) (lf 8412670166292385923136) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585318751787155488) (lf 891809490222497840) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3490125)) (node (node (lf 105563922088080) (lf 1035913683047612444) (lf 105563922088080) (lf 105563922088080)) (node (lf 129206509478091) (lf 9150621013826612281444) (lf 129206509478091) (lf 129206509478091)) (lf 13355929156955920744490) (lf 3506559))) (node (node (node (lf 1368199) (lf 981879285827190828) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 954873077803057192) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 7674728317161321299980) (lf 14027399313) (lf 14027399313)) (lf 2023655)) (node (node (lf 3288473609) (lf 981901276059746388) (lf 3288473609) (lf 3288473609)) (node (lf 1441187618913386528) (lf 8486529189186280128556) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765570287955625001034) (lf 909815092638990368) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3178789)) (node (node (lf 51129505521677) (lf 1053936877918584856) (lf 51129505521677) (lf 51129505521677)) (node (lf 13893181639) (lf 8633995070778330677320) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 7969930297422576746566) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 8412535038512355262492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458688581) (lf 6493974564656153624584) (lf 51132458688581) (lf 51132458688581)) (lf 7315693613) (lf 109960223064088))) (node (node (node (lf 109960827576454) (lf 1026920777309929483) (lf 109960827576454) (lf 109960827576454)) (node (lf 12953460911) (lf 1117009263874179112) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 8191102048734865047574) (lf 14698569875) (lf 14698569875)) (lf 1941725)) (node (node (lf 1237139) (lf 1053962166686400523) (lf 1237139) (lf 1237139)) (node (lf 13624729795) (lf 7822338321638029361206) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 972874282441244708) (lf 6241869909) (lf 6241869909)) (lf 3359031)) (node (node (lf 1302559) (lf 1026930672914726936) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 9150639012831959007304) (lf 57729259986953) (lf 57729259986953)) (lf 57731273252903) (lf 3457383)) (node (node (lf 57727649128485) (lf 9150485866255372320796) (lf 57727649128485) (lf 57727649128485)) (node (lf 130305886871749) (lf 6494001586253917896712) (lf 130305886871749) (lf 130305886871749)) (lf 7449927759) (lf 85764591550475)))) (node (node (node (node (lf 1335431) (lf 1116978477548142603) (lf 1335431) (lf 1335431)) (node (lf 26941055131685) (lf 9150620974244193681436) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 8191246156226359771144) (lf 6375989323) (lf 6375989323)) (lf 1153052362329948336)) (node (node (lf 95118293049477) (lf 1053947873035026443) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819194011) (lf 7822284272944942678060) (lf 12819194011) (lf 12819194011)) (node (lf 14564253847) (lf 891800691847495712) (lf 14564253847) (lf 14564253847)) (lf 3227913)) (node (node (lf 10671546515) (lf 864776894657298456) (lf 10671546515) (lf 10671546515)) (node (lf 117111747289283) (lf 8043681241621995257920) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376087631) (lf 936839988938145830) (lf 6376087631) (lf 6376087631)) (lf 3260743)) (node (node (lf 2214846489) (lf 1117018059967332376) (lf 2214846489) (lf 2214846489)) (node (lf 972891882211819716) (lf 8486529211176512684116) (lf 972891882211819716) (lf 972891882211819716)) (lf 66527500755017) (lf 3375485))) (node (node (node (lf 1122437) (lf 126452897726504) (lf 1122437) (lf 1122437)) (node (lf 1062946280693907596) (lf 1026920777309929512) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465229) (lf 720652913172807692) (lf 5436465229) (lf 5436465229)) (lf 958565)) (node (node (lf 1695883) (lf 1117002667811340360) (lf 1695883) (lf 1695883)) (node (lf 12953575607) (lf 8486421102795223040044) (lf 12953575607) (lf 12953575607)) (node (lf 48933972287513) (lf 7305793446681575456800) (lf 48933972287513) (lf 48933972287513)) (lf 3424537)) (node (node (lf 10671595675) (lf 125351036780568) (lf 10671595675) (lf 10671595675)) (node (lf 8412670170696942895236) (lf 8412697187890150195264) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 972881980096708670) (lf 7181475939) (lf 7181475939)) (lf 3375445)) (node (node (lf 11476983971) (lf 7084324429206577840156) (lf 11476983971) (lf 11476983971)) (node (lf 120410416439491) (lf 720652914045222924) (lf 120410416439491) (lf 120410416439491)) (lf 131407411765419) (lf 126452897726475))) (node (node (node (lf 40133852209157) (lf 1035922479140667403) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819226791) (lf 1053952271081603112) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 7969903243938975268876) (lf 5704933443) (lf 5704933443)) (lf 13872496543863466164312)) (node (node (lf 5436219409) (lf 1035944469373550603) (lf 5436219409) (lf 5436219409)) (node (lf 12953460897) (lf 9150620983040286703660) (lf 12953460897) (lf 12953460897)) (node (lf 122610379350171) (lf 8781623044573571514400) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 10478164998020038606860) (lf 1116992771199516696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 15503843527) (lf 8486457146985404858440) (lf 15503843527) (lf 15503843527)) (node (lf 107598678076773038304280612) (lf 999907975907491910) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490145)) (node (node (lf 127005875364007) (lf 7822284264148849655836) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 7969714090555602108424) (lf 44535388872717) (lf 44535388872717)) (lf 15906726093) (lf 116557292929048))) (node (node (node (lf 352267) (lf 900825487650652224) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 1117012562409111592) (lf 12953460881) (lf 12953460881)) (node (lf 12544308438262509879364) (lf 7969876227838769135638) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 210014640652350)) (node (node (lf 14161240211) (lf 1117012563684425818) (lf 14161240211) (lf 14161240211)) (node (lf 15235375299) (lf 8043735279319965663286) (lf 15235375299) (lf 15235375299)) (node (lf 761933) (lf 107759119400996) (lf 761933) (lf 761933)) (lf 3244351)) (node (node (lf 2080595991) (lf 954875276826345496) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745221) (lf 8634031101774372962380) (lf 57730333745221) (lf 57730333745221)) (lf 131407143526599) (lf 3457387)) (node (node (lf 10920940892388331913224) (lf 8486421093999130017820) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 130306155323589) (lf 7969741112153366380552) (lf 130306155323589) (lf 130306155323589)) (lf 16040943823) (lf 864776894657298443))))))
set_option maxRecDepth 524288 in
private def p31549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1904240447f8c8211fa23ec64108f90ece04083b28cc318f433046658c7a199223dc64108f5159631f85648abb18fc2ae455f8c7e157a3b4c7930ee91be63c986f88d7f1e4c35f47618f261da2398c7a30f411c463d187308dd31e8c37446cb8f461b2a347c78b0d1d1a8e3cd86a28e1f1c4438746ed8e221bb2371c7110dc51b4e38886d28d871c44361475f8ec21d7a3a9c7610ea51d1e3b087468e6f1d8439b47298ec21ca2368c7610da11dfe3c4877e8eef1e243bb47358f121cd2393c7890e4d1dae3c4876a8ef31ebc3bc47718f5e1dc2381c7030f0d1cf6381873c855f1e1415747158f3a1c5236cc79d0db119c63d586708f4b1ea433847a18f4219c23cfc79f0ce11bf63d386708df71e9433842af8dfa0aba348c6fb055d004e34880128d1f1a3c00941ad81aa012c0d64e2d80ae38b26e3c0871b8d370e0438dc2878f02241e340ad810602b2055c0830155078602b81e0879302241e443cd81120f320f2c05703c9078e02b81e283cf015c0f3421b810e086a1b0c05906c1049602a812480ef014c03b40a9810602a2053c083014d01ce029807281ff021407f4151810a0542729c6511bd939461318e1c835b06b4033418b8316383602a8e0c9c9f154401746eb8f121baa726c5ed0479366e2678d9a9c97149437fc46f09dd1b7636e878b0dfd392622884088d8b1e6c3624e4780560d0271fc085032a38fa722c35b095d390e12e86088d630a5414e40af8d6202ba037c03d00a601ba720c0f10856033271fc0f11c7b10b406646db8db6025270ac3ad14b11af638c869a8d5702bc35e86aa9c2718f46bb471b8e361cae3ce872a9c23021c12880cc879702241e5477b84fa03323abc0af1c2a04621e7c089079d1b7e02b8253019906060c0807d0dbd1c063bd87a30de71ec433e400d850a003236fc0f5050a384a363c03101291af63cd873b08911ad635a80ae8d6f122c26946b38096049c08c46a38d5602ba34fc6b303ad075636380ae822f1a7c379400d8096045c3ab86df03aa003400186b6822f012c35186bd022d1b1e35887850e011ae635c86c68d1b004c0578e110d1938ee12b86088e2f1e2c38b4e3981ee3812391c7030e451b6e36d80ae8d5b1ab40574e3784ae186271ace2f05ad1b560728280835b1b540d64e338d3e1aa2103c07f040d388e31e8e229c630aa413582d69c33014c70c4e2f8f221c22716c25303c138ae3308e298ce21e3c3d187a08dc31e243704e2786b612ca331c63d08ba130427b86628d2f1a5c3a34e259b7614ca711c6450cc138863d8874d8f461d326f8cdf11af11e463c987908e831e8c3a04e1981d2386270fc5991b05387621780cc9c3710ec292469581c21a52700c0b501763802702c055032e381236ac6d50d3f1e2c34f406f81c201ba709c04d015e385408e46ef8dde09c26c2c6810f5b19c46c287ac8db71aac3cd86a48d2b020c01e80a68d271c8c05786950d691a2e36d86df0d161a4c34d87211c251abe35780ae9c27384c035471d8f161c72378c6df0eae1c82353c2ed06a1045e0338001022d0246048826f0d4e1e743784e19807e01ba70bce15015d1ae63c586b89c2b1ae43c586ae9c2700141a547198f361c62708c79d0d59383e05a82809c1b03dc09246b7822e019c35b879b0d3536760448d9c9c171a4c36f4e098f62381e3d1877a9c0b0a3409246b38dbe02bc34986b29c0709bc377c0af0dde1e6c3554e018086029a03ac05300e937fe322867f1ae6197a038c04100e137f621e84089aef19146bb4dfb864a37e6287848e8383070431d4dc58a263712331c47d0e8e198c34bc6970f2d37de28081a30a65026e04d84129beb191c2cf865e8d331e3434c87ad1be719143404de184ce0b3a29ac6710a6a37843d04df18c5e1a026f7c75f0d2e1c341684ded8d0a19a26f5c7051bd31a643d68de78c9a1a0237bc7af0ded37962988de38e8237863d1875a9bbf10f430c4ddd8c7a198a6edc5e51bb3142c33c4dd78a2637562f286788e871e4c3a1474b8e961ebc3644dd382661b0634b86c09ba31cfc6e7c7af0e9537366e4863a9b9709fc13b80cc9b9300a401585549b8f070c12e821a9b8b06c404d81749b87096410d4dc18a1e17a419884089b7f177c28583bd081136f62988dbb8f221e4c3ae4db98c9a0acc1434db7802e00ac19d4db598b208a469944b185ee12c26d9c08908620bdc1e74db194c62e042d38b7a9b5f36bc612836f183936be6d48c2906e6306a6d6c0b5017214926d5c0b9019206ca6d4c38506da30826d3c0590cae0d826d2c71f0d771e1435d4da3810e0a9a6d0c0bf018a00ba6cfc6710ed21e4c3d24d9d88660f3a6cdc6530cd1366630c862304ae365e21d80cc9b2b18d431c84ac9b27146429a41b980a601ba0dac1b9016a06d2258c08908620f1a255c4b10c6e12aa6c8c42b00b20e441778360873710b4292407180a603ac1cd80709b1f19c416787a10f461c1a6c6c649098e198a6c5c5130cf1362627c83ad0ba2135c6c3c6710e9636163d7879e9b0718f4330855f1b031e3c3b3c7a30ecd35fe1168d7d8ce21bac3c487a69af713e41d684dc9af313d426c4d778cc235d633f8d738f1a35c63d787ac81ff03fc0a84d6f8c7218dc2c9858d04c207826b6c63d0b56130c3324d6b8c7a1924331446d88d611b40174d6983a607f232fc63d0cbd) (ReplayFast.packedGroup 6 0x57c43c4f05891a3bc61cf890f0b9a3c321a1c8cf060622e4040807b11be140c77887330e863c1424043398672006c1a14c5f8bc63c32203c3f7080e317a788c3e91e1f0e7c4878f0d8d0a19e2785c0e701553c263a387a49e0f3a8c33c4f05897e1f9a1f4c4f300fa020403d84b71e0a3a3c479850b119e110c18483e90e661d0c2404f0589e6020403d87510e6a3c14479850b119e110c18483e89e0b1d3c3a184b709e619d433b839f121e117423d8303061a24042b386350cd13c0e28c84f50a653c062e78ea09dff084c77ec147054d3bee3a087670aba18c423d4ef98a060c3c1f64ef78bc619e277ac2db05453bce03e807b18aa0572775c50b0c8a15141de84e91dd6170a778c44307d13bbe388875a9ddb196c2594eeb8bde145c33e4ee98dfa1dfc2db4ee58c7215a21cfc39f1dca13f446f4ee582163b9440c4ee7866215b2772c501073d3b8e10982a69da7042c46f4ecd8a8a170a65bc2b1187b051c151439f987a237c25c8ec5073e30f446f84b9196e3b8c479808100f601fc29885171da61e3c36587110e82381c23e86311d9a19b41f585b7119e242476dc50b077a13a2766c07d00f63b32769cc3d1da6237a767c6d10f4935261f585b71a5b1de43974cb79dc611bc4794c958eb614c261ecc3d0216206462ac1a30fcd30f61cf86450fce131c29c8dbb1bb90e7e1cf84c70fcd0e7e76788df0c8a0e7c32f878f0f2e1d7c61e8ee510f130f676788df0d9601f403d852d02b221e60858818873f3b3c46f87bf00f201ec03f839f1a5a23cc6a485170a5a3254284846909d613a4023848b05e203e40178cb7189a30f40e181bf0c76311c14f865b18aa21e40c58285186532de178804702d20fe405480b901c60f2410c8cb6992b10f43df807900fa020403d807f1db6325424184eb09d203e426588b90886169446789010bca104c1dc8567008638062a4802e9a9310f43228ddd0f1e1e343cb8e071ae21d7c33e85330bde3a4c30c87e70d1206a444e4d2d8c8a01f404085191d2e136a64acd2d1a92316464a848f008605a4273846d01fe083c7004edb80fa01ec24485090a1e144462c8c95008602a407c80b502a10e7e76788df087a020403d830306f622e476d83a9073e00fc233848f1bf6142428884b118be03840544edb86f622e476784cb11bd3b6628c84da9d9f10f4040807f09723b8c4798ecf0eb61d04703847d090218c41818ed9119e36fc48485b70b9e17342b789009d9f12e477188f31d9e14b476d88191dcb37dc3f34ee380fa0204747845d1dc31d3c76fc74308f93b762db89089db714b425c8ed78c8a051c76b8ddc9db30c0c040807f07ba0c3c2db89010bc639b44844ed78c8a1e346b886811dab0ac41514ecf89723b3c2994ecd82be3b32769c4b91da319146ee4ecf8a3223cc25c86451d9e1e3c6ee4ecf88de145c03e807b0d960564766c8191d971434764c14709d53b1e34486789d8b1d6c3ae87411d871e4423e862f1bb93b060d485389d7f15242a3802e9d3b140474e4ebd8ef21e7a75dc43d0a613ae621e85389d6f11a42744eb5861e237a3bdc2750ef53a3e27b8e8e9d6738bc1684e938b9a3a4a758c5cd0cf13abe10985c49d5b09ec3114eab8a8a15a2754ce290cbd3a9e10982a09d4b13446f64ea38bbe17a448489011d43020403f8e90908308c40e488409d3f1e443be4e9d80fa01ec74dc2ab1d3306940ae4e978e9e3a563c88ddc9d27020403f85e30bb624044848e918a7e16da747c45d09b9002602787210e3a382c357800903ad3a3604180e3019938f628584ee9b4b0114054434b86961af635e806a883f063c0778e3c823b013420f8da502393a2e01a80d703f60e0c0354e898a96170a743c6bd00d13a1601e80a89d07148423784e89d0317b420844e389c603fa73fc49509d139f60c88124812b034c01c83df0129183630686789c9f154c72745858afe161431d4e7b8a2219e273cc51301550be617d82f90c7539de179833a9ceb10ac1b04e3388ce123a378c2e10cf1076637881d8812738cc0494e7383320492738c5df0b9139be2ef8d8a9cb3176c72c4e6d8a8a159a735c2570501185630b86150cf139a606584589ccf143c33c4e658bce0902731c2c30199365e0cd8d969cc3152c2e44e5f8996119c6fd4e5d85ce0d2272dc5ff019939460cb80551ca106b6179833e82ab00c40aa81ac9b2f098c6cb4e598a8a1722378c6f1069d395e2ed85c88027046435d80129cab10ac22c440381ce05cc20180a89c8300b419e4da98bc208f26d1c1971c191ebe38786708f57114431147a99b3e158a3d3c5e91b151e8e07781b28f4319c43cec70f05a10bce17a82f30c751e6e13182c88f2700fc0dc40918f4a1d7c2984037848a07a40688037045202423c5c0ef08b11e260ed86db8de20d2a048c07b01211a9e03d86da8d3f013c34f468b80a21a2a0c0c24b0301107e20f86a68f0f02146d1478580b23902359c17b0d651b1e03d86c68eeb0e1c6d4406b809601aa033c04b00cd01a602580688ac318fc2b045638c7e158a09cc07d0271025603d8094827701f409d413d80fa04f21a6c05106990d2e028834a876302041d8434980a20d221a8c05106a10d3e028834e83b3013c0ec41d7809e075a0edc04f03b50476026811c8233013408c411b809a046a1d7c081075d024e03d80928903)) (q (ReplayFast.packedGroup 6 0xa6c3e882b31bce1edc3af853109e613fc33c8fc38bca1f6a7e0c2b31bce3efe1678fbd8e1e1ee27ddc16b05453ee60f48c0a90d706a44354fb78fae06a443f4fb599820e0c66c4c8b99060ddc6454fb383a61f927d8c3fd0cf12f5e5ea81f117ad3ebe0f981fb194d32ce02b805319662f840f98ce099d3143433c4bed99d207cc5f64fad83d630a27d5c05900ae150c2c946a18d421c7c1b88349000a01a234fc5bf0b821632345c2450d3d075e34581d69f5318e40e24fa783763e5e12681d6807b00f47cb4717875e0c5438b872c9f4b10e41b04cbb997607bc65a4fa3819202e40db4fa1817202dc30443f987f20bc41e34f9f838207827cec2db05413e6e23882ff0c751886023833d0682122c1d3461d8c3a19cc3104f998a160ed47414f9781c201ca7cac1a91f273acc3324f918e861c227c7c6fd0efe16c27c6c77f0ea13e2e3c787670ab91d2e26c874b02b93e26323865e9f0f17641f34f8588ce3e0e32d863a9efb17547be4dfb807e01d2268c4d11bf53e061868f7f8a7e15727bec30b0b4a1572380c7010b613dee1868efa9edf0ab47b74f798cee05d402180aa9eef0ef42084f758a86159a7b9c3e71ee31cdc3b64f6f8bb2023c37e873507dd3db632d84a89ed719d433983b7081d3da627a851909ad3d9e2f680a5047d3d9618e832f005d391e00b8e469ec7175c15481c904d608ca7b0c2b31e1d398604480871cc13d7e2f8857a9ebb18f426185011e913d6e0e4856482f30224042850d09d905560bc81549eb33a8c2994f578e8e11ea7aac513081d3d4e2f7867e9ea3176c2fe861a9e9f1cc4431c78f0cc9217604480870baa174442e8e5910c53d3604180870bd609027a5c083010e09ec79c4e458cae39127a4ce950df53d1e29f855e9d8713f47614f458df61e447684ec38c7a12e43d286fb0e8e3b0a7a1c4bb1e83117423e4f3d811202142848f3c9e7f0eb42db4f3d88d213ba79dc67702e90a2637c811105113ce62f3823e9e6f1bf43b5855c9e6b1dfc2d94ebd9d7a16ca3d6c7ad0cfd3cce3a387971ad53cc628c84d89e5f022404286fe8d2f1a5c23e4edf9dbe1bea784cf0908f53aa631e8ea89e5b09640df81e29e570e0c0fc855914b53ca65388a630616295a793c5d30be21cc43d88f1e9e4b070c31d4f238c76070c1534f218e9a1d6c29943b3883a0bb41a8871b076507360f581bb03993c7e325867e9e3b03b40c680cc9e37063c0664f198bb6170a78bc02b18aa11b40874f158b3e359c69185791ab93c4e29f8d829e2336043304f0f85520b42252c471094a0bec31d46bd80aa1af2783c46f1d913c1629f856291933c14453830d11913c16187830911613bce31e8e299ad60aa47144ef18e861df2743ce8706911af602c84aa869f105c1b886bd069d3b7612a82c89da71c3c3aa4ea38ebe1e92750c08704b6033270bc5df0b891d5e12f81e08d7301343ab413982fe04e435c811898ab1534487c6590c7509e613c85ed013a08fa1f4c43107d1046e0bd8e170235242627e85310eb61d743a08791090211f41b4862f0cbd24062d988f38562237e10082a0919f18b433e48b9857e0a8228fc51f0be619f243ccd710cf9217e29e855e90831dc43b248198a661d7c3db47e78e861eca373c6450cc50e7e23784ea86870e7c487887910321b9c1a187e70f010d0e75083430fcf3b4c368884086873b4c1a188df0c821f9c75087a48fcf0d0c46f839f121e1f9c479484190f23bcc40c47e78cda3b4c43c881900fa01ec0af88791032315436987630d9a1d0c35f84b51da60e7c4878539099e1f9c45c848106fa04ca1a1c39f121e1334751885f0686210428788cf0baa174448089090a8a0cac2b348419da62102751ced31d421e9442f808100fe189c7518edc9da721e428088189d4718fc75589009d4321e440c839f121e1b9e15586e690bf21e440c85cd0bc63a8c48088cf0c7e3a8428389090f4a1784156885e90f321e41cf890f11e71a141cf890f1b360d0a43cc87911e60e7c48786e7096a01f404084f50a323b643a6875b0a6606a43f34eb588d237ea749c25b05912276234848e90f314341cf890f0d0a210433c85e5119e140c7694841873e243c040807b0d0a19e42e685e70bc63a4c2f2885f12021e0c3c088cf0da61cdc7898eb507d91ce62ed867886870e7c487868506850fa617b8360868722e403e808100f60d0c27983e911be143c2888509119e206447984431db21d443aa87350da60fac336815e86870d0c203885e86870d0c39c8e3311bd1ce642088b910f21ce418686790bc62402420c39f121e0aa4373c29b1139101e2f3867886870d0c37388df091a101c42f85ed1e1d1b9e1a1840710be17b478888b8880f22e41a186e711be21e41f4839f121e020403d88410552227434387e70cf212fc203487987d23bc2420c30311721ce632084fd096e1cbe78484808dcf0e7c487848d06623c5c480863f0bae042c40c86e70d0e22742808ecf1d391b9e2eb86e70bae01ec03f88408dcf1b9c3bc8f068687233c1a1872f0a0e21e2397c8cf06863c142468303010201ec1f6872f0e721de43698f190646240475089091e26217c2f08f149e2701f403d8f129e330c0c03d8081119e0d0c78283ed0e721b4c2468047067a178c78a4f139e263c5e15688789e2b19e41cf890f0d0e227474e88789e27) (ReplayFast.packedGroup 6 0x7a442184c3185a333c2204bc786c60dcc1b48d1303da2f1c42185a5107634c62a185689a27015c0298bff0d6e2fe240ec363068e32cc06280b308b2207430b8d12978f15dc5e34d138cf2143c2ca4c1f8c7218d4257481d80ae01642c88363068e32cc06280b308b221ac029861b0cea1a2440e8c1f108624342d18c579f72300a60fc05700b2164402984c31e2a30b45ff8bc783da20fa40ec05700b2164443580c5018202cc02a8021002a007c35b856f09a60a74241865b021612cc7c285250aaa3ddc1de85c70426029a2cac01d002a362c0874447903a069445143478302016402983471b5e30a21a3c05303020d8c43586b70237304c1b48c28806f030405980571982344c22381b305be05bc16581531a6200dc62b40d58a7a1572006c18110d6035408d800d0b2a0d1c5e2c4c3096e2426473871b8cae3eca2cac363018a02cc1b583751aa2358c6b2845907a20fc438d8d60801b046c02b80590b2217bc1b1886b00aa12d435b84d3091216541b589091a2e35345e28cb30c26324c69a800d198d1656435805700b216442f780551ab22f1c68e8c891966184c6498d3719a2003606b81ef048a049c0bd800d1aee1fba08dc05700b216441b1886b00aa0e2c1c1837702360d1c35b8d4518fa12640938fab0b290d1e02c8d5b0cae2f7208dc0c50166016460f8d431aae1164659860f1f6103560c08363018a03040598059068e03541c583830236307c6a18d57199a116465981b707fa3b1a60fc86b00b21adc6a08cbf09a632cc2448c9282370e0c1b1886b00b2015460f86b7023631f260fc38b10d6016402a8c850237049c3f7859f0fc903561b1886b1fa601646ac8cb300aa322402b8d1d10d601246ae84d30912324c66880d5024e1f943f787bb1f12191c3c68d711be619f42fb811a868f06041b1886b018a02cc02b805500920dac1bb83751212307c6a88d171a9a2f1422c8cb309a6143c6498cc701aa049c3f287ef0f7615e41a3811b1aed324e7638446983f0dd41bb818106c621ac06280c101661adc6b1845919660ff460f8cdd1d8e06da60fc37510d60d8c35b8377018a02cc0c08d6308b20ff465980571a4601541b58909024e1f942bc87e91acd242664686b719011c6e176841d018a03042b8852509aa1c6c1a847e98c1e19e22cac7ef0b4a1f8a2c8c5950c6a1642223c0c1016606da220c843121220c20c0cfc506fa0e1c60f8441088e0d8c435805900aa1fa40c08fcf0d6e0b8e63e8127197d060606080b300b2015c02a8021002a06cc0db816302e20b8c16d8ef70cf2179419e8c7d1a2234ec0c08c928fd31fa47e24fd98db2073a3f4c37d07120e1c60f844306c621ac02c87ef0fb619943c787950f1a1d9c3bb8d710fd21f8c6ae8d470662134a3f4cfd90fca1fa42f78fdb8c8a19f27ecc6470a7a15f42b081eb0f891fa602c80570cae165c29d854b0aba173c3f44fd7877a170a7eac10b0f85046e142824b02353f164358fc51fa7130c26287ee9f8f13942924fc586c621ac02c8c1f00a63074610837b0d6e3042690c5ed014a104a349c69306a1307e1b7837100a621ac1b1836d185a0d9435b8c168e371c6c1d74be18a1219e2464c5e50bb60f22435c29b17c212d44648c1f099e133414c886b1a423edc4548fd10eb235c47e38de69a43030405981b71f8a3484412801d002a043c02c80530042199c7e98c2106ca305c6eb833a9fa7016402b805306de2fac0f68bfa90d7030405981b710da21ac7e28d209fa313f42994fcd9bc612021a5c01100060d2a7e2c05900aa0e241b88fc39912049c6684d2180b2014c5f1836f17b5307e5f0866711923f0c60f80c50182149469084431bb21f6a7e1cbe1099e1f5a7adc5e30acd357e2eb8f5a9a43110c7e14c8f89ea361208acc8f1061044e08a81130d19322e34d87190691307e02c80531916357c1c48c1e99170dc41b78c2e985717ac33c4c2783d607bc7e282df19ed2f867e888c9087a01640298fcd184e30ac5f0805719163482615cbe100a6309c6154fd197c22324613805900a630ac1b88d5a9f9f016402a8371190a049c6664fcd874e20a25f0c29b17c223241c3843d00b2014c2978fcd02560e9c3eb4fcd818202cc0db8055184e31b25f0c8c9018202cc02981b70a5e309c5f04fcb83d207ac6044bdd818a030402c805517ba14927e2c05500a631c45f7812719453ed602b805500a62ffc63a812719613ece02c805519c3119c2574c8f91ba074c4374c8b83e63592643c7c51f661f3a464c8c90d7a309e06280c100b20154292865317bb11bc25748c99f8a133c61380c50182149426684991f9e199c643829b1bb6016402b8021002a0cec5ee8c8b19b2332c6608caf1f6a15dc45488b71f562322645c05900aa049c6458fb697bb01640298bdd1852306c60983691f6d321e06280b308b232cc6ec4c27818202cc7e58fc5099e321c3338053191e309c6598ccf891219e2647c05700aa323c7e68c76991f01646474cb3818a02cc2f28458990f133c7e28053018a02cc00e80150cce3f3c6438c2708b2375c0874c87853601646438c8f824e32cc6708ccf06ee20a2643c05900aa323c6438c6d06ee3eda7e7c0c101663f2a7e6c05900aa323c643837703e620a2412c1a910493f2e14d81b69f9321e43ac4fc7856621fa7e2c4b50cce3f1414c87ce9f8b))) (q (q (ReplayFast.packedGroup 6 0x1d7c29c50178f1e1982778cef108f9405609a82a2a02706940b050119d9e0582807cf8d201540360dc83a0a01711747b45009805e1dd6239863a8237046c3ba500788ba3a3c6e8847aa00b11cc0908eeca007146443c50018a322ed27ffc6750c453ff606f86aa9ff7373c3ac4ff9897212027fbcdbb0cc93fd66dd85388d331a646ee45b98a8217c42dc4ff38652104a7f8c77f0f6a19fa7f7ceb31ad53fb66b98d6a9fd71e447114fe9831203327f3c27b1a893f96398878f1c453f8e0d285949f133a7c7c44fe1896e12e45b84fdf896e12e45bb4fdd8f1e197a7eac1a312d1097612e861c9007002440148a9801222a27cac63f1f293f4e0d2815a872f0e5c2c84faf884e1a9a7cac5cf0a7e3ba23a5c4fb0e953dbe2838f6e9dd7131c7ca4e858bbe3baa60cc59918311a8606c86a099773ebc65d434f81b20d3a08ec1850239344e2e78e84978b10f45e2471d8bc21c7263ec37718f9060668981809e8713dc7a14f818b9e3e020e6c03303993c7612a8f1c827303d409c4fcf89ea3b623d5c5e50f55364e27a8d929f8b14347e24d35832a34d2690c5131a413c162e78f049e0f0acc6f34ecd8a1a3c1a73ec0fd1cf91b1e06786c69b1b18f46c64dc78bba3b3242ec5d910b9138e0ca84e28807010c20145bb8b7a371a11cc5bb07f608e4055cfb91f9e02aa764c3cb07920bf47644fcf8032006c10d80cb07913f1e31884dc9f8b051c2764fb9816e02e410d802d07913ece21d825d01993ec66be822e9f57132c2474f978dd208ba7c5c59d0392175c42f4f7784a6079a29bc5450bba15a20ebc0d703ad0d360ce853686970b9c1a641d78696075a7bac43b1d47066c2924e85861e3c126d7c98909f624925e2c371006d046e08d8dae8eeb046c61487751859046e5e2811a9cf30c3c1868a549b872e9c1878b9281c303847424d619386272418789c49ab711a42754d558c760bcc6a3c54f005d0d1e32283469a8b1a2430f4d37837e370a69ac4331f8d34062ef85510776170a667c5e7050132ce07681b69927195c2c6471d842608f2354c045014d02561738417012a1aa438e8348984717542ae4c198c8e14f47c58660980f17546c14bc780b2015425c87ef0956145c43547e98af23e5a3dfc0b3002a39e405346af89ee117423d468b8cfa35cc6ee45959d4614e22bac5fd0b21111e1b58d4c88830b5c29c875f0e19036e1588878806f324c1be83831ab10036285840e80130d8c06280b3001a351422080371a021164659800900a601643f48bdb1842015c5fd80db199e183c611857500b2015c2c8861b0fca1a2422340db8c2e333a004c36319660314059845900ae015402984230d5e2fe45e68c170fd206145ec8009180e185c3098595183213345e340098aee07c412280db00120d4400580110d151abe1b18423018a02cc22c8cb300ae015402982e706d22f443f4818517c6300c357860f199d1abe02c805700a6164460c8049049a15e43f287bf06a21c740d386ae9a03110401b8cfb80b2014c6808cfb1821340663e8c1706ca30a267dcc1b06f63082641c05900ae195c2c94c7d86de34da01bc05900ae00dc63e83831a3a33ec63e8383006e016464187e919a1320e641836319f631f41c180371a8a0314059845900b2015464481271a02199c667cccf0b29340668884d31d8e1f440d28fd4990733ec63e837d006e016468081eb1905344624484d29907015402c8c830f8a049c3f48cca99f731f41c1837d006e0d8c02c8cb31ab131f601b844100b231f4649cd410712351a63ec059088200dc02b8d1100aa31f41b18cb31a8e07cc3e281270fd232fa3ddc5e31ee900de3dd837706e20dac220836300aa00dc640c127190100de01b8cb3198e1fa66b08c928f770034220836b06e20ddc67d8185084635343dd805900ae012468b8d5b1a6a184c2c887e91aa933ee02a8c80806f00dc67d4f41849a1a9a220cd4506c6008400a848b08820cea78ac05900aa18e431a84b29aef14643f044418d6e199c2204d61818202cc0b881b29ab7035c0f782450d461ae434d800100cd351600685170d7934ee1b9837f182106060c08d430716351a0c0c3810301344e1b5837706ea35425e2c37506e20ddc6b148798d32388a3f4c5790fc91c7e6108367182d1106245859509161102349c4f71e8111060108015067e17a419d43478cbe21e43c64181870635720bdc65b0529046e08d83870712357208dcd570716356208cc7410901001e38f871d0d761abc0038118801b05ec435800d03020d8c02c805700a6046c2208c1b183a32cc26984891d8e0d1c3f485910fca111e0d4889a868f014c02c8363183632cc60e84d309123b1c02980590216111c2cf8c2082f721ac006805900ae014c25a84c3096e2f14473890d1f66196c43d811b17f6074c421411b90d63f4c1a3800d030221ac08d8bc70d2615e40bd4bc78bde016402b85730b2224342d5883e82370d8c4358053178e1adc26984891832344c08d4d3786d2304a689ccb30fd13066618836918311a4e02b805317c905ee12684250bde21ac0c0800d08820d8c02c805700aa014c0248bd1185a16440bd86b70fca1efc60b81a705ce1a4a5e3c05317dd207629f85cf0abd110629b875d0f221afc09987c51ada1fba1a3c00d03020d8c435805700a60d1c659881d0c1e184c5e38c031816) (ReplayFast.packedGroup 6 0x317a8d0cdcf09b1467e0d48f58a33b0aa46c45199820e042c8b09151231a11c48cc519b8a32465a8ccc65322a218ea8cbc309088612dc8cacde50d5d464e3a787430d5d464628b84b296b72d6c4c4918f8886428a8b0d16121fe0064016918d867615aa8c5c28b05413a4e1538e9305453f061358fc08de71cc4379518988660f222b6c2a70546096c2b651818a2e3b32372c5e322d9081e32b9180837b06f434786e5040d461e1ad8c92a30b178c69851838bc615ba8c0c35b0b2545fe0d482d6a2df13f48b74c95992a3da28bec5ef1a8945ee22e83ad096e0c24221847b07ce1cd43a24dbd9b7a37728bcd1790bb21744565517996fe174c55c5177826a45b28bac45d1af145ce22e8d7a8adb15b410d9171803200b419d516f89fe13d45bc4dd19ba245a28b6d1610ad145ae2a1890ea26f44dc2e885d3157545a622e8f30a2c7458c2cf85a114ad459e2a485472295459625d915aa2c72d7c2d58a728dbb1b7415e5151828604fc0a380850a92151c6d09151229545862a490fea2bf09ac167515d89862c728adc97d096e2642882c28b22091f5e00487d69ff313f47fc500789ee401a8acc01f038a0854066515789ea2e72061c0c322954556042802521fd3d2631e8f489ff713d42988ffb09b5454e1548eeaa2a3149478a514f875a43c2061c0c30435453604280870549452e0179149828643fa8a3c1b702e9451627f84f515f1450e128821a8b770a842dd863aa2830bc41e450a3898a428a89fc5410be2240478f513d9dde14c289dd13b0ba2174c561513b95c217645ca50b9840242e289cc1b105c944de56985d9170d3efe7df867ea26b119c266848ea267066c15150f189ea1e7c6e786fd0efe14647e78f69026a18c431785b71b0a080487851318e6244be38382d6a25b13f427a8b9aa257140427f8a00a253068c7ac51278086029a892c5191b09448e0d1815aa24317bc30d4fd38a023f4a88fc5d71831447627f84f51705446e129861aa23315045db511789ea13fc5c4511582d20a9a889cb0f05662d12888c6590a9e18ea887c4f5175d443602180e5014d442e27a85011429442628c81a91c49441e0328132a20b34dc15045978c7218dc2cb50b7a16e03e415351018a1e4402881c2a9214544060508333082543fe15382a304b6086a87ec5e50a1e3b1a87dc4430a6143e627a84ff165543de2d28a44a1eb13d44d950f389ea27822cbc1dd0b2d43c615882a49c4b38946ee50ef86063c42876c04706793a660478e989e8b18f47a250eb8cae18ea874c5cf0ba6272285ac5cf2169439e16282a0a1cb140427f8a029bd737ac1684529856635ac7f7878d0a5237a2871c4ff0a0227f2870c5190e9e1ecc7e790df9be63b5609a8ed4a1bb0acc6c750db84d6363a86ccb9909f22df286bc5f12112382478f508b8bc6422a32ac6550c7515b62b6821aa1ab13d457f50d389ea2b12111c5cf04463d3a7f3c5e71fcd281627a850114093c462e78f111efd3e262e790890b323e22835c30b20d543468448e092191433e2eb8730a19b0c347abcf7f1eae1db204dc513013505b60b68240a1970aa47f7456d8a9215b2864c5f10c9619f2863c45d1e1143161878efa844714fc332878f0ece381c2af82231d21430e0e48d82a18312e485fc64505523d2285ec2a90f4942ee32d8f9aa17304d415250b7854e41440a850b58ba62a8a82bc6530c7538de71b9056a16710d430c50b184023a42832d0650ed942be3b8878ca15b14f470fc6471c3d42ae2e98f5c9c0315bc2b483351c0142a61588de0a14f174c3228f5ca14b10f416b82670c45423e2f7908e9c6f38dc3114e3b9c76188a851c1a90b2942863878e30a13f194c6f6509d8e121afc099509b88de3db2784c6411e114266072861ca12f022c0b047498e921b0c099509588a2186282dc64720b5424e21e85ef0c3d424621e908f84ce1872846c6fd0efe4222845c6850c3141f62e7907ca11315042f885b0a10f023c1f6508581e20a02841c7611a25420615f82a2a0ff41fc2eb85d5158141fe56c85d9171941f62e985d1157941ee22d847ca0f319c404786d302c141de6be8230a0eb13f428084ff13f141ce0d287a0a0e30acc16842d38da61c3c0d282ab054e0a8409a82b11d320b4c0458267047d41be2e885cf171d41b607380a8a0d7308c834cd810cc9419e2e885cf13f941963a38480a0c73bec431506188ee053c275505f88520f2282ec08b0485416e2cc8660a0b30bdc21883c8a0af10d4304479d8f3a1ee282ac5cf0e61414e1598afea0a30b1c150504f8c8a192c5db504d8542064c0a8504b8a7e173c824cd9f0abd3e3e29f85cf1f1d411e2d5859f1501411632b85969fab3f544f150438986131c4bb504181920b2281fc1a5125940f62998dbb0cbd40ee3be87611efd22fe00488be90ff002443f5039834a3fbe1598fee9177002445d4c958e9a325281bc5f1175540d61588286a0670c9c690503188a60332812c021204940be238802e9c6b38d46ee4e918b9e3a42816c5a714e940ae32682b30cfd40a63248660a04f18b432f5025818a0f3a7e3c47f1dd31d1c3b644dd9dd2189c31485b71f1a1372774c79f1dd2373c7e34d879b0e3a3a811c2ff05e2159a810c1c30ad13a5e32284b91d2e402a7f5cfeb0f65407e31c8635095140760c880fd02a1406e181856ca033)) (q (ReplayFast.packedGroup 6 0x412c055810b22de234c2b182b30c9a03446f38d850f6e0aa43af8951158a06a425d85328ac74634055810b22de089c31f801f2096158c56989971d2a29f22b1c0ab231a007c825863f021645bc469822716b219fc2b1829912b919fe05582991525158e31f82a90dca2d6c3a3830f09761202068c63f01a22b4c4cb81a90ac50346085863f16b203444a8898912ea0aa418791610b5224f2068c64d0566146c28e863f0352158c42a8859158a2abc18784bb088614e43ad87590ec61c4477d8d710e1e0fbc2d4867f05aa03442fa86ee8ac70aa43d78f60844f4634055801f21f2158c0858519044e2cc459d8b59232e2c92113c5190ca6412c11383ad21a2366c3a284b51bd9366e54f8b3916b2394c58e84b508860c2c7c3422792c62ca425d8b59044d158e055918d003e412c5958b430a7e1a146cd8563163d467e28c84f505420a9c15881351b0a46763178d78a337378c357519989761d128c6c51322cd3fee28c8ffa919f1464320873121721ec446750b98a3213d4398879f0f62373c3bc868322d216cc15890b89de33bc47915179855245fa7e4cfc90a65435627e90d4a2ef13f4869516d831a0a8a7f8cff11e45459e2f28f0c9e4714fc2d943fb9e4643fa055c3fb028e0a9c055913305323a4a8b0cd9f1efd0fee14c86850a1a19e4286814705463a4c899818d09da0fec0ba513d89fa13d45cb51378a9a452a79ac6fd0a7e3cd2881c4bb210529d68968a74a1e3074c2bd430186a60c02866cb3f05522b3a818c44b206142f67c685b0a14311fc7748f7ea107464c8ba507f8d7e1c22777ceef07cd3e1e89e8f86a0fb1334729500789fa2cb4590917b1691219684186fa8ac7110c1858967204a292c262856300ca16a4394c76d0e520e3a113c4f52096219483e917b044e1d161d6830f0d5e401c3a281350efe42c4153507d8c8213d483f90a1061a16a48638a47055228a27abc2f30679219632084f520962194850917b044f2c84558822714b5219622e864109ea41f483f8f570976252c49b886512c1428627a8983165a299c74a8abca0ff13d458d8aab12e23a5452a507d896e4332825d07d20fd409655081c914953de631f904a9eaf0c3c7ab4a7597422cec565898f1ef229d27dccb97158a2cd45378f7913113e464bf8b291572298c5bd8f798c7e3a52772c4ad095e10dc2924ec99f221202055c50d09da3b240558fb90192451a372c5d32179007e00f81470dc935d66ba8ddc9bff14340a382c305ba0b6c33c8f7901723ee47258fc496c713145b14dfd8c8213f47a74df5860637f2697c0c908b1325613586711b1e1bb4630c2b111be08b2471c1a912a123060d4897e8d0f190425d91028adb1c1c718422784d61a1a00fc56d2142007a061c47106aa0c0200fc2270216007c6fa88e30f6623d200fc10b22de089c08391550bc637d48b6801f004204d406182a10562230489b88d70972215c0b58ec690af215c31e90bf1125230628c87b31be623043d883ad0e9a3f3a48ac63d217d089e1138c61122a37d2113c22718c223ec6fa4c618ada2d663428d9a91a7299455d89811d2a2caa343c64105521a1a432c2a904d61a1e3cf8d8f1b9e0ac480a9172844f37fc5ac810b0d0e089c77247bf89ea3252113c45d0c821a1c08391551bfe14642f18df51d8e007c01080c1018a234c43290250f7e030c29283ad1b1231841138d2e8d0f37fc2b686871b3537fe2b68dff2143144c19385e908a210248128df49ff70aa425d919e9d2b0aa40d490a10ce137fe0858dff1d2a3b964738df49d2b37fc28c864108ba37d446988a3233a21926ffc51910d637d68aa810722ce2d462f185688adb2d445ac810b0d12178c33c816b0ad933ee238863a96b31a243d34b5196b22d440858cfa9ba30aa47f24cfb915233ea5acd19916a22d646fa8dd116d137d63d9891519f52dae76a916896b346645a88b5916d6174c42b8cfa96d72d6427e8b6b1ba3002467dc5e9020e45548b3856896b317a43d98b590ba633ec55b47b38a3213f432284b91d2a1d3c3d990df22d12d662f48b5919f712dc28c84fd020e45548b6813522d21d3c3a687430eb61abc298830306fa10f42b38cfb22cd2d6627e8641164e2adc154879f1b9e45dc8b44b51821645bc8cc810722c204d45ac91791ba22d4428c8b7f15962d8459d8ba908860aa431e84c3012137465ce8b3516f22b1431e82a916b52d465a88dd116522e0455c863d098642fa6e8c519075a110c8688ffb098646345d34b51963a2d445568b63075a0aa431e90f096b3042c8cc9161026a45bc08391550c82178c7728b591fbe37445da913716862b4c47a8e2922ce3e0c5864dd188ba3744083915508f60c0c2b388bb22cd2d665ac913702164664320916f16d612dc6fa8b2b171242fc55d4df5a332042c8b78b59226e2dac25b810722c2178c7728641088646346ff8b45168237d48a8c78f0f1a43067038e979ae244fa6ffcdff0f3e428c6b88779227e26526ffc10705522b4456a91510b3e17c431d8dff0cb60acc5494b6b8c822dac55790c1163d2d660859199020e458409a845d0bc645bc28c91690e9e1d4c3a687910e861edc3ad90c916b212dc8cd847b0a620c0c1bd87bb0cca2e4a5accee51d2e2d645aa84b91ad645ac5754e97875a463474b8b74a31b150c32b863b08e246328ccd1990a26) (ReplayFast.packedGroup 6 0xeb48818a62868f0a5c2d38a6f147624ec6c691030f2236c415ec3ad21c107564698acb003e29d44698acb0272191400f852703aa13d48698b35131206a42638ddd0f321c3c7188a6e83ab2b2c31e81d5098e130c4a78965131225cc15486e50a321cc43cf87530f621de48cf913f1fb634dc4c685ef0e8907561418acb0c8a18f448a865f1e9e1e3c3c687971c0e35c43af8f011f72146428f83471be614cc29885f5059a05f406e82bd1116075248acacb0c8a169c5248915158a44244a745279b8a131c6fa894f1ba213d42938b3520a621e26e8c6450c7a3c4c0e48dd1149137d626385a7149228ec159894f055237d427a8a6e9beb191431e91251c51371629f86450c7a3ae471485191dde3714754865f04460aa43c7879707560eb43b3875f1652157429885130bca37d2777ca9f15223fb47834eb98cde13d486a8529166937162d38dc49c5318f459a90531e8d371631e8a6f149228ec27a8e2891a704e48aa80ab028e0a9c87f8d371b8a051c15182b11d7240b44694eb9828e0a9c10082a305622b2c7668517226621e40688e930b32169c2f7828f207629ca5b5c5a72185233e164826304be164209cc01f015604e45d188cf16963ae45d78297133e2dac58a4eb9827202ac00f88cf1bfe2d2a467cba30c822ee456d85d309fa0aa437287310f3e1d4c3d88779227e2edc75c8baf0a32233c8cf91691e0e17bc69b8135162a43fc32c81c30b1d3ae60a3846f0cae0fea6e2c147054e070c01682a305861434766846f0a4213bc8ac8dc5079131ce2f28412833f1ba4383413981563bbc0cf8dff052e04e454c895915aa2dae5b5873f1e8504e6777819f1bfe02ac09c8bb51632269425d8b6b0e7e1abc187910317292dae28c84fd1ae2373c5b58de6827302ac777819f1d72117427e8139026a45a43a787431e8611fc1879103130d04e628c872d2172054c15182a721fe0ac470282011a6e070c06885ef0be23e344af89a3128a195c822914903920fec250813918e53e3628c91991e861cfc6b88de722062bf275cc0ab1dde067c6ff84fd133212ec75c4ef188e215348754eb994fe07248818b89061e41946894b5b8ebe3ae20cfceef09fa02ac85c8f8d033e2aa44ac84bb0352453c56a85190a661d6c3a08f42833f13f405590b90c7e453c0cf8b4f176a3fec4d2419f89fa02ac85c863f033e0aa437287470ea62d6c8b4813505460ac46c78f4304d625125adc4fd13323a5453f48a188e231520cfc4fd015642e445288a1168a25bc28c84bb23323bc415182a1026a08048b48b5b0ea21d34186877f0eb6067c7914ef181562d144b791990976146445088a509fa0ac4778813522d22d6c3a9874d061a1edc3ad8683033f14cc29885f50be6067c0d386aa9de302ac4b784bb08ba13f485c82a721fe3bc469b81c30bde17c4147858f1699453e0a382a3051e11bc1fd50b98bae173c5704f8d9dde02ac7878f8d15aa2aa454c85191e0e1ec43a08f4312b13e360558eef1e1e13f431f8f8d15d22c6458782a90dca14fc85c87530bde17c48b48b17026a195c81d4f8d9e1e18fc8a782a3026a454c1598f8ca2a713f45a291690e9e1d0c7a1896ea29f3c3c31f82b11f19452627e851922d238846f34f8d89fa19347c682a90f5e36140d490f98a3226627c6c96f168a3d0c28c8de99bd21cfa787c1471d2644cc7664eef9dde02ac7878b9d1f1a0a5c5834f8d975243e409a914905620a84100910317020eb47e78f8d1d21452609a85191bce1ec43a68fcf075a2e04881c6891bad43e628c8ba905460a9c15882011bce0b743d88e071d22375c1d68b809e1f3bbc6ffc14705460a9c6ff82dd1bad3bbe0558eee9e13145c22d8eca9ddf2b3459e8acb0c7e3bbc5ce84f51e1d3bbe59e8ba9159a2b2c31f814705460a9c15882011dde1c1c7848e0709fe3a445c083ab08de38f2774cee90d5d40ee1fd82a70c7234dc2c74ef1854e08047785007897213f47c8c6970cc93e1e2d38a3a9ec340ec7914f47958a2cd41548d8f04d629ba787c9911d2a29da784cb3d0552363c1358a769ddf3c3c0d489909c13169c6c04ded839208b2432c63f10c92b2e2eb85cf1595360632f8d811e8d366e3a0847c8f5f0aa43d78f0e96b72d14881896e91a72ea459d898f22a62b2a40cc2010b6d1d6615982ce8e8b0d6c2c8472d80524522113c1c9044d02ae14d80aa875f1cb41d7467f8ec21d722b1c8190d0103467918e090d0502ae00f80ab231a03443a2904b0cfe234c88e810b0ac61d6432086291742262c1d68b5903523da45ae874d08861d6c6c94759a29e1d644ce456393062dec2b18519035219047ac48d3a23a412c5c1810b13262e5c3208b59231e2d9233fc67f167d1d1688e904b219a19fc1548abd15b2042c563917b16b22ac233fc10b166e2d64803422784d608b2068c63f003e463482580ab044e034408585190cfe234c5ad83ad229e43441548955129e394c25a874496b713d44c78b59232e25ea469c51909ea18fc0d487590552234c5658b59232e2ad2469c51909ea0eb4868919915922d647298aad096a110c1858eef0a651d660d4851909ea453c7ac84bb14e919fe27a867f129a25fc1548b5908ba25c425b830d1e1119fe27a863f0352158c7ac853305521d6c55c874116b2117423d830d1555158e25d8f9081a3089c31f801f231a)))) (q (q (q (ReplayFast.packedGroup 6 0x161c31d51ad88ba11fa81dc42908b139ce32c85928f4f39cc81d8eab0bc6090c8c18335066214dc13e8d311e9a467c3d384d30c22452c06088bf001246b47db88bb036e22dc2f88cde9ce7178c0858e72a37715242b451b99e5e368401751b78a922d428dac02f02860a8a67dc65b19f546ce6838c2d03d6348a8d8cfa10c3d46be151818d1d25464e8c9900aa35b12e445446259ae2189434051ab8bfa17128a3c2810c39409632b87749ce740947394d2989fa13fc5c04cf38bb2110c27f859498a302c405d914685e302241784c4d8a4a34d48994c43988634a4628822519ed310e621821f04523132621cc43044233ca8d4c4fd0a71469e27e84ff165139ce2b78107067505160a28e72a34b11bc7c1428181960a028d1c25104ae171203ac04100e934be05a8d2ea21344247d0861aa3430a3c15151638972458a707c0c71c1d39ae7d08e6a850302e414042f185e200ba8cfd03b0bc64664755c5e31d55466613d8242a31f0bf41e3503ba076460a8afc2a922bd3c4e3408de71e25462612f81e2a2f7098c3044437886e0d828b2c0e522bb3e8430e515b8c7a3d3a8acc5e31cd945562698f6ca2a70da460e4fa59cea3e9430e4da18a1a11dc0a28da11e1346242774da18a1a3c2427583c9028a36820a0c14109d540ee08585e320763aae755801ea213188c884861aa29f06a4718514b8ad2151c2a49137820200ba896c0c906c137f66fe8b62a24b359c69f867b1ac944262178458a1bf10b422c50d38c121872861c009105142fe13081e2a0d312e426389729aeb19146ba468b8c8a1a2a829c1a9208b13fc2218538a077011405285e3205b0cec812c5470ad12d8e8b28b6322b540562e8917aa00f110c1c74ffb8cb61dd27f6c103005d3fae7ba8525033205ea7e0c51921053ee60528f549f1b3d1c59384b716793d1e25c915c9e27192c58b4e77808e39da787c1231dd93a062898e809e1314342744eef8a8a17842b44eb98c5e135a3dfc5190f7d398e2218e629d5302640ba4e7388ee13aa731c309096e352a724cfeb1fb538a61608e629c130054010805300b20d041d24dff8c8a3c426fecdfd097a13044a54dfd955a13244a74df5861a45826e8c45d09ee07526e2c6570b1d36d62578e73095136c629f8f7c909b00244264d478402351a6bcc14709dd351e1d585b6960b02dc05a82c891db14fc2d8485784360a8234cc6450d311cb63488a64868f19642c742239b6a33f20ead1a10f3d04e609c84f709f22e0209ccb9d0a062e22092c30b0b52357a055c2a904d6437200fc1d50156007c0928bb9044604e427e810b1741088e263899c8273042c00f80ab03aa04945dc8ba10272007c05581d5024a2ee41118ba082731ecc5d6412582160d1c0ea801f024a13f427f872c824b0d1c14b83471bfe04e40ea801f1a8e215c5cb84b90249215e3d9898b1b1a1e4487083ad0e5b440c5bd4125803e075409c83471bfe351c6bc85d3172e2c143c7878d0e82381c6b8913f1756195c42b813f024a145c292843b086e379c06582b1054234dc10d81c3208904963968347003e37fc0ea8b9702722c143c787411af2174c703878d1ae244fc5d5865710ae04fc09280ab11da116c5b5c4ad09660d6c26948ed868e007c6ff81d5172e04e434b8b0490af41ec1fd47038f66262a1a3c13903aa007c8aa8b6b0cde19ac27a870310ae119c59f88ed1326042432284c70a523774584878f0f1a381c6b8913f068e2eaa381c1d5003e1c0c89e4b6b821604e40ea801f0e062dac6bc85d31e8a360625c84c7131535e656387b3159d1c0e0a3846f0e052dae5b590cd05521ecc5634d4796021ecc5844b6b966e1ecc59f4b05961236344c94139821604e253ac5190c9a3c1c15987b11b0a1d343148d789477195c31d89158a9a351a470c5e5064a3922469c2b1202a1362445d111005d215e23481470e051cae32486908e070a8c1fd828f1e1d1b9622e86ad8f1e1e343a68d7121be136234cc5cf03923822348c53f0b9e2daa2fdc6450d31149e834855e876313f4537434798aa44448a541d58156042c09c81d509fa12e41a387b304460a5c1d88ad3132e2c346c6878f14fa175c25c84fd0b4e3bec1879103170d147e1548fc088bf2d141548ad487630b2c27e84b904461ecc32281530b9e0ec46fe8d810cbe1e3c8038e071df6117c2308f01061e0c4c28f8855145a1a440e3868e8a3f07248818a6487630a5c2d38a3d127a440c6c68a650f1e0c3c3a08ff8868f13f425c82230f660ec45698b430bae0aa46fe85a7068d0ec627e84b904461ecc32291550b9e0a741d88dfd1b02197c3c7878d200e381c6b8810708b644fc81288570cb60aa431d8ad10a9e44da1d8c5cf09fa12e411187b30b4e28b41a3c4fd0972088c3d9863d217e292a111c645028e0a8c1588ddd0f1e1e343a08d7108fa3c246f941d582722b2c46981d5052e088c5cd88e111ca44b44c78b050a32131c6c6878f0f1a1e5c3c8874d1ae21d7c8708df31fb614cc29882b105720aec20d80dd05461ab435a81350e561c0c26c846307620f4c60c85fa844707544698acb02721914055801f068e147c26382231b0213d486981c914dd147e29f8acb0c8a253c861893a844714fc322865f0f1e1e5c3c887670ebe15741118ac50a32438429883d322062ae2111c6451b0218f411181c914de) (ReplayFast.packedGroup 6 0x884695822519f10886114822119e9137e26f815086e30dc40354fa78382078a0dcc041037139762f082429c170f3c1e4850b09d5162e2c1858b0c751e262c091bc8b2f165c8884007800e0d22075c0eb00ed1c861b28e5c8b7f0a140f9857706ee1e2400881d88b1f152c2df858e884b0634659435183d20d442bc87211c163e9a035c0d900d50fc61f8914086a315e4173842506a14a5e94b8c1506e2352a94bc36506d630925b1cb6320d3130c8345295924a12e4497529392a64a462ec8982a51f17544a6528d89722cda857d05b215e484a945c1fb03ea341a944c49d092618ea909c53d24250fd61fa86f0a407481490152878cb612b20a0c50d02814a162898408a50712ec5d451c186b24702224c3d308913d062108f40a50312e452b444185561404220527f829a0a8a7f1c2ab1fc5480632886b98bfa4802007c6b9000e003c1a4527d9eee485c7434cbb854e064c1504bd799762f5c5f14bf58bb21cc25f3c1ed03e62fd25f2cbe717c949ee93c8bd3993a07cc5e9527983f207b45ea4ee188ba3b8426b4ce589fa14044d84be78352068c4d54be5926a069448d41f18a4a3cbc0664117822e2f9467281f1022e2f946728be6a4ef078c14a52758d0a2fde32984cd0cd12f9608b81f703f207b45fb41f183e22f92939c5db2346180430d527182ae3d8a937c5d5155549b615482ab13811f9e3f386aea4d70654151526986e20d9460b526781d201da932c46721d5203628084fd1019498e1958faa918f13fc27a88c69ccb020c0438e64a17b0eb42e890bd09ad42562f2909498a319d46284f8f8c7e3e3a930c5ed1b1500de1bb803699cb07cc0fd81f919c93ce604180871e7144c60d291309fc714047f1525f8112021c72b525d89160cfa92dc72301b9496623784f09c0317a470052578bd2159a92ac5e71e19494e2e885070e61494628089dea49f08d412a82a703260332926c4fd1419492e28084fd140d43ce28090f2a4934914923c20f05414916017814f0545396604380891cb1490e109871d2483090491fc0e5015148f615685010e6148ee18787e88dbf1b7c2c747138e321c4a200c4011b493cde29e8f36a2c3173c8b04fe19fc22e8a91ccfe116b92636263898ca46f115c3114e1d8c0a387236ec6050c35076e12582850dba076a878c54b0b89193e32790f084c309847bb861aa46b0264121523387563a22918c1c9103948be10782a69c830064720522d808602b2915c2a9059d48a62f58568a44f143c198848ea31f3fec0175133877a3f12687c3090a0617542d2906299df06548994c5788de463a08bc11718ae2fca08bc11703de07ac67c411799de07d4687406780ce07d408b4fdb8a323f6a912c047091d3a1e2a58e86a44717a42b74fab88ce3eaa8cec5fd1d111e262bb824b0f111ad6067806a81bb05f406e86b498f714646b88dcf233a19f2638c30b1845302632085050e61019e019806697972f2c096812718f52f2e6048bca97932f240968c70981304a46044bc997de04a45e4429383ce078c14981c084df13540a84117822e09ba033c1f500cd01a60188068a28310a48a05221875613a290fc08f12b1487670882a0a43717ac2b349ef925606a44f2439b8a3227ba0ccc1990735486611a81c4a42f06fc12c81e0884f109c20d8530a42b19cc11e52138b3215f2908c5e70479483e1de8e3c84c309840f3520d898214147a44449882a11227acc5011eb12af69088657242228a49068a8f241e2b0c2d385ab157a2aac2a187bb06560c0c55c894d098213f46c6878f0e8211ec22d863aa41f48445149185157a16a4907521194522afc2d085a31586483e5ac8aaaa41b483414c8ac2a41b28a42d085a7157e461455e520b8a9a0d742c952098c8e17c433e52078a1a3c323a4c749090141c61559070a40b131c25c894ea4072b3425d8958a403152c2c751ff8eee1ed28fec3c509d147ee23984aea3f30a9417281891c39380e06f84191c05475e3bf91d6a3ef09ec34482e49e9f18f428382ab1e9d3cd631f8f34a3eb179c76341d7848a075a8f9cbb90baa2e528f8c2170416007a39ec16902a11bd60e081e484e3037c13884490e7a1bd2176c41d05da0d226adc5091ab531c60938c70a3df152c75751e7a3ce0a528f6c4ff0e611a8621281bb0d4147ae1d585c2a3d316fc1e451e7856217ea8f2c407003d478e2f7868aa3c30cac7ad51df9b3e308a712c4fd097238928eec5190dc9476e26786bca3b3381c8ebca05040208f28eac5e70d1209ec30d51ab8cb20a527e9c2b11d4d3abe2f08eae9eff10f41d14f238bce18441214f178b1242fa773c2ab1fa53a1e2ed91aa9d03029474048ed8b9e23b26bcc50d1af128162e78f2291c3143c470489d89fa28123f4c5cf1efd1b6e2f48ee6828b14340a246bb8bd646ea359c509113910360168f16822701340894007809a001a205c40d0cee102a350c5790db61fa2000c1270d420dc435d86b3001e000474350cf8c7e433a8e9c63f0e61474627c86fa9b6f011c6db810ea39f011c19d4e1d81de3872759ceb30cc147360d285010a6538ee71d8618a39714646f34c51810a020c62851c98106022420851c7810a02242775153830230548a98c2ca38b048460f51c3824212bc21b84aca383180c64951bf8a8e0c8c2b3502da05a15ba863c4f7218d46e628691b8a37b)) (q (ReplayFast.packedGroup 6 0x1af478a839919063d6c44d88970b32431297ec64510fe4bf46de851709961af297ec4c70fa13bb6776829c9bd7014c6f54ea983623aa297dd2f325f30864153519788d203fa5e2cbc5232e2edc2d48b74a32f168c2ce8b70978b2984542859b1511111e5e28c29088e35625e2cbc5232e30820f8c44d08aa07c26b4c59d1ad146ee8dd81e49fd30444776433b810a3fa2007c519175d002e19f833b0bd234c2003c00f0016001a61ac07b010230d297bcc1f19f5463e31f8641174533ee67d918ea5eb18ec979c47708ea00ba62ac2fd18a94bc615982ab0f4110162028da4a5df46f421a8eaea5db17842a982110b8938ae31e8e2aa3d310d48f450af9b2a37127d9c0871f6535ce6b58d73205531e663c89bb0b3226da63cc59d0b4e287a027d0af1b290136026804f18f1052e0a58523073d3ff623784ac8837106c7fe52eb8bd615bc35d8f649d9f3b9c2808ecea5d3140c18790651dbd1aa620786a908114b9e9738b8f0bb22b6a973c5d70baa2b0a85cd0b915b6174c5dc4c718b3614f463850158a324052972c64b0a321a028b0c63f22c1441e2629106a5c741cc3c750958bfa4252970c4b90d254b7e01785531f094b7632385a10cc10f564f985a11359034e06983d4a5b710d41e34e2f85a238bc71150f7a1ee169c2d58b20a1ef43dc52650af886e307a6f5c059074e21fa20ac2b31bd50f561ea84150d4d41ce3a086929aa714048394d4f8c8e42ba296cd53199214b46a752979ae23c7a934c1a51eb1494627e9250a4272ce42f88b3aa423369411d4fb780123eda1f2c3e502c1482e0d489daa33b0e646c88c1ea333143c6ea50c58baa43127afc64b1ebd3b8627b8ee0a32f0dbc93451698c8e484a6d0c0291b413a6e2808e9a89bf0e2426f4f738d123dca390c4170e41431e2f68dd886bb195c1ae4069819e01a235ac27b242100c601886b4a143195c9054eb78bce466268fc5091d6d05be0b78d1e9a4b058c6924c4d8bb64672200c0e708011036013840c94eb13d453a409586ca0252219c43318993c4e6f98f129fe3173c7f84feb88763faa068c5cf01a1411e2e790a090cb175443245298cde14a274cc2a91d31368600b8da0a02b13f48cb4bc7896a2f1a7b0c5cf1ec1367627b90149aaf13dc8b44d438b4a411a26fc03303f201aa0cac19501f205ac26f4d4189ca36721b6cd41252e0dd41b68367182535066a18d4107020de460d4d419a820e1c6084d439aae350a81fc109020624524f3d03f034606a44f3503fa07e25b2813c4c71fee37da7bec4c321f61d6c3ae87670f22409c7be40918f4a431c3a9809109ad4b663238ddc8883069422051e58a1a479296bc5e71cf5134626886371d494b561fe86f0a46f1a2413f85e3246d1ca62218728a5a714447d5472998e20c2c3944fbd834a3ef2968c5e517c10d367f391f7087a0d32967c1a909763f420e2c1dd0389431628190c4988b19046224fe58c7a3f9294fc53d0c9d367e31f859b0a7a17546cf8c709f7b3c1c7de90709a1f12f46874d57a53e355a966c657095d3d7e2a08f5e8283148c0a04d7d855a023c2838d7d04654b2e31f864116b9315e3298c570c754b262ec923ca58f15143d392c5864e3d6a92ec04724b943ae2a190eaa58712bc07b8db4a58308640e252bf89e6459a95ed21705420a9c12f819305914aee29e8edea573131c95bc5191bed44d689a80471ead4ad60d48a9aa56714044e252b188de3b6a957c53b0c5a3d4c2e252ad9ba218e49074131809a012c09852ab898e3b42954c7b90d014a9e7278e56a54b07ac0fc8d16a1f713fc87d52a38d121ce293cd27902ea051c7ba52798a1a3dd2306c6110c1937d62e78df49cdb17a47364f29864e488a397c6410e5d0f661ec8f2914cd41b600c8029021d40de014802d22e2380419f4f299e520f641848a5a9cf3041c08089149917011c0d643d99cf23ca2048c3d307b202421b8c371082e322a817c04302e93f5e18790a09f9303ec8174fad9c8645ec150488b98aa222a7b8c5d10616166c1f78f710fd13dce2f38be09e6b3afc90d4f2181f205421edcc3f07b6331a693c04320d9349607c818902a1347e0718d0b808602a2684c5d10b4a0c2c29f8f7318e1341628c8fc899e317642ea8ace89b313d428c8f2109b133b62ef8fd6985f154c6e84559994615646614c059d7e15aa5fec5e10426090217fc2ff07992fc62e78f3497db40dc5d64be797ce349c68581eb18612f9e5f38c0503f233c25e9cc2f17fa2f4c5f8852d17d92fc667681f317e12ff693c81f903da30042968bfc985f30bc6528d090a5a3412617cd1f185e07ac65a852d1a4930be5f1852d185d347e7d68d1e9e37176c8ce8e8709621a7a756c6890bce3ab272dc6011cb53b7e1878c2298a70684168870f0a0e19c2627c665025e1b043cb435d8a9a0d742c64c458a0a3b7a4c6c4b91319088604484331e35087e1108c53188a087c62752a192fe12e44c3529fa52e0df460e529d977e4042913c467244d41de15685d9011e141c83b45dd8bba08647b28e6ca5370acc8af529984263a1a926c2a9219d46f62f082130b91455e14782dd059145060178fb98aa608646e8c3bd1ce134ae280924c99f3177c2f6801e99eb13f48ab473d8cea19cc2048411014f039c05346a38c823742114c5ed1f71061e20c81870d45089607c873c8443) (ReplayFast.packedGroup 6 0x428b801d002a1af426580b3039f143408740b38a2e1af42658f15098e146418b887280af0304059819d0366389428887de80030004265805900ae014c1d38615022d06ee3fd81a30f9d000600081a7803a0054087405583660b92000c00100aa000c0ce80c5018206ec28b8525028e420443781a710f506ee76681cd10de21ec3d9887280ab00040ce864d0376015447384fd0976073c76688fb0a3211742b18ed509b1073e32680c50182145c2928cb70ac501560008055000603140608525028e3bd202ac001033a000c0dd84c71b1a1e5c3af8f030f2a1ddc3c7874100b2015476688d709fa41ec259865711e2074c2d08f5f254623d20ddc64d0fde1f7c71285170a323b343f041a78c8a38920bfc4450d1904560bf81ba800f1ce400f4001839a001c25a81cf0472093c955878f0e82000443786931d9a21ca000d2ab0f2e1d7c3c787410c8a3c5476683170d16320c1a584f51e0636f421381a700023d0c08a400180b2015c02a805300010d2e345864500b2015c02a805311ae23c427e8e2503a617dc6de81a7000331dc68d800118010c5e955878d0dee1e543bb878f0e82191428c88d709fa320c47881d30b4211f431886330c9e0bb633d8286849f239c12785191d9a23ea127c87b0c9a3b3447d8f430e7e35c46e786811daa45d211cc1cd000e031406085250922000c0a38d79054e30f40ba823903b30b7433c41d78bca3b1a0e7c7ef0fbe1f3c6b5878f0e824b843f0806b9d9a145c76b40078d7a2f7432b86430a2e0d8c02c805700a601ac3f787df0f9e1f9464384fd178e17ec34582b90bee0aec2bc8d1917fe001c6de406b80d6131c25d88e680d7000c0dd806b0de1073614b80028377015c02a805317ae2f2c4498bc882ff000c02a805305be0b647da8c27179e0a14607413b8da2058207ac59d01a901ae2f285e31c1100c62f88ff0800b19d430f40038062000c0608cb3000a015c0298049a4f63294019cbe303d632d2002c04903520012018c0050006012406080b300ae014c0db81a917ad00462e7913e800b1f5c002829d0fde015c02a865b052a0ac4008851717ba12d42fd40118fae001414e805700aa196c14a82b10fde1af478a84b5234a35dc2fd400590d6145c8ed40038f8a01242df90c3049e075c25a81a9000610f426580050a721d74762879125b22372002c4fd1061000e02481a9018202cc0db8317049e0164029800317b62f8c2bb883e80070d2c02481a9018202cc0db87af083a054c00480c500b2000c36b86d90e321b1434e8031000a332c6608c3b05da05a46698c9107f205fc07a813a800b002402c806b000a00cc64f84170691000e0eb90c3099601240d480c1016606dc18b800909be0734008800303760dc465041cd862e030405981b7009206a41a581d72186132c26f81cd1942105c0e785771949073e0eb90c3099616fc127800903b221fc46e41cd862e030405981b7009206a41a581d72186132c26f85bf049e00cc0e681cf0bae447c1a788dd09fa1a1a26fc5bf049e012402c8cd1193e06ec01981cd039e0aa42eb85991d8623721a5d0c300b2014c18183a2862f012406080b300ae06dc0d48317195e030405981b700ae014c5ea8059195a16fc0048cb5193a00cc26f834f06e21a742cc80111fb10c5e06080b3036e015c0298bd500b232b42df90c303ae12d4004843d073232d4655803505ce209434d869d0e321c541a586470b32377444b8316869700241a54825818202cc0db80572186075c1cc8cab196a014c5ea841d001200c47458c37194e05cc30a47e389aa0f1a09dc4d502751ebe02481a900ae01543d780c1016606dc63347af849e20fc02481a9018202cc02c80550f5e06dc63447af818202cc2bb81b700aa31ba2dfc8432186133c0eb44238bae1eba20ed0c303ae007400a84cb021d093e0048829049e075c2678842849f1974127805700b216442f781d7096a35d20ebc7e3104a1f8c00480c10166016402b805500a606dc0eb88bf0fae3edc45b84c70b223ed466e8c6b17be33342f7868b1aea108c2df41d78fc6031402c805700a600841d3843d08a2226c44685910792184c3e280c1016606dc3f18009009206a40eb84c7097624220ebc05900a63ed45ef8ccd19aa32e420e81d6913701243f2890d119a131c0d492ab112f13fc7fa48258012394c5ac88b68fc7427c42188250c8e016402988970f1e377486183a50972131c3f1832b0fbd225e0048741112e20a402c80530749225e41290c310760cac41883031ff1209682d87970ebe1f1444b805900a6430c1d0843d08a2209441684c709fe14e244bc5990a7a416c3c787670f8a1d041818c19184619ac861882d064a20c426084808af3016402b80550af231d2449c05700a607d40f48bfe911b016402b8574910f02942f6824290ff12e47998ff88fa3016402983a68f7b175429e91de81b3145c2fd400781b2001a2bcc57919091ac667686391db5093e158805700aa46ac14e417d83ea2ffa024c87f00b201545ac80490a2e1464449846f1dd9012643f8b59114619144438deb096a37743cb875f0f1e1d04265888d09fa1f4400487bd009217ec3458e251b7a0ac4127842702fa069c35588970932015c02a86b0912f223478a848116a20c3c44b488790fe114444384ff087a191497e888d097237746de878f0a2e))) (q (q (ReplayFast.packedGroup 6 0x3c3c0668457191f01b402383a2881b006c20648a3a1c616944514bd5820e1f7a2bcc10d18d5137e4518f49094f32bc2bc8b6e892b137c2f784a708ce32b432c868b1aea145c1588ccb17aa162424a84b297ab119c32c8787052a0484086883089bf32e4253ccad09be145c8f18cad09be129c32c8c870cba134c1488bd4894f19642534c878c7212842c64bd5994e4b3226fccad09be2f542c4865d09a60a442554bd58bde19746ba82b12356323c64344df995a32f4669865d09a606d426f8cdf19b60a2c5ea4cd383ba0d746694cbd86ba32b432e8dc50a9e134c8578cd3036a137c66f8cdb0cf60a3465e44dfa1ee2f942d385ab09bd334e3c38052892b12543c44ccd858e0332660c6390b0612ca253c4a70b2132b63c384b5194233042338ccb195a3fac28491a5244a041441f4ccb88ce19642c284a89983328465cc35d0f0e0434082883f000600ba657c5790ba22d4a656c5890b024b3409191a51c35329e2c1863a9943197464f92390b4e4a0264fc5ab0b4a12f45384c9d8c8a13d428c8dbc992319dc33a861a894f145c25391e6991f18e42518e72990f16148aa4c858a463faa641c60306b2164263bc2ab24d131d62ec8d7c98d70414017488d820e20d4001888c98d307747394c6789fe13f45bd4c63898e19149558e350f2e07ec6e94c53911620c2346c4c7127d0e6e15589d120563c1c2f785170736356c234814f0d1a20ec4fa913f13e530ee15991cb034a2d9476689f0986f0aac6044c2788e220ea611c0f9021d01662368058981f0eec39e4c0585624aba600c4fd0a0227b25ffc9f3055a2aca5eeca27147626b25eac67b19792f3e3eb82a097970aa47f24bc9820e3b8c0a1868c978f051c61e80c103363a4a5b6d1cb155d28ee15690ce93ef143c39c4915814a144c0ba490d8a32323a484c1a911f7146420a48f5a42e3712478d01d0529239e0e490ac919b4b5c46648dd8a0238aa46bc4f30e7123362888006919316845b648bf85623baa45dc5d71e9122de3b28779140922c6233883a915727dc26389209153410c5b848a78a022742451c50109fe27aa44dd12d1c19225e0e48f8b04d61dbc3718d68800300047d9433b80020cea449c00125ed223600092f491170004979487f800233ea43dc00125bd21ce00092ea90df000481f486d80024a9a2eec0010bb921ae0008c0490c7000479a422180020882426c001206d210e0008fc8907f000448a483b800228ea41ac0011cf120c6000888a905b000472d48298002493a412c0012491208600092449007000475f47fb800240223fac00124391fbe0008e1c8fcb00048fc47e1800246e23efc00123691f6e000914a85e3000417847d7800238a23e8c0011fd91f3e00090308f97000470047c5800235523e1c0011ec91ebe0008e10881b0004206477b80023a823aec0011e391cae000877a8e370004746441f8002107a38cc0011c7d1c560008dca8de300046cc40cd80020332017c001005d11b6000846c8db300046b746d78ee6193a35ec2ab03420b5a350ce1514bd1a7618789708d370aac629468d83763aba343d26d13b60ab454d4643875613c22dfc5d724dd15e62ea85cf16ad137e0d48976892343147ee441d89820dc220bc5d70b9e2ad21fcc5ed014a09021d2c5a70b3229721b8d0c510c50d3e0008545077a39c410c834f25e60cd48ac434f80020ef42a28e7104320d2c0f88335064249120e7c333039d07c6000920f029a3b6c1de850b0bb636fc22a81f11cb6085c2e3434b8002483c0a78edb077a176c14f92a70b8e365c22a809700190d1e10c82a0862f10ec72543158002051c765810725f5093e28583bd1ba20a7c276423980024bcc8fe802e839f000419e920f029e45020e6c63b0377000472740c1820e03020d3c30f1639045604c8e5c81b7177c6ec40c59bde14e2060c0011dfa3b2c10792f281670a2c90b4059863e37e2029c001020e44da001c1dd068d0006001829b00010086173831480130b9c35040018002430c0008843001210f4001829710421f143248d8d098e1e3c3cb87410ebe014c265883109fa14e46de81a30a2e1fd40108f4310690086237802080a7016402983a506063fe4418832b064a20ec41685d518321c6c41f401d8a2e036a004c0090fa20024265801d096a00040598003052e20846b5878f0e820c0c41884fd0901008628680208167002402980590745008600180c5004213a44648ec6803b00044214015a47a1e3a004d0c30003000445f80150002007445484c10012073443684fd09a635ac3cb875f0d7a145c299819d0229007600a800900020734436863d000636343c780b3109a00743448ec71cce144445392c9100502ce2f38003002a002400081cd10da36343cb875f098e1a247b98e7b11564adc401405787a60f7c631401d801200040e6886d109a00242f185db11621cac45d40158fae0006000801d002a015c05981cf11f502ce02b87ef018a030426a85250d7a132c0d381cd049d015e0e6800109e602cc02b84c7255617ec3cb82b10ebe14cc0ce84c7047214442448115037508e600e80151f76043a02bc0c50182015c3f085250d7a132c3d987de80af191402b863d0cea000c284850b0a1a1f7c3ed87c3178e37742fd878f05624b24172827b0f9502ce000801d002a146405987e1039f14240e740b3839a) (ReplayFast.packedGroup 6 0x2b722cfc59f0b5600543c98abd94621fbe15689b68f271e4c32480150fdd1e4e2cf85ab002a1e4a543c01514be16845b948a38c7a377455e878e8fdf167c2d58a87146242ac4db479381b22902294c7a70749137e00a83a48737036451b85a115e500563c9810b002a1e4c64f9185021a1fbc29490f709be03643c38d6b11461e3c3c6866d1c0e35c41cd4529a30a14a2451c4df21ee0acc4518d6b1fde17ec2d3878d0a2e35c461d47efa30a179c3c38ead0d1209ec8ea90fd0a5234bc3f78d6905c9229e2f78fda802b1e4c74680148a571e7c6b88f07056614ac3d044df81b2137a00ac015193e14a632e88a90b4e131c49b44df95e2169c73c4015993e036400f8417002a1a1c26f86491bba3d243c78529153618f491e89da882f105c55885d316dd228e5228d6f1fdd137e00f868715e2229c20b8f44802b327c00f87930c7a43f425384df0b4e228c55889f1002a35aa26fcca10c921e4c87e8c9f003e289c4d682ad09bd328664f80d9003e1e4c87e8a8d13a20ab432284de993f461464f8c7d81b2306e32e829c806f00dc63e8c1106f6306a64fcca10b4a16ac49f84c9193d328665087931d1b150c9324ca18f26042c65084c301b216947468ebf1d5e169406c8e8d1d7e192481c8ea09d1b2a544eb82ad1d193afe4e48a1913c643a42948ef29d5f332c551c2ad15453a865a490b51eb93a3654a8b13214e275a650c01f0f261a242d285ab145e228c54189b5127e174c32482ad09923d2427d850714f24b445334a25855a0aac5124793a30a32843c94e8b86760a8a3c9c0d90cba1e4c14e8c9f8bce3ab48ea842f0c0a35a415191f701de0cea451c0d9147e16ac57847939d16228c6508ed10f1e191432e80d9053a35a42f2801f0f26137c4f882ad1561228e64f8ed10f1e1d042d585a514e2197406c829d1ad217941ec801f11461202745c65d01b20a7434480d905420a8c90b835f1d160b940c4816320da086c05b81b29d1709fc13b87f5043604fc836435f8c060d7c2c847938b4a30043c94e7981b228dc2d28a3e86430c8492b42539e5a094a739c775021d396e2398d969c9f222c2744e3f8ba63d2271bd0890a2e4882714ca630a0e26c270ec503135d386e2f5824299f7151c67d4e1581ee0a52129c1e304a608f2708c543066e11b2704c6bb0af1355600b8d549c0303e41514dc594aa16845aa4da596e6174c5594abd8e62494c2e98abc8acf3eac26585091b8a12b2098d19d0c39036609885e30ace03648f085490f0e46fc2bc40d9826214dc06c4cd397ca14e212ec21b04a2097206cc1310ace334c3c385e30ade0cbc3ed85691e5237ac8db8dd3024246746d280f9054643fc15882c704861cac1ab80d9200937e637784fd09fe16845314def83c642fc88d4deb8bc61e1c2b791b70f85374e4c685a11b9712e4263893a9b8b066c7724da5a2ca36926ccc43922f5365e32d91c293df06944f74d7d834a41126bbc9cb0bb227fa2b3c1310bc6159c09891bf0f0e33ec7c24d6f834a26b22b3c5670262178c2b48547239e15ba6b4c68905620b648908d749aab1e1c2b78569066e200a6a1c0750add346668c85a10b5625e268cc9370b3e2502666c6891999159e2b38cd30262178c6a181211a31350e2f18cdf0ad1346e71b86189a331e1c2b783210f95159e32e81310bc61e1c26991bf0662159c67dc5490af1337e2a3804e99b7094c1494cd588aa11340664cd3a30a04c2666cead07fa3bda665c2a905562722647c5ef04ce3242631c5d1075a4232377c4fd09fe2df21acc1351dcd07ee2ea91ec82630d6466082971996323c65e92ab03521e5c3cc86c10ebe1c3c78181310b422eac3778a17187a0ac416a81fb02651bbe0d482ab18c504c61ac8ccb1982323c14b8cbd03524aac3cb875f1e06350c41e8a79026201ac4da413183524aac3cb86c102621e64387875f0c8a140415591cd1e9214e471a82d10a3a146c06f82b50d5617643774ccb86b2330414b8d430cba16642d38941149e06a495587970ebe3c0c53d8ccb00d631e2665d2ab0f321c3c3cb875f0f1e06a432285010556473451d8f490a7238d4168851b0baa09c615a8270998333042cc85a7098e2502660c4c7191d32f65a385a1149932e632e85990b4e31e40d28a4e995f1a24217861308ae0cec1724cad8a0e2dea647c93f0b42266a642c467096505062378140919326342d085990d190e966a183a51a86232452d4359852e0d625eec27f0c451b7634487870e2a1b740664bd58e2a0b923c9c5a50b4e2f722cbc5db0bfa18622c0c4690c7511b6236890e892b113c22b80cc86b3125432c87930b02180c1ac8c830b2e16342a68521051603243c382a317aa3c822c0c49506b61e4c32c85810b1a46947ba926b0a491606642828b191e32142c0861d0f26152c3c38cef05421cac69b4c8f892a32140ef87930f0e115c67780cc990b1e4c32c86b9092a1e1c1ad90a10b2239cc3028feb190a153c0668457191e20fc0a790ff0bce32b43958242995b01bc04e86218c420e8a653c2c51999324e0a688a1858e0a8a3c9c4950cb21e4c8e08cad19051e4e1ad90050f0e228465381dd005e324c2fe85810f1246943c3828b05422f541518d3701fe179c05a8793008e010c1d186130485324e1ad8659192632b61488cc0994f0d6c80287870b2239cc3028639107e)) (q (ReplayFast.packedGroup 6 0x1574318847e9e1f021c04182408d2f1414787465f8d2e197a73cc53f1cf23c420d3c30b034d3cce59486af16553c76732872b246a033278ac8730f4d09268af8a78837b3c044768e91049206f2463cf3d118d3c3e27b89e09e13083c779c2a719763c82776c4691e12356a76bc2ab05522472765c4b912c93b1615588dc86570cac4314ec38f4e11448194ebf83a63d7a757cd2105e208a2750c50122b53a6603290069d033d342f587da9cf30c0c6a34e5185560aa44e247db820e1f6a704cf4d020221ca66fc5d3247927ee27a89fa90c704140868862990f3d342f591bf1c11052601181489793150c66f4bc58f0e2f2218ac657190d05e60bc8314818305e4060437189720dc21d2c3a5178921362d28f7c804b009442647cb86421f2a001c54f000536860158da08643151c1904c3580fa30d271fc63d231d1f968a687e485a714041694e358ca644d2682c5d51fad106e27a8d04848f091c20d4829810620a22eec0870bb9213600c884c9c5313e485e4821a29a208206bc5e12485019e06b806683b7060c0ed48658a06219270ec5011d31218e7a68862904b45344124d4787f2351c7404df993ce173c6f5cdeb034a3f526f5c9e3035224a248fc91f055a25226e9ca9f055a277a6c6cd8d13ba0ab454e4d8d85520aac4e14341808e0d026bbc30d061625fa6b9c10d1ead355632b835b08ce132c6da4d1b9e5e11bc41d4ccb8a02282a3e2c7870f89330627a8501141d274e4e9850509ee27524e9caff09f6274a65eccbd142613e45004cbd89f6141c5c34cb9802a3f92656c9b1055a28aa63ec66f23b92ffe56382ad140d2f7683d863a97ab24a41568952960708047d44a6389fa13fc531479b8cae389a36ecddd1c6a1e3c13386cb212e090a26fc4fd0a0228220c9c1a30a71005600a810b09bd01560c9879a802b1b7400a805508a22c0a36ec0550dba2c0a541c2a119760b2236ec6dd00aa005421e844f1bf231f48ea864522f6374c6ee91f70f2e067480c46dd80aa005406c865d0dba113c756829c8dbb0154581805509be179c00a80d90f0e115c63e827b23aa1b740d78a8323ee39445ff8d8c96270a8c150813f23e2033236cc35b0db1137e00a84df08ae0154581cead18f9137e02a801509be03642278ead18352af60a68cef09d9052615082a3041605240664a83a42e08f226fc05501b21974541829d0f0e137c8ea4a8380aa005406c865d15060a72551c4b3152f33bc7494a8386b6179c36e86d98cae33bc65d820f0db212cc0cb8a6b9cfa0a8a527c45717b9290625683930965279627e8b368eb32c4c3ac48e1a3c23554081880280ab007c02a48a3942e0ab456b4759995a281a26fc60922f6031c5ea425d99962a8c4f1405584ba015400a84df0b56330226fc4df002a09742d5c32b2305137e02a8645002a228c5208cbd1996137c2288d730b55137e66580d90eb2137c54b48a384ba015432280150d12238482589e51bba1e3c3c68e071ae229ac55e85a71145279600a805504ba1a244708d730c8a16aa470c5e508a2346c470425d9aee09721cdca2513560aa44d3425d84ba0154322839b20ea37742d5878f0f1a19b47038d7113ca168489f8a251371279652789cb05522792527c2ab055a2a921cdc25d00aa005406c84511e520e6c5208cbd19962a5a520c0d90b32169c65c8a411462432c527425d84ba1a2402a801511923bdc7948515236e09fc6f54a2389722c0a13fc14f21fd097602a86451bba1e346b8878f1c0e09fc83a85ab0cda09742d08a23227e26e2511c66d055a44fc51949a993520ab45114a6b8b3216843368a8284bb0154322827f20ea16ac3368ddd0f1e1a2400a8787157a169c45185e3246e3bdc28a8d6924fe0a845ea9021089e0972451c63d15ae48f450b45ab9e8a16ac2d08e1d114629ac2ec8a329c3b26bc2e889b8950744fc541427f8d12015400a85e508a21eac71d861904fe032421a85ef0d52142c6ba82b11e420a8a6bbc0551ba516ae6bb85ab11462e425eac68903662f526e2c02b0036043a6d2c65706b6132c23392c295ef13fc27e8af69b1b1a2436e8d69035e0b9202ac01f00a90e6e33792510eb213f41cd4d73a1c6169c6b7c4ff0a0226ba589c5050a0627f254bc759152e3d123accd6b0f321c3c6b9908f0eb12a5e5898a950b9e2a5a589c5d30bae2c4a68cc30f1edd015602a8c7c999b195c233835b25853286086883a80ab01543c38c83820a30ee08688b080ab036400a805510af09dc83680f385b2215a02ac6890f0e41b487f80f9021e010c01f8c0100aa078464180f280ab02dc160805481e7086c24a80cd1f3a03ca600c0c704362c025ffc4b50cae0d6c60f859296030b0c1504acb892a1872543cacb158e174c5d0459f9c52141470e4529965a141c4f144df81b214044eb43d594d6141c4dc439b81b23e1c5804015802a1974294859f09be005461d863d07aa0e6c6e28a870b42289c964878f1b1a3462543c0150b3e0e6c26f8dc507aa30ec31e8ab325921e3c6c6897889bf036400a8c3b0b3e137c3c98bff0c8e16846008a2707aa2a1c8b182ad1c7d2ffe6008af31b4a2ffc5af864909723d2264fc7b10ef244fa2cfc0151876167c32e85289877036432e87870bce0e9435d92292306151c0238579205a333414e4add936e141c53447938662460a2d5c5d90ba2) (q (ReplayFast.packedGroup 6 0x10c621c84310b95121e6d7850509ee249a214c8ed223216c21ffd25f10fd0fde4d184bb174d0fd61e18e8287e728241568ac8871704fc1c2c2c3054500de6fd803686f70be425741ef83de062a130c51914dd019e7308386806f00dc881806683df3e0419f4067806e019c16c82e104f6060e00f82a302d61ce2033c037233e019a0aac6891199019e01b80670536042c2694067806e019c3448ead04c2007a033c037052e1a2403391390715019e69782db00ce060c72a80e71d6e1a2401b810b05362d8c3c382970596383400f810702021ce44368c4d02d6485c1d2815483070b6c03380371a5e0a5c0838e0d17de12ac60f8f0b003e49e478c4067852e10a403382f706c2416474385c111e9019e14b80371a5e1a245f78e0d003e12ac39c850d086500de033829b052e00dc0f7837b07e60e146e085e909a6060a1c2c06705c200dc1c281ee87e70fdc1fa4385a3323eca1bdc3ff25a909de0cc901e83df019c13d81ef006e019c170829b06f507be03382d9052e29ac033910d006e09dc16c829703de102c15082a3242e0fa417b8d350862195c2c78ffd079d07be033803704ee07bc30a4155a36605520f7c42b00ce00dc17082df052e19dc1f9850f0a1641b46e2861303de39d46d38e89215e0c54580427785b20b8414b82a31cfa12ac0ca8dd4806f09dc1c2803700ce0b845a88ef70a8e121c8e74277a30600de1c2803709160ce201bc06704f600da111c63f193100de2b58223006e0e14033849d0926125c14b82771f3e182c1f4829b09a6347c17084890e722c02305c0670f0e0d7c35c87150c1641b4600460b820a3282111c06705c20b641c2856b05be1e1c14d829705420a8c90b80f909a6119c244810d10761ce41d2914304463c9424c8bd28ad7019c1c2829b1a2218521c2c385052e178c0c1c5691a62060a1c5ce5521be29ac255438580ce0b641708385067239042468679054208dc39c9142870b0e1403382df05b20a5c14d818b05460a8490b827b07160e9411191b316c6119c247819517a50e2e13d829705b20a8490b87870cae1ae46418856870b019c16c829701e2395415082a304a239f438c84aa86f74664269418b83160dec1c5837f070a304a0c0d153030234ec38f43878a9609121bcd2890b250d4633a910884c3176c311424b8a9623d2122d025184e00ba111ca271a1a176452a421f8a9649920c5c37b03160e041bc8c288317305c1c38d4c830718e431a85471792226c96140678d12019a0a8c02b067d019e0a882db00ce17946ec8e2c82a30b9403387870bca3b1c6488623085e11543eb40678f0e0a6c3448067036636ac3c5815109a61224086810508ce20ec10f41518d12019c6d5878b02de0a5c0c581b305b60a6c165815116c641b46db81e102fa060c70d91590436310c5158a291cc6289a0c1c17d07b2305462c82231a9634f463f8d331a2a012c03d824b03060a147018a371472290c4268a3e82a31a240338dab0f1606cc16d810d020a1e1c4588151091a087e39c90d282a31acc71640ad898a130c4a240678536019c2698489021a054420380ac82a30a6c03384d3021a041424484670d6e0b9471c878703b220ec130886b074a045c2e684d308ce0b9475b87391a1a3adc16581510c3a366401b4151822e10f43058151123624fc4a18941127224c4283808f1ee1054608b8151043e0a7c1fd849d048a0cf66638c81182d091608b8c5d184230c45f98c0b06a2300a0a8c9a7145e28a45198a350a0e068c1ed8d0880cf0b9471c829b052e0b2c0a88b6320da36dc0f0817d048a010c056821d00ce0f64149cbc92435019e63f8c151a2a34cc0338cc2848b0a6c5b1817d1b6e38e4165824507b22f242b5424598fe305468a8d331986088c033ccfd048a049c0334151821a05440568d271d590546086810508ce0b9471c878705360a5c41d815117922d42130c25f052505461d282e508ce38e41658eb702a2123c0ec87391c820cf417785cd03c212ac08b85171a1a046c86f80b70436087c4d38931204e28d20a8c3a50cee142424682610c46045c697815102aa316c45485bf1a19316e262893f12720c2c62d4155985a323466e8c651936049c0aa4d63868e007a1c4c5490a8e014a1bdc3891ac60dec1be8c2c9ac730941c18d629aa31444289833883c307bc0d981e09603354479283fb16023c8247ac5fd11ea3a1a716c2e51a4a0a8a6a8d0ff18023c82686ca55144e29844d68507055a3f9262ecc5d06d63f0a435c10d10d533de9528cfe9933072463a44118a1e104262ec38306d6334464c815518b933ae2e285c7011206ea5f7c6891d5a3adc20184068eaf3374616812719190e266a88d4b07123052079c27701e507be716875705c905f60be8fcb17de07bc67b417d9a1a05f46754fb5808e39ca7d9c0471b8a0cfa64bc047067d316e6638c9718b6055460b4fa987e640ea7c3c3f320bd3e06177811a888f43fc0238c22836702dc06381b2806f00dc223471f83021c7a7beca6d075a29fa7b7c5051ecb0c348328f809ebb141427b8a148107020c044840a9beb18fc6fa4c2b8a1a30aa7abc8031f093d267a4850709f2271a7a4c9c309f62aea765c9b309ee26c238bc9df09f62cd2210ce91140a0ba421087169b77131c7654d6d898641146dd8d6c999713f4665417f860a05fa79ac7670e82) (ReplayFast.packedGroup 6 0x388c3c787870c7a3604517923d01aa26d204ace230f1e1d9c130865d012a36047cf898c812b191401b8363012a1e1c06ac01f006e1a242ed818305b235d204ace230f1e098432e907520da079491680951eba360451d9202812b41d471187970ebe1e543bb878f0ece09840c9809511da192406a83f30a7a3e2c85684271ac2253c5488ab910a6072c0e381a30c9e0c1429c8c4f0bf211140894095a0ea388c3cb875f0f1a1bdc3ca87770f1e1d04130847d218a12043188633012a360c0e48d61129a2a3c1768abe812b41d4130884d0bae40c42ad8d61157e074c62081a322d2025429c4193832623b45038bff1d41064e83a8e230f1e1d0423e84810c6218cc17581930c922f5445180dd9c461e5c3af84270f1a1bdc3ca87770f1e18f47dd923d102a204c4eb864f03a617e42be8287069219ec391903d01ba36f27ddce230f1a1bdc3ca877713920bb454a41939c461e5c3af878d0dee1e543bb884d032627f45c58afb05db074c32782ed204d064e2ec83dd032627227adca0f055a2b3a6bac2b105860b046ba849522f93bee81690068ddf021404484ec8d5f1abc76840d581aa306437746af8f1e1d0477d85990b4e29ec3578a729df73eec2d08b9f0d5e2eaa2b2c5db003d03563b38efb01aa159453981c915913d5e3448ce90bb647927a6c2611b8a0d0279ec8ed09822136949884d251d384679e84690d6644447084e4f8a06295a178c2f11c9d36de32d812108e63b926cbc5ef23d511b60ee82948647119c1918d97066e3d5a223c20f08d90fb610c87d081d303a412142938a0e0fb2146c507210d09862238f4d15ba4614223865d20123d6c60d8fdd1b6e1e4c79484d320d219943c78741206e0ac414688790a2e098428590611fc2043a130c293113a0c0c2408e8904c140de1518c231fc30cd49114db7888e17ac2b78447206e3d347ad8c1b0bd640240238db71136043c611820b05460ac4163849510f2384c28b85ef0c3a09f47f087aea06f17ac7a6810d10c63534107889a9eb700dc75b92371e52342a478c8f10545111e6e0844695bb0e245a8444795ba40dc8c1906d1eb6111a7eecf2d23153d6e0238fdd1846468256ed041021a041481d8f5a87ab2b7489f83d4a0831e1c8db8d4ca07f0414401503b8f0e200a81bd037230641b429b8446a06f19747fa829c897b12f4357503389821242818c5d50bae2a3a816c5d50bae28a2812c519204d40663228e231c561e3c80390cf0baa28a2804c5370029401e51785d914cd12c62fe8e87189a485c25885909ffb42142cb4ff58b5600da7f6c4b9158d3fae7c285530af13f861ab90049fbb15147da91589fb317840dd808711353f5e17983409fab26641d689868a63492c2984fcb81fe40742564fc9937629b40478a349f8f0aac6a9419f855208b40cf915e9f8708d42054fbb94e21abc53c48b7916e20727dbc4ff09fa2ae272ace5517713c762f38f1c9f3f3e2c9014f87949a291c1b88a488c9319248ad4f81a0de47ca7b8c8411f1519263248e2a9ebb131c94a4f19936a26c41b889ae9e171d9c07a4c599e7a31643594ef78392172a519ca33247a26e276bc27b0bce00dc91b8e1b080a15ba36bc59d0a7e476436b4ecb8c72170a3dec30f0f793a266918d07236607a470c8d3883cf3ddc0f3825f036539f650d81a51695398e76584fb0a0a29ba730c50b03ad06ce0d982e49cab2eec2ce8a8a9ca314045104e4199aa1872719c2131de538b65d485051441382e2808a1a981719cc39e91c91815380e133905c9bab287c2838b928f5318fc3d444dd875a13726e9d06d1931370629b8daf9d02007a6d3c2111135368e25d8ba2878f17142e38551078d3666771816917f9035e06b804317f9353619185789a97010c0874059821a01642bc4d3f86120c344fe4a239446497a69ec02f078a21b269dc7710f3d323679e8c8c9a6b436427b8503170918b631685ca8af714f42bd40a7814e1022511c639238d19263238649144534ce4a88693129d15ae3c3810d0af2177c2b54d278342056a345c5011239109e213851b0d15347e2ea86709a2b17f42a591869a2317648e84c8183523202686cb4f144230c476748a98d2612041878b888b1f22a4264858e9a13023c5df4a9d99e22e0a47ac5d50bae2a7238fc71f11ea2aa267ecef303863262650c63f1e6d326e1f48d1f094a10da64cd0ff18ca3c82646c1bb0b010016002840891eb1c7c47a4c8192de068c4f44c7f8a0224ba632c0c7043632ea62ec5170bde1ac262dc30f1f8e3b7a54bc147152e05e20cbce7d1d26065c151419599de06547494c59863615e2621c48b1f6530c65a782ab14411c6638c892e984f17644fe469d92e61a744bb4c0f896a38ca605cf9b005d2fce2698b631a7d2f260a3850d08ea0f142774b0181964102535c47120ad28fe5d485f1174d28e612081730cf1247e91c84c31fc123d615589ce91db23b42ea85d7157116fe2df8b530bb22ac244dd241047921ae435889b174523b656385d916f51c5e7ae8b9d09f6283234bc6970e2d226e184830d171d21ae185830d1701215e7288dd2909b175c948483b89d613c433b8f872166382a38fc2ad055227a238cc1a512dd1c5692f882d19d5182e0d289608b9718fc82445b19dae247a2c7d043133d15ae18f8c0f1ccd151e73e8da30545127657082ad1441)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c432d80d900a200cc0e584cb020a17e43c38c3b1fba14846ff830306931acc4788e39069114864b68a51098e3a220e5c033062614c4337866d01b201441308dc51b7611fc1a0866501ae1e3c3c687970a42381c8628d710d821d7c4b289df227e068c0e58b3880b7016c7bf4567861e0b7c3178f108a432cec20e896c88ff16c420e8856806714c432d83130cda03640288dfb036a11fc2338105021a14843c388311fba159c6ff830b13b62c8c5228961034600cc8564567964a279c6b68a508a4301440e685670faa220c40081a31ad911fe0288531062606d4337866d01b2098432e81a706723d1c2699063198625940d189de888f4b8c33243d5861e11fa189c62d0bee1924189853101b2388c7f2878f0f1a231c8958e071ae244fc082810d0a420f542f3883f088e226a1eac0d91c461e346b8878f1c0e1d9c322869d09f60f5432c883f0b0232f43968f4887ab0f543538ac1227e2afa353d2311f162e4234ec645140226bc34889c28c9317dc02882610b9a19ac2e7862d209637e45988a01130a191426386dc8c5b0c4c29885f98f0e041408681bb1f09147609a8e9a862714c406c90751fca0c4c83a85f700a209842e685cf20962dfc5988a01034a12e432286dc862741d429880d91fca175c83a85f90bee14c406c805104c2388c3c787970f321b2c3a0875f0e1e035c47a88ed1df6213c4268f3d034a47342138ff91dd61af40b0851d06260ad413686a68bf314c42fb80d900a227747118fe50f32175c38789c31d4e42a438e45f789fe14c42ea80d91fc9167e06b8d8c8acf26ac06b8a248a63014460d45218a0227fa248cd770d39118e61389c8869f39641a744338b3a4a7a1f9c55325810f9e27f89fa8767142477643978056396a0e2c54f03890e3627b86e48693119c2b3430585563b3a176c6411a310bae3c38bc685cf0b2c4f742398dde08e216fc5031a090a1e0728828850b0a1c14285d50a322aea143c5d7050b146454e41e78aba0c2c69f89f883c30a7c79d405180a20a140f381e0850b01448ea8eb70bde384c158816f23ed08ae7ed90931939079e00a86891d6e05cc39c41e181ae00520c9c3091d3105f60d18160803b030400e8c3c8227349477a40c38c5a38aa02bc5d518e2030a028c29700a2015c125801481ab152c3448c4d0b2e12c49398739092a13841c2405780a200dc6d28056818713fc26190fb08860c2c6d8851907ce0ecc1c6405780a2035402b82610186064c0be40d580a2015c06a81131c461e3c06a86450d22064c0e480370cba41d48368a3b1eba282c34485fd03c2165c1cb8d0682270724711878f0ece357c18784fd022619142eb8d830c623e42089c65d09824a8206ace230f2e1d7c3608787006e1974901811301aa3edc4a78f4d138a068c0e5c539026610f402d835b0745044e32e92031c461e5c3af878f0e82191424884fd03ce13f44a6865d2406270c6fb85470a2e11f422d865716d5015e028826100ae23b40c9811280af014401b878700ae01440c9c193003d015e711878f0e821e5c3af81cb04c2360463385471b8a11f422d8057130627f46fb865706b6464202bcc671c461e3c3a0847d08b61a4c240922d0f2e1d7c2ec8fe51eb6195c1ad8bdd0966152c28b85210792015c29841cb84c236046338ac70396079e41a865717b9072e1308953139237dc2a3851708fa116c3cd41938d12176c67484b082fb388c3c786450b3e406451d8cad123640cc4d740c384c23bec51480c31455044e5ff87591fc9030e711878f012b0c3c2818f3480a3098432e809500a21e1c00a83a50d12176c73d81050cf22f847798547021a123424480c281bb28bc2cc8a3080a302541308051006e042c91685471ade3bec31e8e2320321e3c3c689a91c0e35c406e82ad123626d44db84c7215a44fc1158a330d12176c0f3873917c212244d98c4718660a1497240dd9262269c5178a31204e05f428c85091459014604a82611c461e3c3b380370f0e0414085805103260b7c08980dd1abd044e2a380370216388c3cb86c102fa272c4aa84c7034604cc265805b02261d5a0becc1901bb0c0c7d54051821604342a383631c461e3c3b3864504c219dc279850901ba12342448ef3050e01447c58a3b039228446c185190c621ab2028c051139625548128ad080a3388c3c68d710f2a1ddc3c78e070f22306489f82eb00a226f48128a9280a3388c3cb875f0f1a35c43ca877703a64a7c6a785ef0bee17e41a2805105ce072c5698861098e05f48e541cb8376072c2e142eb928e25444ab929f21c206ec6cb42df8326388c3ca877721c63f9416f82ad142e275c75f92a314310b7e54a8ad71d7e4a8c56c40dd86c6388c322826109e614442848ef30a8e123424482871fca2f547ad84c70a32409c3568a170c6218cc23180dc850f043482580c3843206ec2bc83550186072e21984aa83274a8c825417d993a3c0c92d834882270b7c7ce921702f90256130863d0f0e025400a85db0d1219e408988c91da21e3c0c9859914d229cc518830f25921abc28689b6832700542ed863d14ce29c451792c9136a33a43d98a788227005434485db0cf213cc13085a70b422b5c5c58b9f133617642608f45055a035450b40958c8a02546e5826102263bec711878f0f0e18f40c9923d01aa3c620c9ca29092228aa089c2611df6) (ReplayFast.packedGroup 6 0x3af2427ccd5081d20a63258562902714e443d43238d66384419148078a322d92400ccd518e51fbe1d5886c8fcb176c416861883f718fc0fd44278a1a051c15384270dfd1f5627e8a768f7b117426c479b9a4208a418183ab23250ec627a83b08eb343143ad90528e5b29241868a448e4724e4187893a837b17c433681bd11e622da38ec9590346273a1e0c3b725090c061e0831b06011c4e27f8b928dcb17c437946dd8c7e140c3de46af82121f42208cf251135029e28780a708211a9e48d84fb12791a7628992a28d1f13f495943e78a020f9a25ec4fd0979197e30a840e80431c4c0104239842208e2324c471005d18b662a8c4c86170c341858b288c0f031c06486088bef148460d459f8bbe440429c83468acf177c1dd8319250914e62ef831f07764a12298c5531c2d14b628980a11fe514a61dd802e897b13d459a4317897a18e418b452181ba114e8818050847314340a282388137114c04d44bd877a35e218bc513077a33b48998147157a0c5a23fc65d098e4a821a3c3470fbd118e2eb8ef6848f0b5c1238d9281bb037460d428784261c745fe82a116020a1a183d02b18ba3c1a142c2131505073e0e781f081bb0c1c00a8033006e169c2cc87870aae1a247308463212a466444e86451192037414288ba88c71a2413d8ead23aa113422a86010fae084c3f24427875642c220ec0a304850f762858f2f075d0c1e183834180660c4e01b84511d590c1e18380331cc2326487e906c860f00dc019845106820c4c01985df0d12399c01b90951cc219bc3368e230f1e1d0432e83dd055a0c1c28c9027240634ca1f2c3ab21c10c1e711878f0e8200cc73083130bbe1a24733866d0cde00dc228909507ba0ab418387950eee2b4451681d308663bcc10c85ef03ca35144a8811305b2409c0d1867b19510f763c7876707ba1464356863108ba157c4e281c913610f764e389b31f1628421edcfdb1b2e3da21d7c3bd237a3a9c31c834a86b3140487a434989ea14044e343139c461e3c019868903ae00dc2798451219e3f9484a831306833f9c2f78fd31c250c4e711878f0e8200cc73081d70a1e0c1c01b84510bbe0c4c4e28ac50a32409c4a743138f661a2471187950eee1b843c7874115a228b40e984330bde187c13381fd0ab63fe2183ca9125c22a4a173c21323de181c54142858fde0372106c5e11d4e084c60241e79d5a47543028495058632bc1c241e38bfa47520e5c30d097906f642f811da52e1d92019c26100a200cc02d8b2d13fa0aac0d2811d15f603647118e2f0f1e0ac4365819386b20a8a08ec1a505563fbc263898280b7016c08e81bd0326098401990e3002a04147f282ab0f0e28647118c3b0f1e1e348608a16832700cc1308759037a014408e8c1b0cb6005402d906d1b8a3f9471182ab0f1e1e543cb8d811bd6281c4da89290e821c9c360875f17ba064c7e8812f0c7215544f885170222389a0dec11d002a016c01982610cda173433585d120962864711878f0f322674365870f03421af47018160823b00cc0288261023a14c40f18f8521c6072c0de41e3806609843ac853100a2035c0dec0d904ba3f9208ec11d08ce14c47c181bd039704340828fd8837b119c7c1855110ba3faa08ec5cd0cda016c019805104c2047406c865b037a37ac6c0906d1f26199415887990e1e0b5c1338e5d047a010c106810f00ce078c70a41bd8cb603642ec866b0cda016c019805104c23fb423188ed0cca069432287971c5e40f43af82b10a2e0a1433d91a908de10f41ee81b51b8a0d042dd852c823b176402d80d70cda00cc1308fed08c640e454a405b80a20984019865d149a016c4b481b51bd635b42638b2109960a7406c8cdc80b7014413080330a522cdc322805b1836005432d928d0cca1e3c3a0896920da3714240847d17ba0c2422d855516420d6c6f5903d189e145c7f4405b80660144130805b01ae097202dc05104c200cc2948645166e278c4b4928d241a37743c786cb0e8212046f583e4806714c4189805100661e1c6c6821d0b3e19bc33680d900b60aac5008e230f1e1e347038d71227e27fc64180330626014429880d90cda19bc2cf8d8d043a016c1558a011c461e3c703878d1ae244fc4ff87670c8a14fc6c18f110076248c403828304c227e40f384c1060e06d44f5865f035238941ad8461189e334408e81bc80b71e1c59889630c8a388c29f878f0f1a360c7038d71227e2cbc02d8c831651016e52381c71c461e5c3af878f1c0e1914788803b110a222433184c1060e197c230868f037a109c1d74033862614c433680d900a200cc155805b08ce041408685f90f0e20c47ee81cb09960b9c1a483031bfd0d26265865b06910b9e0da89e7125a26e450e8e23098e42b43cb8cb10d8207ac09941cb80a214c406c83130066016c3c38105021a119c418865b0cda09840da8d7303960c2c60c82e7198d072e298865b00a20364189865d0066016c2fc82610f0e04140868467106235cc15581cb036a37ec7ee8921115626b44f981a9022e3e2491f83da8397279c4fa8d6d1371016e1898033055614c432e866f0cda036402882611b8a11fc1a080d7039610742b389251c461e3c3c687971c0e35c4360875f227e28241ad8f5d035204cc02d8538883b282c20e892c8397072c29f8567124a27b4264906a8397282c68789f48067)) (q (ReplayFast.packedGroup 6 0x35c41df8ccb0656137c3dd85430d760cd41fbc88b121d0efe73685451ba20844742833511150cae83a84f322ce34ac06c8e230f1e381c33585410be2240446342858a264954761419385460ac47e34167834a0aac38786d305ae380c809408d82ce2d341df8a1f034a034c046828515123bbc5dd81930ba22e4c7948b75128e268c1fb84d3036a01945ef419382ce2d341df8a1f011a2e9c320819281a72edc1df8a1f011a2e9c2828167169a0aac0698b9308822eec19583a51bea2dd2195c167169a0efc50f808d174e19040698b9308822eec2e782ab1aa60ac4151832b0652308a069c167169a0efc50f808d174e141432082ab0baa034a195c167169a0efc50f808d174e1414320828505560cac2208bbb0b9e354c3cf82b11b9e0a8c09a8d57218e2eca220c2850bda02345d383bf143e059c5a6891104260ebc5d982d31dc61d54512432b850a17b41df8a1f02ce2d34488867508a2102463983ab013a0cac5dd83af1d4e0edc5d98ca70a323ef458b432b82ce2d341df8a1f011a2e9c2828641050a0aac2e78f950ce20804169408d811a2edc31f832a811b1e4c046432b976e0a140468167169a0efc50f89110656173c5dd8213075e2ecc28c8fbd216e2c5a195c167169a0efc50f81938a020aac069c6711aa61b4c1588192811b059c142821d169a0efc50f82ab12162e4c6ea81a50bce0cac2208bb70baa19c46a986d305620ad415b82a31d4e04d41698bbb1d3608040468f9517e2034c33d853488830cac0b38b4d077e287c6ea8b93050a0aac06b85ab17762dd42e884432146268a195c167169a0efc50f81a5050a18fc5db832b1512251c4d181b516ea01945de428595be1c4c5c985d90c3e2edc0b38b4d151209ac1df8a1f055628745dd8545050a0efc50f8167169a09ac8f08b7508861a74220471395be187c5db816715120efc50f8b4d143a2eec2a2834f034a4b145d98e3116ea1464386875f239a1a7626289a2850b2e9c60487070509187e0b38b4d077e287c31f85d713090efe1df869d1512187c3898a2a8c3f059c5a682a7026a051c5d985190216187c5d347138c7e059c5a6820104262b7c15481c904d626ba34ec3bf0e2613d418b8bb2822b084c2ed810702022f1465d81bb0e2a183408a43bf82ce2d340858ba7077e0a9c09a81471766146430fc61f1aad0efe0b3801f0d3a19d4488810102162e9c0838b4d23e2083c01789a307ee06a444d8bb3028e050437f83bf1e391a7600f85e7177623345d384fd02ce2d346eb8ce917262ecc28c845d075a135c30fc74d0eb64b3c4d143d3841e086400f42dd82023c52161c3d30fcd08fe105823e831317b43e7852d1d5d059e34e85e70d3a0a5c58b82dd176e06240b382b10d12440c96b8ce9174e0fdc6e187e71765059e0c4869d1d4e059c15141898d3a1a2416182a31d4e09ec8fb81890f46187c6d58fac85871a7401b891105820b0c51442e1829e34f216ec0370d3a0cac51982dd05c20a8c70d80f902d2352a519c69d146328bc33c49ed834627b2517c0371c123b5a514c4951d59238647087a68d3b28a434e90fd17251a76514869d143e140456f82ad0bb2023c01b89a3034616ac5db863f202128a61fb8ba70c821a7450f850115be0ab44d181a311362ecc7308b930bb241e209dc7a5034604ea34ec01f0d3a042c5148a2b8a6e2eda514cba71b860fdc51482b1187a0a8c5d981351f8128a614b8b1714521f9e3f391ca94532ecc28692a28d3b1a7400f4a25826a355a0b3c01f23ee059c8fa4a1d95be174c2d68b4d143a2edc31f8985003e287a4c2ca8904d60aa40d28984943b2b7c5a685d30b5a007c50f8a1d0e0e30dc5d381a5247a1e4c5c9922d036a342250ec01f143e2a2456f8b4d04d60a1635e89a284c70a147538263178928061598a3684bf097c14582d9150527fe2ef86a8836306c406649fd805e0bcc60549fb801a36b240cc03718350a962e88e230f1e381c3a68519075a21e47b48fcf056218c409a8819054927e628c856293df144471a49ed8976226a4f5c5cf22a11ed63b987771c0e1ed489f446d8c6e11b219bc5e320460cdc29b83cc866f178c0448b510ade27ac19b903e93d7178c5a890230a9215bc8e7856f065e20824f3cb59053927765228fbd1359272e01b829c939315142f185c5204235324e2cb750be22dda256c1a916410a2614484ac937b0aa486d49b98cba0364290829c936f1e1c41849b595162a247be90d093633c6c32c84b0935f175c6bf49ab941e448c4c949a98a3e2c524d3c495074504ae22787e4825304a40958be2933b11743df494d929a0da41c18bda931b173c31f91610dfa0c0c3bf8d4687df0eac26d408b8baa0c3c75691d50d6a3adc21e85ef0402022c5028d2d07dd261691e912e92db13e463143e38c7e17643b386e90e62357c1f1823292c70724521457d8b3a14f42be43db8f1e1e343a68d7107b5233e46785bb0b21067e135819e929b32fc1bb8bd88f173e8c3c541819bf606024a3c5e700ed054600b815084ab0a8412a8a82925b246c282893a8e5b1cb4526407780de03a403b48f3816e39a2476c1a32415232600b81ac918f036470948bb84d631d245bc1a52351071610781c48e371c6c12148ab9e5a462415048a38a323794349489b9e0622166f1869290f7005c3e5485f8be2174c379485d8a82) (ReplayFast.packedGroup 6 0x142c7978abd013a1cac726409d8146142c74140018146142c79781ff01822af404e820b046a000472040a38bca142c33c83b501820224051872b033649fa051c1ab077202242f28243242a028c107802e835703041dc83b509ca02242f28029002e208467782a70ef61cac04e82428183142c37781e5018206aa0f2c50b20c21bbc27684e90c7211d40ff80a3104a00bc14f81e504be48620f2c50b09da13a423a86ef03fe028c2f281e50cf107fe2858abd0bca003432f823f19a906ae2f283b50772431c0d5814d0e5610740f2c825053e48520d5c50b077241842f282a709d6356c10786370c7200bc05182431f6a0efa0c9c0c90172032c05f8ccf0de1037e0d591a901be0b5a0abc0151e21052e1408e0f0f5d04c617c84a8823f17bc15888c68233383c14080f10f5e0952034c2a904d60acc7df40358bae1e3c3ca87990ece1ba41f186e10e1e357c11981ff1c6200d40ab806881fb007c6a989ba817b047c07e8b510a9246148c181b9017a045c85f8291026102f607e8b5904c246140468b510c7214dc0dc8cdb023202f405f89190c1217c45f34119a30a2d4431c8cdb023e2d647948261011a192c0dc853723060cbc07e85490c6a16ac4018121233a0a5416c811922f61d745f38a3f0be219040a5819b17a5052e158872b2276007c87f871f029e24345da411996b206e429b9183230a2d4431c8cdb023e18d4090829505620984046864b0b56007407e830306ae40148e28517087612d43408be70f62046451f411f81fa2d442a491850a6e06e40f2811713ce09ec07940fd9e5209845ac8229146a16ac53b864123060cbc5a88847100629b429b8a8b0ba24614046864b0be203f425a83991d5a251452981a9083629fc080814f032626ea07ecb591e5209840dc8537230646142f1832f063a08a451a8b51108e200c2a4814b1b220fc422b919d089e407c08f80fd03321cac72587e1080a386a0a5ca6d1516174442383a706ae38ec33a82570c3a1cac08f814b1b2a145c4da42578c2208e6721823c84533ca41308b5914da16ac53b85030c82460c1978b51108e200c29b8a8b230a02341148847055a0e244dd42298be2192c53685d112da3c9c3798a7f0562145c19b814f24b106e68c18b51072a0cbc1ce8c1f037203dc40141b98bc6008c2b78569065e06e40588802844336dc75180c724ed033e05b82570dbd024e21d917a80d301a406780928413182c4904039808e043a010c72100720f7c0104085810a05a41128ca71f32342a0cec1a51249034e1758045987a0304158851706690076022801d043a007c0ce80d30506007410e804509e6093c104913d0bee459c67a4209808a06740e8d18d258d034e0698045033a007410e824f21a9034e0698045033a007410e824e81a70a641d881d119ea388c3cc870f0f1e1ba406984bd033a007410e80450cd619bc135915f0562007c15092c7040237b489e41d181b20a6467a419d81a6469c531819d1a520074135916f008a074457b80d91c461e643878cb7245507460ce8d2901a6067e1418c1a833b007453184f3033a072462f8c66833b007406991a714c645bc022866b0472067c1008efc81a70744069819c83a3440c022419d833a0a6c00e821d008a093c694419da2de179434480451b1645ba00ec01d052e067400e804507ee3a040e88cf50a4244f20cec045028e13cc7978045033a0fdc00e89151d5206bc1cf8221019609cc7258f6704120ee402942218442107c114439f89e60e7a0cec01d1f6e13cc92a8d2901a70a5c290826118cd007602281d107ee034c0ce8d29003a45ba0cec1d107ee067422085f709bd11061fb804507f31e1c080810708823abc1e983f88883113422a8ca7162506760228e8101a6279427180451d0244f43378147187a2454158819d1c5d034e02284411d02034c271c4fd1745034e02284411a523a0467a878709e6138c20387d50b3a034c32c80a51e462232271c44109bf33d417580448883036402284411d0217dc89e4441808a110426f8e8118cd137e22085a714c5110600a831700890fde0229177049e3eda19ac0d910f10cae194840a849f0c5c00f4239996e0112113c5e1048636a404f823883a313cc3429255008a375c7db4045808a089c92580dd03a234aa113c22709e641d42f48ec6844f01140e88c1b1a55074695f9074808b41d427991671a56191406c8e230f1a35c402285170d020ac43c786e903a21a3c2f2866b0cde0a84100824f24963b1c672822724a1093e022889d20ea13cc8b38d2b0c8a0364711878d1ae2145c34082b10546138c1a7916b1996432426f4045913a41d427991671a5619140228ccb20c20744347907509e6459c695880d19ca1a443e5924a808b227483a84f30bca0ef476d86b10c7211d433c8e57049e183c20784090432011441041d1913a41d440683af0656492c665907509e6459c69580d90bca1914788830303a20cd40518243077f185463941d18656492c44e907509e6459c69580d91c461e346b887950eee1e3c703853f0cd6071426f8f5f0be20efc0e88b030b650cd683a889d101a13cc8b38d2b01b2388c3c68d710f1e381c322888b077e137c19a854d107e0fdc28b8681056220821fbc89d09e641821dfc4f30cd638dc9044335913a20341fb432b913a41d427991671a5603644068e230f1a))) (q (q (ReplayFast.packedGroup 6 0x2964190831d0d0a431c52a85d10baa297c197c537048d0c8651385d30bb2175c52f8a55069e091a18eca61063a295401b8a450642297c2e8832f135a0aac2838cb8865f0c741908a5f14c2005413082470c8a3c4408583d8864300dc14e8037148a0c8451382a9063a298413082470c8a29542ea803301b238ac192c10b1c9d0c86530831d1b3200ca18ec037126e298452281a9098e4aac3cb875f1e06000452c43198b9e39e2172c77f1d2d091e18c824716ba0c8457882e500020cbc5b2831d16e20e3419b431d85ca00045b2824716ba1a146eb89f113da25da172c2e515620aa41658325048e4b2c2df87310e0e296c18e8e30866f0364711432f8002201a192c24716ba140c27b833716a50c8615982e515620aa412392cb064a0c8440389f1000216fc6a9432585ca2ac428f8a5a848f0b94558803716420aa41238af1064a27c4190831d08290c961978001048e2bc401b832516410cbe01b8b21048e2bc417285bf021627c41978b71067e38d2197c10b13e20b942df80371642091c57882b30c7a3f1a123c24705322dc2123c2e5156200dc59082a9115e22d4459864501b2388c3c687970f3235c43af870f065e0f440008b6509ea3f6c4038fe50bde1a0420b8d0105620adc12381a513e204241a3432f8c8a0b94558803716420aa45a985bf09fe38aa172c31905ca0b2c1978c1b16e10cbe17282cb050e0cbc5a9868505ca2bc415985e716de0d144f892071cf62d945ae83ad239638848054345865e129c92a82e515e20cfe1598fc71f7a4b2c2848806865f0b945788001231a27c4192c8071f790b9601b8b2105322dc41928fd305c90c965b78b710c8a036433082e50f1e1e343cb82b10e9a35c43af82a3026a0cbc192866f05560b344f883210b1e14ca192c64501b219843c8878f0c7a0c947f28b5309ea0cde0008b64865f2dbc33584a700022d9440384db0b5e3f6a192d25323a227c461e8b648643145c7668806863b12b44bb4319806e2c82172c0d91c260cd42f782e51642145c32288071d9a27c40d282ab1d650b96344827b057e420445c8fe705ca082c077833b1b5630f440342f5994e3a9a178c0650b522f8a170c5d11e7d07fe2a586850bb6165c0ff861a84ff0d8c2d180651a86300a13ac59d1f16210475f42738bc6238212fc3ef1b8d08fe13a823e84b3042c2b54257a2be0aa47cb8706845317b44438d4b048508564bb81c91295081e65387f483ff468c8424039855a00e201ac78f04d600d486741f18d0a176c2fe920124fa186a0f7ccd1198e0dac5f140a381462a620e7c1351dc5016e1e8805a837f0a5c29040e58be23afc8ff902a814f25d44bd83ad12e102767ea89a480e3421430c40418c963efa01cc5070bb21bea006c987243e24ba000c041007200340008ddb049e142c7978c9300e221ec34481b50d0a010c01f8c731002114430b90e704b2134c5b1811717ca330c6518cdd1e562f7a038c0011bb6142c797824f001a1cf41de825f077200bc8368039801a00046ed824f0a163cbc34485e508d207c412f8041021a324c41880a7076a0ee47d685790072335440086d50c3901066ed86850d120a72006c0011bb6142c79786890d0a00342348331063e0ccc19281cf04be0104418829c8083376c006831f08d20cc419286890d0a326c020829d24ba3db2020c00d064a0cc46ed86850a163cbc199831f000211a40e7825f005e1a240ff8cef00e2335410a90e7053900e610a90e6801b011c12b80011bb6093c2858f2f0d0a179401c83bd189a025c9588219157a085c796888b19aa0d2c90789ff001a20840a7869501ca0c6417a89fd234a045c24c81ef14c2037452d403984ae376c0008689013a00b419f8451008218e42a7803900e30004127850b0bca1aa42748fa10451010612b809d005a0cfc2288041068a0c0c000824f0bca142c0388c69037e00348b286a8837f00046ed8689007307fc01c40719bb61a1471f8345003a000412786890a16306c38f90b90f3e1de40df83ab03fe081c04680711caa15cc2144207a57a306c2c885930bde181431b8a8309d6080409a85b51a1906fe22880011bb6093c34485e50a16003435480e5016e02e430e8a831f5a06fc103409d8002097c12b850b1e5e00bc178831905ea142c6ed800104be093c34486850a2e38fc68d91a518361c7c85c809c84bf00a413f42578002142c797834f064e009413f87ca80e338fc85c879f1e6e35c43bc913f177101066ed8001049e142c79786890bca095c34a80710082103c1dc81ff20c21f2c19f839d072a376c344909b032e12aa12bc0470002376c3428689007211bc2858f2f03fe38f40a7801d0606093c68d8257005a0c84252831905ea0bcc455887f1c7e0e9424c8d031a3a357461081eb123e37f41cd80dd0bae3cdc30f42578002376c344803908de142c79781ff1c7a053c0178fb90a16376c79785e500021a2401c846f03fe38f40a78d1b1f32093c7d682290d521144119c7cb067d08a62f28455213227ea0ffc46f0a460ef41dc8d4107f6196c74940fd81fa294a01cc50b20c20004127803883cb43248ff8f5e8357126c73f40978bca142c1de8a23255a30bc73885c705c2053431c8601105a3354274809713f5030607291b08147258c58a409d803a1e7c6b8808d219228845d48b4f1fbe31da000c0010146) (ReplayFast.packedGroup 6 0x18f40ff898309fe1cc42f38e0712520aac4b482a5006e3b1c89f89930a12266c6c08ead23aa35a422784570c0a3a2c8fb41ff8c8a16b400a82611c4607fc49488dd055600044b4899318fa43f44c541ff84c200040858703132507c627a8001124d029e32285ad002a405a04bc0a70c7a337c2e9821d0b5a007c04b81158e620a5c2d840978b5a007c31e84ff09ea248c0008096814f16b42fb863d19be087400f82611251025e4938cdf12a100d6053897b065e08ac053897b006a25f404b8979019f0a640f84097819e015c04b803512fa029c4bd85db0a7a167408a866d0556157c49087651d4e481c6b882b125ca25d208ac0570b3a14f401a897d0d0a033c20384f30596025c2e585d512e24634863820912ea146420a83a8819f0b2c02b8097006a25f434280a712f6252c0ff82a90bae25e429e859d11ae172a04bc03512fa0b2c2ab80a712f6015c10a8299050d00d62ab80a712f61974067803500ae08541098d9901ae272c04b90b6819f169c02b40359c46015c01a894b0f1a35c43c787670c8a0b2c053897b1d4e0834158855f180e19b44b88eb30bee0fe41044035855200d2053c1150b5a1a141ae85ef019e179c1df82470c7e173c2f889791ca6475430c84b512c210f47f18921240e498473d8975014e26744b943bf86ba17c48c28978819f0d742f781150d0a1f641df82470bc6033a1dfc037077d033e845861b0be200dc4bc90851c1e0a043288543019d0d7601b896107aa179c1ae82470a7e045434283df055624840858dd7240e25cc4b8897508ba146471443df87aa0454342840709e60d7401b89610bce091c2e7863f17e21e7c3388201054e0b4c09a892118f6481c4ba43d5806e0d7412383bf8c7e015c4b0894b0b5a007c490820919be15b21aec11500ae0d744a5803712c201a41d4c29912b50d7601b91851d02045435d85e30d0a37bc02b8d43041209c60da8048845700dc4b04115822a16b44be801500ae388c3c787a70ece381c12387e92462173c29f83031296351c08584908397173c65c4115924225f4322803712c20aac2d6801504c2091c2e788dc815b134c6b2405784560efc0568945075224fc2fb83370f221e3c02b8513039618fc3e484f50df6433c2e78931022a250a115c0ad128a072c1d4893f0c7e24e42ea84ff03f61e3c19b8521126624d42958d6a815b08ac49c84ff015908ae3428dd700ad02b614d893500ae072c1d4893f0c7e24e405685d503f625043d8829903e224cc32682b321ba3c1c815890d04ce145c2f7893d0c3a0d7482f8fc4815b0ea449f89390396367c5ac828880af0ea449f863f123602b4496805704560a6414d893303e224d44a18be50b9e4bc2115c057015a24b40e583a9127e251406e80d91fca175c2e789312532250a02bc0ad125a24ec0e583a9127e25041ea894501ba191c2cc83371fca1e3436e85cd0bae35c449c89311b96015c3448dd904f608ac49e4057875224fc06e83370f321c3c3cb875f03963f942eb891b126a015c5f28cd3239a3acc16b851b04e10f564a08b59051200dc14c83a9127e166c056893b061a24b40e58ca122c2175c4a18287126102b61ea828907be00dc02bc3a9127e169432e8e230f2e1d7c3ca87270f1e1c443b380ad17ca015c78183bf12710f7e93a894487ab0f544a2829b053224d4499891b075224fc31f84d1127217541598fc687ab0f540e583a9127e037406c8fe50baa397c49c43d58996246c28386a71d6a24e20e5c3a9127e072c49d83d5128a042c48d80dd05560a5c49a41cb83960f7c1f18b5912890f8e1d489b9127d0f7e23c866f0cda0ea449f83d5128a0f7c3918e231e6a1e3a1efc3d5128a0ea449f85f7066e000463e893c87ab2d640e5c3d5006e24d4155891b0396042c49d82a912620a241d4893f0b3625048c685e7240e4a6449c893d1b3a250a1eac3a9127e0a2401b89350556246c0e5810b12760c3415489310cde0a646cc82eb1286411c22e893c839700dc49a82a912620aac48d8289075224fc4a285a501a6388c49e878f0e82072c085893a8753460c1818b510a8625042a289430be20f541d483df096a007449d84810e7e0a6414d8d71126640ac49a43dfa13e0ea21ead27507510efe000893c875309844a241b983720ea21dcc5450db50ed64a681ee876312dc2808d7d06123f320ffc5fd03fd01a6326806880430d9401043a78f0e2f3a180c46b06010e7e28183d4851b1764146439d898a414a1cdc54f18d10e5627b91ac82ff10fc0bf4389810e0fb21bdc47106f50d3e1558d268697131c6d143458a06316a002c5e500090cfe6078b62864b12fc7b7432189763b7c1878ee8863b150c914428985120c743428dd7067e0a2418e8299146e193401b8a451402091c1908a550baa0c941a292070bce289c15491811b090d1619f824714aa17541a28a5f063a00dc52282890532280451b8a590d42435c52e8e53096a27bc52b83d90fcd0d1618e868505120a6451b864d006e291450083210bb61ce4903851114b2295c4869149055204d47718a26864b0c94144433f851220ac56e4321851219040858a5685130a2451b829906390a2601b8a45135a069418e864d05660cfc52b8653099a119c19089dd20e23f1c28b87090c560a22190c0370642277219fc037148a26b40d285010c82277497883218a32)) (q (ReplayFast.packedGroup 6 0x844185824f187a0ac419a851702f20882185c211057f0004019423b8a764692108c23b03820cdc10882bf12aa0c2c3d98ac886170cdc3cb875f0382397c55984c905b306a478142bf83820cdc3cc870f01862a0456b914f133508ee0e0833704221e4431e823b15ae2e2c1548d108477070419b878f01b208ec08580c300b62afa11dcd35249a2afc04a8ac88443007c01942118f321c3c3c786e915a229ec5d5826b0552457c0e485d718c107be3228ec483830a5c14c808d04c22d1c06181c1052e2a920e0c3370f1e1d34108851903822d0415f81ee84230cd415881c1066e1e3c3a681ef854604d414b8b410012355c59c41d98cb623c20e0c29701b2002459c837100022cba0d9c08d15ae034c5d540c383660374061821d1f0a00cc3c3810d020a06ec0008cfc8367042c06141aba3e23352061c5f7052e17dc0d582a91b7617dc0d582a901b2155c0618a491f0e1ecc0008a4a818706cc2fb81ab01b219943c787670552030c2eb821d03923e2c293853b234a070442b8c7d13c1070600f8d15167231f45a041b38bee036400e85d70cba06cc5e58f8c836717dc06c801d0bae19943c7876703560aa40d981c90d32357c293853b0c6246940e08b1f18fa2c720e0c78f003a175c7bd830b16762cd42ef83da83670a247bd8a488357036400e85d71fc9022628985df250a104c05080888187054c06e85d70186072415680d91fca054c019800106b1030e0a980dd01b20ab42eb85010185025e04b8e30833341dc098c2011de503a607787a306760e140da40c1858206ca02fc39d0cfe31c202ec05f00ba0a22049c009053901ce01b803d8f0e042c039832d0636397c2bc803d0bc2369a01ec10b0996397c0048467007a342c05a8e0d0182024c14e86531dc9024e0048da51f42024c7f340c1801201cc196831b104a3dcc582403d8012042c039832d0636397c78483b3104a083c0a6823b05b200f2049c10b00e6132c0048467072210040828db50ca63adc14e407380e6194c752407380120a7413d8fab0cee3c3c9698e5f0cea00246d284cb0d66090c070840307420d5404980730af1024e12180c11a1501ce01685e10aa60844039404fa45e00ba01ecb051dba4842004c10b0012132c32d8467007a123c912831b00461f142fc8e5f0442196c2338f850bce03a201ec009099608842fc865b08ce19dc284848d1e1e3e147848c830aaa006c17d837b026206646d6900c8013179c0868f0f0cb6119c0f78009038215e2004c1ef1e1e15e400481ab0cb63e140f7839308ce153c792804f07d239d4120823d09121024085923e801306ac32d829505623e140f7803d07263c3c11082990bf2119c2578c85096a122428b81d90af2153c79282410126445400441ef9f0a06ac01e839304420a642fc865b0a9a0bec1bd8c85096a122428b8397052a0ac40ec8093021600261df81b5074a338c6528cc7196a07bc668804900110e5e7c2854d005a094a1c9cf0f0cb6119c24584af250e0bbc21b82a588ce3e14418886f004506ae787865b08ce04840d5804705e600bc7928e05054106ae0858f0f0242196c23382911c0a23c415085090d6606ac7928f9b0af108867c285eb1e1e33ea074c55500321042044c0890a5101ce2e292db0b9100f601e80e900e500ae52981a51375008e09681210cb60e4c011801700520a942398e45148203e40158579017a391c6e6920f04410e4e32d8473024204b452080f90056005c011802909960e4c1cc80bd1c8e0a8c16387fb05160e5a1eaca531f8e26ea1dfc5fb0753320438c439781f20a8c0118397241e3b8c7518dad224e3dac3f243979b9216440008f74825b00ac1cb8105192d04a63ab812902590e5e23983a922d60e5a1d4c2990d6d0e7e923801e86bb0e6c12242e985d22e72197c53d0b3a118a174c4bb13310a961ab91fb0c9212ba142c7d7054509ce90b8f77047904b65e8812d18dd08ae76f8631073d03fe23780fe842b068c883420d898a12ec5af41e18486078411d42098baa07ec3d087070cf60b5c8488534838f071c48e81a51291071e0d481a3137d06760ce896482db19dc0b640978552175c374927123a501560a181bb0bbe0a8402a85c4812b175404a40138026173c2d68015012e000413081c6812f025c00941ff802617442e785ad002a197400f81ff13061f743d38273041225fc71189810a320e320ffc5ad003e004c2e7801500020a140e3c9930a32388c7248791022b16bc87040978ba2173c13089828027004c04b80a78216007204bc0a71c0e07fc2d687670c8a005404b80131cf214fc2ae8115038e0c3c2138980838f004c0538e0703fe109c0858988822b16b40ff80a70c7a1cc47038645002a025c0098e791c461e4463e90e1075a042c4bf4013812e179c2d6801503fe388c3c68d71014e1d9c40e853f0aba00ec2fb8e071e0218f40198057052e071c78781b5022a1cc489f80011de6080474882e903e214643d986ad1be6119415882a3203a3c840bb8cef041a0aac16687c1002631b2106c96b190625920f8c9270556259a08ac50103e1025e05385ad03fe17dc04b863d003e1a2c08a41ff814e025c0ff826112a508266158da10d12314443941ff83fe09844c182090b5a00541308e230f22083415e8992841b179c674868901a508262d6801504c2388c3c68d71014e) (ReplayFast.packedGroup 6 0xe406d82cb18360cdc3c7874d010200047e788f681a7036c06982611205034e06d80390596306c069877d0f220cda069c0db00720b2c60d81590686196431e807d010201fc0d9918511960cdc2e8878f0b6e1d3429d86311af623bc2c088db186e140c40a87310552034c42d41b381b600e41658c1b02b20d0c8c281b30f1e0cda0d9c07d01021d3400081b282b3020403f85b88073036c01c815d02b20054110822f205221da0acc1590072036c108815d0072036c117824b06864b7441e422f80720cdc06d42218072056406d8211866e148201cc1590f1e1e343c88d7102ba084401c81bf01b500e606d86451cc2232c3448e070c7a00e448185db254633a414688152592216a01cc0db1cc2232c344863d010201fc2d685d10b6a17bc8ea885b0072479440a4215810201ec2ea8ef884231e3c3a680db00fa020414b852103673f3c47741798d121eaa0b9c3371d3e3c020acc0db02ba22642fb80c3109605643ff80db00fa020419b878f0e9a3f3c0bc415d84c2036a0acc0db02b2098444c415982a6036c03e807b01ba0cdc3c786cb0fa614040d1815881b701f4040807b036605cc06d82570442212c15687d3042206d428081a302ba1b3c36486d30efe373c33882931f9e2f0c5df889f112a0ef49164211844206cc108888f01b6212c2e985d70bb2227c44c83b9111108460d98221042208545ac8880842b08840d9825701b6212c156807d00f61f4c282815f0d9a1afc10a8826844308bc06d82570f9a0684110884920e21c1c3658e9c845f095c117830b03421f1a185c2571d3a1b44386822f0442208c8388256845f095c155807d00f601fc135831b061608bc335815d0da21c34718431b834a095a185c6eb0e1638c212bc1b302e61ffc06d87f900f601fc3fb826b04421ff4159830b0cd6095a185c17303661ffc06d87f90616202c32087f704d60aa486e85d30bae206c29b8814861706cc0b987ff04220a6418d87fd0a120c2c408431b842205cc34281b30ffe1fdc06d87f904d601ec03f82990ffa0acc7588256857b2c041e341c180fa020474780091015036e06d8173036607043ff881106161ff4110c2990421070606d8173036601f404081c1055622547e787510efe0884719889e844306cc040807f1e0216e411088988383140406d81b300fa020403d81c1112a3f3c3aa86d302ba068c3e941c181b6084403e80811d3a069436486d11b9e1c347e78299057a0b4206dc21103821a1406d817301ad0bfe31f8d1e851b084c2f08ee31d4e13841588f530b8d08868c2834283830a34110821102e6070440d88d11d3a1b4c3b187eb16b20e7445e41c182e6020403f81c10ba2173c40488cb1d3a1b3c18e877f0b720d0a0e0c46f0422194c040807f038216dc29d863a838305cc0e08211010201ec3c187810da61cdc74e8b591012201422183ea851b088410881730366020403d807f0ffe227c44485d10a0e194c2378b590c76220429d84431a910886108850b22cd08460d988a502e6207c74e86c91b9e088410888fc844305cc40f81b3114a3a74367877f0da61404155808100fe000446a82ff120a178c14689170ba20882146c8d50d9e1cd40b9881f01023bbc2a2886720360a3217fc173103e06cc4528e9d000223543688501055618fc2ea87a482e705cc18d886705fe21f403c832d11fa0cd60a38efd020e0404107888b009e42ec6bc432d82e606cc45287f100fa02047e785190e9a1d6c08592cf11d10c6e0b981b3114a01f4040831b11fa21143f8826b1f9e3b4c8bc431b836605cc45282a900f601fc42287f104d645fc38386e9045e176400088d485ff06cc0b988a5108a0acc17f88fd0636219c8c0851e863705cc0d988a505660bfc47e828305d505ce0d9817286170acc17fc07d01023f3c71091ca857b0acc43a417385320bfc0a1813f057a05cc00f8079010201ec03f8107044a194c0e6830b18960864421430b820e050c0dd8f9b00a60d1c10c8b0100aa315a17fc173003e01e415382190202041c02981bb14d50af60b9801f05322a5a149c08100fe174c110c5b70c4e19c20b9d18d02e608841858c34844308840b98293057a0bfc1e682fd0caa2c04151830b82d6495215ec43517890a4e5fe83ca8443143492a417382e64952108c07d01023f3a0d9c29b0fe206cc14d88fd09ea01f4040807b006e3f3c3aa86d3042223a401e810b10ce207c15681a302b908460d9829b11fa01f40408fcf0e9e1d0c7a141b3853606ca0e0c50109fe20220d9c1b3103e143495181c083df177477e41c18366207c34491e48367398446a81b310ce07044228501010201ec2f38ec71ee628bc4748905061e0a4c3998761011603d448b92990685070673088d50ba2175448b8eef120906ce0d985d91cc223520d9c2ad0a0201f403d81b311d2190433886d302bd06ce01b850100fa01ec28487f10346057436986710c7e498c482417981a62252022c04505320232022c04504c205e2022c0450066098432281b3133600245cf866300022eaa0d9c0450366000471941b38c8a06cc4d08009174a198c0008bb08367036413080450382173c004906d1b8a15548d281ef125628243738a10808b0fe4130821d0cba0a5c02281b300121ecc5cf404581b20cdc3c78791008a00241088b850f662df2108c0951732366415e8ba482f3)))) (q (q (q (ReplayFast.packedGroup 6 0x36e8988b4481ab2b140618b96810329941878a6e80ff074c14191bb04fd01ee28691f4801b003403d899f00fe03540408f29006d03560e8801e810325bc03f895900f6267c00680011332146402b892f075238c4386875f239a364c25a843d244e2d8c19381b880ff01ec4cf800d000226647408f290f2600dc4c88b630752226a03dc00d0002266428c81b30c7e01fc03d895902ba4a6449789a50b9e0c4c4b78fc705563ef4158879f12be0a8c6e78135001245d44c8407b80fe00340d9800100ae087403d896f006e440c34490fd212a374a03dc5d70c7e01ec154867080ff06cc02b808d00fe25bc0408959013b0aa4197408180fe25bc046864b0c7e003400089990a3206cc2f2815d125e0aac04089a50b9e1b92040cea704260ac416992a880ff015c046859d001a00044cc8519036600dc881829708a224bc4af81d303ca269403e89591fce084c2ff8279074d01f6156832e801b015c4c3807f132200344cf807d12b2027406d8081125e0234156859d0db9027603e8959001a267c4c3807f1322140c02b896f00f60aa417f4081801a267c02b807d12b2072403f8991130e1fcc01b80db125e0ab414b886501aa269203ec081001a267c3f9807d1b32027203ec07f1322261c006899f0a0624bc06b89a5011625bc155807c81a7167407a8f35193e1d9204ec11d013a25bc1c582c114510206006899f130e01fc4c889cb00ae00d42d484b7202a4ba411d8998801b261c03f8991001a3a0449780bd006a00dc1d8896e801b261c03f89910a06190402b89590bb202044cc80d3125e48b400682ad0f4a1b4409282a7026a057a092c2ad0bb2080483b8fb103ee07a429b8d371891034e00f810103de1e9a040c07f1322261c80a80bd12f901fe4c380570fe6042c497850700fe266404082b105420a8c09a80d321f204944ac922d001a17641568e8d011a3cb40e0862917821d2c0e983a9052e257a0e0c64b0f3e217c3798dcf134a17bc12f412590c6083c6a640d380e6267c08580d3125d020603f8999038204943d892e5011a01cc10f8080824b01fc0e0899f130e042c4978507147604920e0c999021607043dc870f1fea24bc4b783a905560b420e0d2e503f501fe085892f130e1fcc28482030bde01fc0e0899f0bc63b1c4b783a905560b44386875f1d1a498c04680350be241144d289c9067d01fe284810d0fe60ac4151814f040a0ac41508987021624bc2838057133e08844b782ab05fe01ec4ac821300fd080e284810d021624bc10182b10546053c1088221042a25ba110c5091ee64a8c04042158fe60aac159807f12be06ec8d2421185620a8c0a78509021a1fcc102c5e310063b1c4b782b3234a257a101c10b125e07044cf85e31d8e25bc1d482ab0f3a3c7c0fdce8d01190706085892f130e155c31f85d50382034e4ac80d301010706085892f23ea3f1c4b741b3814e31fa0bfc7b51d7d04761658e81133e05744c389a5013a0ac4080811c813b26940858991054230f41008999013a403c748411d8216264418785d500ae05fc04680f50be204720bfc1070fe620fc08387f3053a05ce0e2824482bb440c4b782cb02b30fe414e4137a0e61e6c3ad8eba824b01cc4ac40db8aae02040aa8057130e26442ed868919d226644d8845d011a167429e834481a7015c0e489870c7e141c15688bb12de176c3448be113620cbc046408192b201fc156801f125d01fe01c8057130e13fc4cf89a50a7e173c31f87ed0dfa1e7c3b587350efe373c03e899100fe25640e481250f5225f4181831109961acc0858999013a43e4497800d1b120b847e783eb08ca080c102813702fd01fe4cf89a5130e01f44c8807380e6024a03ec4ff0b9e18fc3d287470dfa1dac0fd870700ae11e41878865247607240fb8959011625bc6c782d705620ea43978395187a0ba203dc1c90bae0aa4135870f0dda3184167407985b606d201cc0db00f21e3c19b80db00720b2c60d407980f200e416580db0cba0cdc14e407981a600e416580db0cba01ec03c829d021600cc12c8001043242da03cc0d3042601ec01c82cb01b6197403c8ea71dc6043465d829d1b3204141479197039901ee069807900fe01ec0ac88c3075e05643a6807d01023f3c46c415980fe01ec040807d0e9a3a3c06980db02b200cc77f88c482b3034c0ac82131b323bca0acc0d300f20eba03dc15d0dd200e403d815902e6214c7b1883282e705643a686e9007201f4040807b1d1e05cc7b1882f000220da0b9c08100fa1d347478851000221620acc74d00fa020446d88cb1d1e0004477407f81b600e431e807f02b2140c0b9826110b60aa45fa4173810201f43a681591d1e0f4406980db04c200cc77f88ee82b3036c13088da80ff0f443c68d710e221ba401c80db00f601fc2ea821502b20374438902b0bde05cc42982a904620724419417381a600e416585e104263a9c77f82bc82b3036c06c8711042a17543a680d300f205640b98fe50a0e202c5e48147054e0864029417381a600e415482ab10a63bfc405415981b617543c880d3007218f446c91d105520aac4298d990381034e069815902e6234406d8039002a030c430837103662394332878f0d963a74085881a82e7034c06d8039059605cc60d415981a6036c01c82cb183605cc0ac41b381b600e41658c1b09720024472415980fa) (ReplayFast.packedGroup 6 0x38ea058c83b204613c2057c42d032502b634485eb1461021628a925480ff199c616400380fe2cf400182610109000e0578519166a145c03f8b3d112202c40568003167601fc59e8b3913d6416a058c3dd0066089c286814107ea1caa057c07f167a000c59c8a490b42392443c8fd3242502b61308b3680ff1a140018b39149201fc59b80ad03922a7c2f3829915ca074c4b280af0a322cd4863920708de2d643298b290672277c0da86f5034e068c65540af80062ce4524807f166e02b414c8ae503a6072454f859d03ca0a1c59d407f9492000c59c85e305322b944b2807f16b22c72056c003167202b42ce8a48815b000c59c80ad016214f4336855f0eca1dbc3718771015e2cec2fb8b3d0d0a1ce45728a4903a6193c64781fc816302b40578b3b00062ce429e801d0b96175c1438a9e815f173c31f801d103a1d8437d8003037a2ce2056c003167214f40568b3b0b9e0a6470f8b3c815b02b414c8b3c815b000c59c853d0aae191c2cc8085066e301c3c78b290ece1584181800b08a236fc6908b3513be14648138964810b2cdc54f85d700062ce44738a488007292400186851ca6033c25a8b3b12ca021458e8065230a2cdc29f85a90e522ca42f28dd713be06d40d18be324ce03ac311408596b2000e0019185166d000e59e80030bee0cdc3c68d710f2a030c54f85e71492169c44885ef0c0617f47098fdb16760ac459a91d724fe1caa001cb3d1b7617dc00588910006021421e8451193a00cc59a81070202314a042cb3d0c3a38642fb800b1492169c3228d1506b62cec87783a280e301c430d4075839200d4546803715c6192c2ce82a105463a9c1008af50be228143be87830ed21c3c2bd81e90d7a1a14203816b13a100e601c8186804b00e43554017807202ba005c00b0512005c14c8dfb004a179c03a810b0f4e134c5b183a51d1202147968d67047a184451c4075802e179c0128dfb00160a2401b802704a600248364027806a06d44768048804b005c2f38f0f001646141238dfb053200d41448037004a06d44768049081a0a440ee8579192e134c5b180ac804b005c2f38f0f1bf6002c1448107020220c401281dd00060e6c08b860d0c2612840b88bd2804b005c2f38f0f106a041c43f401780160a2401b82991bf6009432c8017022e1ae4707801f196601d402440178532005c012800b230a091c3c386590cea37ec01a803705220a2c0ee91050546009c2a585fd0c5a313431d84e7067e16340298d2501de01d4056c5590251009600b86730532002c1448fdd006e1e1c6fd81171c1e32cc024807502161f6c2698b63074a3a2200bc65b006e002c1448dfb015a045c70782810f0e0a6410380ed009202c400b9185003e009200bc0b100160a246fd80ad022e00dc70787870502081c0788299008a3eb471d8be70bc6271400b80c3048d02c60058289015a37ec08b80371c1e1e1c140820701da012414c80350a6e1ae439c8247008a13cc05880c3256902c6593809d156d02b601b91051fba02b40ef8ffc815b44147a88fdc810b0a64004800b006a0a2401b84d316c630b4744928b05220a2c69c812917e603b40db818f0cf602b200bc5f11569002e042800b002e0602042c2990016005c01b84d3021600240da8dfb076a01d61d482610049002e02380750016005c14c80850162042c32d81ac8163005c00580750532021432d8fb3090a01d4621811b05e618ec876800104ed021607b80470f4e1adc087811b090a0cc4697865b095210b486f852501620c8a013c2f30af2322a012c3a90037071c0618dea8017006c32c80250216041c179800a804b1e1c023801b230a0a947d9401b8036122c00d829909a5006e00b801b0f0e0a3c6708025008e224a00dcfdd02f5005e00b80270036154c04282190861006e01382ef00363fec2a2810502a1009e1778027016e006c07c90fe816f021421c878705de000c05b8c9b1f0a070c0858ef2816f00a400c823322e1021600c82ef06c24444233800a804f0bbc32d802701720d840e28009003603ec87588c8804f0bbc01380c9058e41440a4820f0035009e01382a70542179c0428240804f0bbc107812d00371e1c023802e802f005c016802700360bec43f4017816e1e1c14c801701720d8464184d2802f02ec01b8787194e10e405b80170532134c00491468177196c05b849f09260a54077836101963e9a05bc0171bf6062a00bc42b1cea005c05b80e901de02ec0ef91ab094616141328459018e47c415180011e4103be24f92890b0646aa05dc017085602ec3c380cc817739d405b80e90176048c8d581dd0b0616242c58245094203ac14c8037020e06d4648833f024103a63c38037002e03a4842814b21cd03a601b80b7085639d40758299001203bc7c18ffb25121284251846d005e46ac78b81df020e03a45b18121a24a03641d48cc307062f7a077ce750856160c8d581230e5502de21580170f0e329a00bc0b11cea0a6432d80ef0052005c2398121070e161423980f1016a02dc058810501f23354648905909a61bfc77240ef82ba02c473a80ef005e22c40e2906d02bf0fcc00f40ef81de02d405b80b11cea0a6401b810719061eec66a803309a60ea45b1886b1985057605a80b11cea196c0ee85830b12162c1458245234a4a2418a81071f960a8a092c8e3154104760d181a512cd)) (q (ReplayFast.packedGroup 6 0x167414c8ae702fe0a1c5a1412994960aac4d940e98cba03a2056c12b04c204a41558085015a2d12094c261025104ae13080e90253021450a4081810203a615682ab15aa0a6c5504081938e2854154829b13c101860328728807316b42fb8645002a19843c78f110b9e1e346b88e070e8200e4019810b020e020408086910f0e44fc022883108b6018456281c51085018626084fd08f900e62d68645002a19843c78e0700720c6400f40398b5a02ec22883d101d217dc32280150cc21e3c3b3881d052e3c4401d87990e1e1e5c3af86c11c0e0d8c40789b313c206d485b81a9098e08040998a051d22108466c81f500c217d42248fd100720b52074c5ad0bee191400a86610f1e0a5c78883030f2e1b043c68d711c0e02ec0a98033025213cc2878fe5023a0aac0018dbb227e03a46cd812f1682145c22d81110cb2389a094c5e508a216b4639840900de36cc1d1405b80b63632090ca9d19e2175c55d411b8aa600a410c92f91ba2413208cc5e7054e32ec11e824104fa05a411280011a15032e2d5800a818f002c01b80c714a502e690b90f0807300e439d40ab819202e409540759b02030c9024035897600d2013c00b004d00d628c8136804f00dc06580750232276c05b8247004e14040588e53019e41f425a8b25006a000c2e789ed0e5e2c7c0d380011635009e08c80ab0d0e0a2495e8077004d046603a80cb11064af4058865101ef046c72940cb81ee00d40d482b300ea048416881190e0e02c4042907d2596032a090c035035203dc32682b3059619bc15481210d0e007c0858a97155a2abc25d89f882430a241658121257a251c01341218cde00d40d480f70c9a0acc16580b100ea19440558e53240e12d42b18519115a03ec08dc83506f103de08c80b1010a091c31f811b151a0a2407b8e950069046e0588085048e18fc03a8e53096a1a1408c80ab00ee03dc01a81a902361cc42ca87072149046e14480b10d0a0b2c15589d101f6101c0b8804881bf0adc15a841901be009208cc0750162046404280cf048e173c57a411980ea04640588085019e105a08cc075230a19b405882470b9e1a1406784a7218e2da4484803480eb01d40588af3016e091c01b8b230232048408d85d516aa143c92a411b80ea2bcc05b8247006e2c8c08c82b30c7e046a090c2b30c7e01d455985d702373f1c0904119803a01d4579803716460acc05b82470c7e193414480f1156604647e389f305d600d45b381a9041a27e208cc0750b9e0a1c5b940f18c7e175c4de4075806e04a4058800b02321dcc0428247051216740788ebf00ea27441558ae281e30464383800b0252046c57a89f5164a41c40d0803480eb02c4042824702321ec4144859d0ee6002c07885f11ef23afc78f82b100e90466703800b0252046c08c80ab01620214123853d025a19b40a085f10b6647641008254828327d41558b24825b02c404282470c7e1a140058129023604640788731094e173c57a89f5164a431c5b48035034223ea094c00b015602c4903814115de146405880ab240e0504577812d0be20214123853d025219b43258701075a46345754141825a17c4058811905120214123859d0156481c0e986d701ca079413d8519163d04b6058811902360a2404282470b3a14f405592070d0a2da48c692d716ae2d84190803482530a24094811b15ea17c42a0811901e202ac0588085240e091c577859d1f1e0eb44c68aea825300dc055811b016204a459280350352481c20a851916d104a6144811b01e202c42f8810b010a463412384a7259634ec219411b823200dc08d41238a36009208dc00b050d04660588085006a02c414480f1048e046404e800b151a0acc342859d01ca2ad429e863f0156046c2df8aab0d36270473d9207155a0c84557411b81621a140058a8d056602ac6c589c1034241c43828d71060e2db208cc037016e091c29e8a9b01e202ac058828900fa16744ed920702161a146eb8b1f006a000c1908b1a81ef1a145fb801c81e313cc0558f0d016102ae0588677010a459c2ed824701ee0a6414480f10156046c5758b5704ea2d52055c28901620a6407b8085048e18fc01b85cd01e2046459180ab15e50466078828901620a640428247006e046404e8ae281e30a24058829901ee179c2ed85cd151a2acc55a80f102fd046e2f386770162459c04285030a0e046c09181191c6a2ab208cc2890162021412385db006e225c08c8b24824703dc5af8121821627ca08dc0b105322bb408589d082330a24058829901ee0214123803715c609d459140fb85324af207bc0b10bce176c01b801f05324af43288e530bce176c33b916705320d7c77883c906f218e42a783fb18ca3c842748497119d03c633b80b10b3a317c123409f8132027c7538ca71dc64bbc0a181ba817700dc05d40ef85460a842cf813f035503b6056829c81d7002c14e40e99fee14ca065c01d0e61031e165829c8177002c60d4041810a09ac034804113b20ac40d282a31c6204d438387050d9631ec70e911300022bf205bc0850163002c4e5408585360a640588085023202c40429185211614dc73540b1a13e178c34286790bc61a1430d8623099e34c421785e301620ff429b8350816345647d64085990e1a1405685eb080e2d4431c85450a861e1c14c8add0ade06540238c23054602c4580808507fa) (ReplayFast.packedGroup 6 0x22c19b878d1ae21e3c7038059227e011400887870016041c1ad883506b901660408011003e029c040808b066e1e3c04b863d003a14dc06a80590186433439881210016025c04580110bb6030c59f8787066e1e6438784510a5a159c1a382b10491016629b8acf011600442ed84b90f0e03641b88abb01120ac404d866d20c6002c1818058811300442ed878701160cdc3c7874105420a8c8f883d3028604fc66a8089060611ec22d865b0c7607342e080a11ea9026e04b8aa10116036432281251d650206008810b01020fe400840818136022c0088081175a02b408f8bc48103022c19b878f01b202044d88b87012a2e6a040c08b01b20cdc3c78767010201145c392bb173502b67538bac8137098404540978022440c028808b8022026c5ce8155011601dc04b8baf14fe2b540e48b890baa18fc5a2845f222e325204dc077175e29fc0458ad50392025c5c485d50c7e140c04d8b4508be325204dc077175e025c5c4830f14fe022c56a81c90baa0a5c04d8077175e025c5c4850308f21db43a382e91151022e03b8baf002236645da8097014e04e45ce8b89015a022c14e40ad802236645da8077175e025c5c480a7173a0c3c09c810714fe175447f80d3011a20d40b9409b81ea026c04640a78216004204dc09700ee2ebc78284b1176901de0088e811d56004202cc059013601da04bc011012e2ebc05680b715aa440c5a28a7f0bae18fc00680a71d2902de88183f904c502b6008801f2206056204bd2c71b5d01de65382a10546085c09f80cc80b3112c1e040399bae0042012c30d004d00460088b5900b1004602c803b002200e45d78a7f0c7e00945a2910b00ee2e242ea86fd0ed6025c01e8b9d061e03d404681e301162ed204bc01100ee2e2401d8baf0c7e29fc50a8ad50392066203bc011221600945a2803b175e18fc53f8059007201dc56a85d703921bf43758131045a099c0bc40778022442c0128b4514fe285401d8baf00b200e42f680770b9e0a5c5da8b0f049609ec228808d1a8a17bc219800d0ee6068c36581cf02b501de10e83d10022442c01d8baf142a016401c803d173a003431f86710da61bec35f81a30976056c7ac8c45026604bc0b0818508c21b1c35286c5027900960088a7f004a2b54135803b175e175c165863f142a00e488580da804b0b2c0088a7f00762ebc31f88f9142a01641b1803900ee16740469299176a14fc2e7809705620adc15a82a1040200340d0910b01b63af413685ef0cf617cc10480250a69025e008803b175e285453f80770b3a023494c8bb50b9e18fc7e3407780220034008803b175e18fc50a8039034201dc38482d105623a9c5da85cf22161bea03bc059007a00443a18a1503420b2c01d8baf00721c5c5ce85e705d206d42408ca50c7e156c0b3867080b3002c4e59275006e002c013803b012e01645078b09167e264c5cb81a100ca12fc099907f20e1016602c803924ea262404b8077090e009c01b89671bea265c005895d056603c4143895080b349d404b8037004e019402c89e10d2e000c18684bf023a1d2202cc02724ea025c032800b00b227544e98aff03420c3425f874880b306a401384c5004e49d404b806500720acc02c4097806e002c013803b136629e45258a6f1cc628f402b81a1061a12fc764907080ef00dc0058027007600e42d48a0f16122cfc4c98b970566068425f806500b34274168403b817a02da008c0111c6601dc01d80c3069100ee03b80dd066e1e6438787970ebe002c1b1878f052e036401c8fe5219e17544e38a2d10aa2a844a886bd034209a41368e2f098e409c15b81231d81004603b80dd066e1e64387878f1c0e1d9c0058363052e0364322803900223bcc100805902ae20740e58e9100760f5c2108c9908f241b202ccad3142629f404b8b42802301dc06e83370f1a35c43c78e070f320a5c06c803900b201140088a131686179c16981a51e5a02b4717405980ee037419b8799052e036401c812b00b2284c0d285e71c5e0b4c158820f01d1016603b80dd00161e1c01c81cb003a0f9c0e284cb00b104ae01c8b4321e6072a074c07701ba0a8c00587871c023c8420680c9006600bc1e7845100860caa03bc26100ee2eb400a8a791c461e3c31e8a0f11d600e405d836324a62e0c66f8acf08a21e643878313167e06944c981b505ae38bc66c902704d209b415b8122815b0ac40ec407784c200e45078a7900ee067c59f8b0901b20cdc3cc89930e1e1af40d0826b1c5e3f4c56740778bb629e43228039052e1a24763824b161213cc5d585a125ba074c7f2878f0f1a1b2c3a086f7025204844fb8d81172e26ac23e81350c6640d41514039807202b407482ab167e0ab4567807706822eba094c2130d6900e601c807701d20aac5a282ad17de2b5201cc0dd01d20aac1568297154207c40408039168503a603b80ad141e285406e80e9052e2782074c2a9138e01dc50a80ad141e02045098039124d0206109811880ef02b432e829b025203a4040812b13c2283c2f38e53036a07c40d484cf004e01dc178412b85320a6c155865d01d202041738b43053602b41558b3f01d204a472984cd03e2000c26780270b520c92074c0e9053628441558b4081d30a6c09480ad0cde19b407489e1141e02742ce89c7053227540bf8287142503a614d8129015a19b415580e9167e))) (q (q (ReplayFast.packedGroup 6 0x8c087401b837e17dc06180cf0036007427f84f50a02001c02d81030212196c646405b8136270a00dc5570bee016c00d8075857e001a00dc01b066e1e5c3af8f0300ea130c0138e5f0065016e069805b000e17dc3c380cf066e0364061855701aa213428c9003071a0ac4077894e81ab034c02d80070bee1e1c06783370f2e1d7c3c7874101b2131c06a88f5193a400c21e86930562167c00140d5898e0b6202dc5f701b2016c2ab824f187a23d445f884c81a717dc06c805b1fc9033e2fb83370f321c3c3c68d710f1e03642ab80c300b618f40679055003e006c4e68957154e0b44813867b1fb63f9400380012095033e00f801d015b00cc04dce5f0175025609a8143053e1fbc747405b8bee0cdc3c780d900b6026c42b85b1012a13046c6878f0e821a4c053409b8f0e17dc0838101013600bc43f8551003d026e6b1828b02bd016e05d8e5f0216016a04bc18d0eba1c6a047c4b90a65022e6f48f42801f023c007808a811f02b4045c00d01162d2c4838037011e0e2c08580970d6a082c514408f801a023c50d400f8136003a056c00101a5022e056808b143502b600680cf02a6023e007800713da01cc5d1400f950a003456d80ad011e003c04b8e5f21fa002c4d48b4a811f2b6c50d8b8f011e48b497380ad000e13ec156800d03464a7408981b4815b286c56d82ad001a241c06780ad00022d2c7058b8f0d12068c04b808f17c2043408285db1772058436786c90efe35c489f88b10119034e04d8a1b001a068c54280cf16960a5c13d86b51d6e485c68580e101c62f5a067c0cf05662c54158865b08de026c50d80ad05420a8c0058f25026a0c1471f84cb18b1033e04d8e0b059639f450d82ab05a21c1c36580ad1f8e036c71f85171ab6003409a9122815b00047c080d725cd028619a82ea81373d5c5a5808b81a6033c056890701420354085809b011638fc00e82d10f421c1c3828f810e9a35c400080810d02001c1d58eb881ab028406780ad003e03545c792e709fe022c06dc2d10f42189438240d58142033c0568cf9062e001c887808b05a21c1c382874d1ae21a0c34085ef0c5e413c91984d681373bfc771809f000e04d472e809b1bc1034e0678b150142022c20a40cf933e042c5d180a10cde02b40d492cf06961d6c2b187410c5e11f2056c2b1054604d461e8007133e06a40858ba306961ef204dc7070e0a1d346b88df0812f025c50d80ad013502e67308006815b2e8c4f680a78002001a04bc34b174613f471f8adb014e007c0508096814f440c04dd2e7171e2e8c27e8e3f15b6026c50d808f055a04ea04dc0a125ce0d2c5d184fd1c7e2b6c053809b1435029e15691288143145c766800e81372e3c00f85db06962e8c27e8e3f15b6025c14b8689162a33a4003818311463b8415882c28123117427e8090812f2d2c0d48fd105521d6c39887630e1e19b45a581a905a23f4c56d8e311509022e0d4899e811334540054077802a3922034cd57000501960d4800c80c30db41d0802680bf397c00540598c7221fa022c50b000d00e622380068023161c05c4007808a0214008805f000e0164013803908862caa01cc0450d0a00e2008c05f000e2cfc02286851496259c0538059004e01942d4805f000e0044001830d097e0e3c39287670e8243143f48f331cde2d0a02fc03700b32d640224007808a2d64008810b000e01dc5cb864100c22c2453c805f159e0acc02c8045003a26f42e980cf1759017e013800700ee29e416580450022029c5cb92551bf6144c6a88993170606a403284430612304c3c58bd880b301140428061000e0b2c022801113262c24159868500be179c04581a900d20b5402c826717da39ec8158b970f6e12ec5ad862280d3017c003806116120b2c3828d71205601645f6405f808a001c5d58a7900c22c2434281d30596004456790cd00d24a6c5f687090e1e1ce437c8dd709e636e4090862b0ce1001e0228299000e011400880890596098c58692bd12ba28f42ab8685231a495496b8af9228a2bfc0d484bb061e017c58586511fae025c9528748812f0114689876d16b21d7c82280268113001c022863f00c228f454982a90bae072464a84f322ce4512030c2990089017e187859d0be23d84100816d054d001e0038011008a1a14930806114ca0b2c41c80fb00ae194c5ac802700be03dc53d4061800e0044030804501121a1404b809b25ae2e6a04dc04500c2022404b800703a60a0c2b889970bce0044139855716b2009c92a8d51128e0c340328bf8812f001c14180110596098a030c01105960a0c003826300c1022e279925480c301143298061008a1a140088669096a13344ca8b9916b2375c01380971709018600380450022394c25a808b00c2133492a89971736144c5c38b59004e025e2d4875880c314fc0228e53096a001c00884cd24aa144c5ac80270b52025c4c4806116f1025e7b280268117022c02240898b3a0392003c08909e6011434280070021022e72984cd003902260228685056600445ac8027011203c42d489510216131456287591bae2aea044c057035228b431f842280b3098c00840458116025c60d801100b2022c19b87990e1e1e5c3af80d9012e0984022866d0cd6173c2e88b3f11d6002c08581ff1b020d8c5cb92cf1dd6037c76040818bce029411f85130f0e213c09f88a0808b) (ReplayFast.packedGroup 6 0x141c0d2806f004e00ce0078017016e16ac019800504d6088a050c00f1cbe007c05080b8814f397c050c0a1002e02dc7de800101c101be00b80b70552003c67984430c7e031400282b3019602a2007c0ef000e003c037800101bd028600580a880df029c00785cd002e02dc05080b9034a02b48c2803300de3f7413840ad801e03bc003800101f5029e00b829c801f02b43208017014e03a407b86710da602dc05c8fc70562003a053c0a1011603bc00380ad0c82005c05b801d187a0ac44de8032814303bc0038017014e0282077c0ad002e02dc26a80e1001a03bc44292ce823f27b4006400f8172005c05b82a3026a0d3c0064005800a003a032c00500c9031e00280c680830014020400d800a0032015c0050055047600283d4814700140514115800a0ea207ec00501f90236002808c822700147e44103800a1c7207dc0051f0103de0028e2c81e3001438f40ef800a4a0a074c0051861039e00290b881c7001497340e1800a400206fc00522750376002910a81b7001487240d9800a2e0206bc005158503560028b9481a7001459940cf800a26ea061c005140502ee00289ce8173001451040b7800a2d3a056c005175102a60028b18814f001448c409f800a2ba204dc005160d02460028acc811f0014554408b800a2b82041c00510d102060028a9880f700144f44077800a29b203ac005146901ce0028a5280d700144ec4059800a29da01ac0051419006e6e78d7111a6379a00bc00500d6001c01b800d006a2e5427c82971632006c10e82cb12262464800807314420b740858f8117524a0c02c808b11460abc15d82b9087e111400b4073800a01ac003801b13da01cc5d44035800a01ac003801b1cbe00745d4803513da2882035c01b00d601d40008eb70152039c75640758036010c75b406b80f6006a02cc0050c82001c800809080670014545401b852e00145458037003e28847288ae1001a006c5d485ab001e041403e8d550119006e002801f1442068c24e8e5115c219044f6800700022e5489d9078802b0014262800c802705140034005802614dc00a84531836004c2ed8015020e0014009801501760cdc3c7874d0066016400d821907fd01660098005002a02ec19b878f0e9a00cc00d82190f0e00e62a8805280370cdc3cc870f0f1e1d340028013052e005400d82a7054204d40a181470562001c46385ef0b8e33ac1d581091d1e2b1c8af800280671e1c77f8213013e3b8c00390e720a2397409a81430e5617fc97685c703120eac88e8ed8802b00cc00a8013000a02ec72f8f291b020cdc3cb875f01b200e44c58a07204e4adc02c4039800a02ec72f8f291b02007419b87970ebe036401c8deb011e3c0c02c401584c202ec00a801b000a00cc72f806b0b422c445cf819f0f6602e2035c0051c461e5c3af80bb0066397c6c0807500ee01ac5034077a56e029a03ac0bb1cbe0014035898a80a3177c2968567068d00560098d150175004e130801300a202b2009c01300a201d400a8005003a01dc5ff8fe480ef005400e80051fca09743d980071cc200ca03ac013150e412c035c0010f66001a01cce610071004e002801300d62e84004807480d70144002801314321ecc00384b9002a388c3cb875f0f1e1b2c03a8001052e2e345a482ab034a3d3c45b8e2f07c20ac428e82a2802701ac00a8077000e1464813801280ef014415f4075802a388c3c68d711032306c03a800108a2001c4538fe680eb0144019406b802a388c3ca877700a2006c002881700d6206460d89d71d7e285c8ea86050db228a2035c0151c461e346b8879100a201ac8338001000e04547ed406b80a20054002806b1fca438c0008cc080d7005471187970ebe1914002806b10f201dc2f780750012281a03ac2b1000a12e4712834d059a278a035c51900e9014600f85e700d6014460d8ec70a1a001c00a80811c45014600f806b066e1e1c02880810142001a040c791000a1464870838d02162e841d68b7a80d7440c0008c1b000e0cdc040879107c9006e130801b0066020c04d806b000d026e0418ed10f2e1d7c3c78741000a1a4c538815501362932041c0050d19006e00d8ed10106006c0028ed10f2e1d7c526801b000a0004003809b85b224fa00dc005098612e400d802681071e3c3a08005000243f400392e114e1016628b92b1000d006e72f8a70800b001408580dd000a002400d40058bee006c00280331cca0a5c0508005052e0cdc3cb875f000e026c04180591b963c0a041c3370f2e1d7c23f8f0280b3006c002803301b20a5c2f38107000e026c041826700de040473283370f321c3c3c787410ece08ac00182d5056201640248163054501667ee883103ba0162041c5e700de090c0b7816901062f5a04dc3370f1e1d043b3879101b2001431e809b0baa08ac8e88003059a400a04dc3370f1e1d0423f86931182000a041c28b054501be70c806f0485016e30a8412800b016c2fb80d9066e1e3c3b387e9060602ec703801b08a204641008a051d2217bc1d58fc30009016e2fb801b07f2016c2fb80bb1cbe00040038083066e1e5c3af87b32572263a041c7b31415016e05d845100b6020c00d85f701360edc05b8e5f0cb608a472685c10ee902de13e82f48137006c05d845100b617b4204840b013608d408c409b8cea1eaa02dc0bb003617dc1948e5f016e)) (q (ReplayFast.packedGroup 6 0x7240e980bb020615f46c9802102c100b6000802d019d00e693a800d24ea042c0008005011a14f431f8e5f007a038c33885cb0da6167463c802d822605f2014c4cb00123332011c2ad019d00260658299052e0014004810b053203c431f84670012196c005810b021a041414c80011cbe038c3cf8d710ef21e1c4db81cd011a44fc00740198d7e04ba008c0991d560042009c51903a9004608380190022026400f8787013a004c0338029005a154c017401980a2026400f8787053a04047ee81bb07e60ffa008c099003e1e1c00c808d0022014c05884510acd006604c8787003e3a1c62682190776014a008ccf900aa0044009805101321e1c00f8023000a175c31f8019005200b497c821910da0d1c09a83ab012a00e43a782a90ec23e2c039405580a2375c67c80990f0e007c08480650c1e015429c881300521aba032c1091a021abc1c4853080a3026414b89cb0f0e007c2ed92a302d6028201cc4f71b0d00be017821919d6172421a87e28047022404c80392206035c0118083003e027402881350141014604c80392206035c0288091003e14dc002830f00ca146490190828113026401c80892206035a044c099003e022429b800481130264032851900a2024400e830f24064652032c0990072007c05692a280a3055401cc099003e00e429b80050ce6004c28c808f00a2035c0858011061e0034901919b259d014614e805f053a00e433980130132007c053805105624b94044808c80a300e4339801100ca10f404c8083003e14dc00280130a320a8c02881351bfa009484140a7807219cc00880990026146404787b70ebe04c202ad1010a721f441c4805525f1019604c80390ce6004c28c808f014e020478387b70ebe01946c940a7813200e433980130a3213d4047801f001600340d48d930eb61d340858d150022480c0468d571daa20a201cc0390bde026400f8dd7014e027473d80110026146406b85370bfa0014046830f0c9619f403a8f0b0f6100e604e8ddf0071029e04c853701c500e604e80131cf6004422e8099003e020c05383ab0b8e170c10c8038814f480c3df409d81321592008c0990122004c02c801f0a6e004400e8005011a146404e8f8b00061d9414b80a71ae20ac478940118132007c7438219189a1e1c029862d05ee0042053c0990d12060a009c0b90f0e02b433c8099003e029c00980d501ee037421d8eca814f47c41534013815a026400f80a725f202dc81787df005e0a9c00980b3033603742e091570ee902de05680b701ee063c72540b78132007c05b80ad014e4be406281070fbe00bc58282a7016617047c140c5a2da033205bc1af0361029e05b80c501b9026604c80b9025902660968135002a026405380d30a32042c06c8137a2ea1d343ad8131a59e0032053c0a700de003a053c0a7000a005c29f81310ea21dfc46f82e082630eb47e7412d802e0a8a07bc0b9015a001a052c0f904dd026693080a50d0a005c04c87871d4e0e7c080810705463abc09f8cd48023313474385db0aea004434f40a9811a03dc0634041810a03c40408041013d028634480a101520a12013c365004d04ae1b7802682530dac013412586ea009a091c37d004d018e031802682430ddc01341198702009a07dc373004d03de2d1802681df16a401340ed86d2009a075c383004d03a61b3802681c30dfc01340df89aa1492003c4ed000d0376277800681b70ef400340d58786001a068c14d000d03161e28006817f053c00340b9828e001a05bc475000d02ce23b8006815b143400340ab8a12001a054c0bf0155029e3c382dc81431a2452740998bce08fa04bc5510601024e27c84dc8117034c061808b026a0c12045c2a305620262043c1c900ed000606e800101b501be00b8ea680b700dc08a4033817606940474031876a009a011c443004d005e08c8031042602cc70c80150562021c10782350046005c14f89150066003c08a829d00163ca40028e3f0b9e012408e40338bce143c02d831f066631aa011c0150126083c04385e70066001474080ed0ade002c01187c2806700741098015001e0a7c10082b10c7e173c03780970066026416f808b08ba001a04cc0d31f8e030a04bc2130062003c2e78015056218fc037811d0166386400b811524f5022e18785cf1e6a48ec16f87b10eca116c31786810ef2145c3218e9080df00c470c801504fa083c12d808701620a7402982c7194e0a3c1a982f3134d00c600a803101d500ce0018fc7006900c610980311d02001400782b100de00cc046406f802e0a7c018809704b6021c045806e812f179c04c84571ffe05d2045c0c90c062b2a037c087194e1b643bd40318426003c14f825b010e080415885e700de022c002809708ae12542278ca700621b6404640318c9600c204bc61d040217bc06885170c4619d404b84ed09d60bf48f440978a32001a045c5e7230a15bc70d840122ba342a037cf290002001c228800f000a18742f7851901a100ce2f8864b1fe2080408c4017802a109400a8017031a179c01982c9235e059411f40339e72179c1628fa3012d005e0da8015806e0054094800e802b475400a85ad04f61a242f3862304f6179c2278238802b3d2c0f3400f802e003c049801f01720054053800e802b01bc00f80b9011603540198015004d01be00f80b9002e02dc04580a101aa) (q (ReplayFast.packedGroup 6 0x23cc697878b05922f6460681a903b5004e000801501f604ac01b800f0006042c00581971bf6015c0028653182630941798012802b00dc00780030216002c0cb8dfb00ae00140088c108027199c6eb91ce80230004085918d00260002002c0050002005407080ed183a199c008401580023084074807f0023375c04283d8800b000418180eb0232048c0948d591aba322433381271bae1e2c00240038002000c085800f0ca600546e08c8b002e00440f58d03025233fa008c001002e194c001810b1b82322c0088dfb001e00dc0058c21182e03a4013807f1852375c697861502d63a4a00bc015000637ec00781ed03e62fac07680010ca637ec0858dc119162fa200ac0010ca6000c6fd810b001e00dc00592bd002a005c5fd80ed1b82322c5fc4017801e00dc00592bd03f2048467340158002300c68e8129024a345c69186671bae004e0428338802337ec0058037257a045a003c4ab095e33bc0034003800200dc00592bd1bf6002432981b50092005400181a90339003e000803700164af46fd80090ca6003c00b803b0022006402480130352000a008c0010022124c944865305f21e1c01b800b00a620d479282a116020d8200cc00100224a24333865305f2002401b800b20da00647d2854b0afe186c30e85e50bce23cc10d8a828033000401b8be5001241b4329803b1916005c00884972512199c25a800f05f237ec0058197257a1e1c12a8251003615548a180190afe087411a827d080e10f43c28d2f1f5205dc1e8801d009a2f8c65a8cd719c630fc02e80631e81007600e802102662f64361872d0ec63b02010c04b00ba03ac0318cab199230e4662824d1f5d006e00080370016095412880112512199c14385db0b7a01c200cc555228615fc11b8618802f00040089289001e194c17c80091bf600dc00592bd0f0e015c08b804904aa070c029819d002b0214009cc8b1bd603bc0128cf7182d004684f8000801f00dc00591af02c606d2006c639090639ca003c0ff1d2500060008006800b2f8c663812919a1000600a80010012005c15180d1017e45340028043007e011c2f38243053a1cac0058357089e0e8a002c099021d0006000801300be0042000c01300220264000800d000a01bc00785cf025a04d400d863f0f3e373c03480190026005c00882a104020264000800d000a01bc00785cf025a04d400d8bf10c7e1a8c33d81150f41006e0058e5f003601ec08f800280370aac01a8519026d004e00b82a1040204b409a800d000a01bc007853f0132006c00982ab01860b843c0875322e6008200dc017054208040968135001a0014037800f0036001431f85cf0132022a00dc5cf0125004e06982e10f021d4c8b980090005004695e812d026a0044006800500de003c2e780990026006c01185190012000c22e91750ea21d4c3bf87b7227e02343a28f8d00b61362011c2ab05664524010c0090069006e03582ab013d004e00680050c7e04b409a8099000201bc00785cf00261174004800314ea026a00cc035060a000a008c0170546026405280b5019204d42f7800d000a01bc0078017013200040a4826f0322181c14e9051235608043c48a0508b61e043a98f30801b1e1c00b829d0546002c07c8872800f004401480071a2a02c2003c0290a6e02340148009000a008400380f1004600b414b92a3008a1174006802f0175003600082ad1f1601ac3b285190035001e002808d0002001c067832f0175001e01480090042046c4558e3f000a0234000802b0122192c017808f0066003416887070e0a1b2c6b88ee725ca1a0409a804501b6145c003400d80120ac415982a3010204d432d829502b60034901811100321b32015c0010072175c00087a500fa1b44015811d1daa056a01cc5d72546011400686fb00fa1d0c7a18058805f4a8c08f80448043023401e80050a7a0004010802d00724ba40174039801a12ec016402181c6001429e8e3f0dfa1dac0108038807b038c04680051c7e00042ce8c7900b201d4011807702261e94176830f0da20584297872e807301641978090805f035c15680c2805b00d41568090805302c4014802f0f0e00b48c280e7001238fc32b80f106b6164c1af87450c72153c30285bb07f6319406682b100f2308c08a806d009203f2017d105257900b601480f10012023401680bd011a003c00580c7015200bc2e9808101ca023a017c00b01e200b400785f102fe0102016c00f000238fc07386fd05ca1e7a014c00f0f0e002401b8297017a001471f80e7005e023432585f1005200b42f8853f000200e415882a10402217450280230efa16743b080208073000478f87ad0f62008c3b3859d004100be01b8689017a0024778835b005a41b487f8c0101e6308c060803f092a1882016c1d7008a41b487f8c01014900a602c809b01223dc421940219dbe157c04380d6801300240109275139500862d5802924ea397c01e80e3000a0024046810b0042008c2ce802d001e06f40bf80a2805b49d4085803d004203c408292a30156176c3c384cb1cbe00240868547037600bc1aa8097095633bc06f4023804601d2010d27502160004002808d0c7e397c01e80e3001200e405186710df61e9436987610ed21d7c01080f5021600f472f9275005a0032010d2750996042c000864b007a397c23384790606123c00680ab005a) (ReplayFast.packedGroup 3 0x116b20014001800f006e002c6fd81b517ca00c402380010ca6065c0038009001a308c55140058006003c01b800b0216065c6fd8057000a004400b8013002a1e2c19e812105c5005e8c68000802b000401b800f0016065c6fd865300260184333801508e212cc6778e930172037c21d80af0c39005600a8107001600dc13187870202014c027839f027e058c0b48edd03c1005601b800b257a1e1c00f83f300a5004e0008653021639da008c037001e000c085800b032e37ec02b80050026004460b4013800200dc00780030216002c0cb8dfb00ae001495e801501f6004c0088bf9182a2f342bb86671bae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31549 : (runProg 6 (evenMask 217) (s31549,get4 s31549 0) p31549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h82 h84 h90 h93 h94 h107 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s31549 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5008,Z1023,Z1023⟩,⟨Z1963,Z6815,Z1963,Z1963⟩,(R u120 Z2855 120)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4423,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5178 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2162 u10 10),(R Z7270 u116 116),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4675,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1706,Z5467,Z1706,Z1706⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7547 u82 82),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3610⟩,⟨⟨(R u7 Z719 7),(R Z4851 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1833,Z5715,Z1833,Z1833⟩,Z2652,Z3808⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4130 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z5052,Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R Z6867 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 (R Z2929 u116 116) 120)⟩,⟨⟨Z291,Z4461,Z291,Z291⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5239,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2226 107),(R Z7406 u82 82),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3355⟩,⟨⟨(R u107 Z535 107),(R Z4739 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1744,Z5592,Z1744,Z1744⟩,⟨(R u107 Z2438 107),Z7627,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3649⟩,⟨⟨Z770,(R Z4894 u76 76),Z770,Z770⟩,⟨Z1866,Z5775,Z1866,Z1866⟩,Z2675,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4171 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5097 u84 84),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u48 Z2035 48),(R Z6946 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z327 71),Z4514,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u93 Z1581 93),Z5264,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2258,Z7463,Z2258,Z2258⟩,Z3437⟩,⟨⟨Z629,(R (R Z4763 u76 76) u84 84),Z629,Z629⟩,⟨Z1763,Z5627,Z1763,Z1763⟩,⟨(R u57 Z2518 57),Z7798,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3708⟩,⟨⟨(R u65 Z853 65),Z4925,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1909,Z6049,Z1909,Z1909⟩,Z2764,(R Z3973 u76 76)⟩⟩,⟨⟨⟨Z158,Z4239,Z158,Z158⟩,⟨(R u71 Z1174 71),(R Z5136 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),Z7024,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z361 71),Z4573,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 Z1650 92),Z5308,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2330,(R Z7486 u116 116),Z2330,Z2330⟩,Z3512⟩,⟨⟨(R Z678 u10 10),(R Z4826 u76 76),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1814,Z5668,Z1814,Z1814⟩,⟨Z2584,(R Z7838 u116 116),Z2584,Z2584⟩,Z3763⟩,⟨⟨(R Z964 u84 84),Z4983,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1940,Z6790,Z1940,Z1940⟩,(R u126 Z2807 126),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4079,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1050,Z5016,Z1050,Z1050⟩,⟨Z1971,Z6835,Z1971,Z1971⟩,(R Z2877 u127 127)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4427,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5185 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u74 Z2175 74),(R Z7276 u116 116),(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u74 Z484 74),Z4695,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1723,Z5482,Z1723,Z1723⟩,⟨(R u126 Z2380 126),(R (R Z7564 u82 82) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3616⟩,⟨⟨(R u71 Z733 71),(R Z4860 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1837,Z5730,Z1837,Z1837⟩,Z2658,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5062 u84 84),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z6876 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2936 57)⟩,⟨⟨Z295,Z4474,Z295,Z295⟩,⟨(R u62 Z1515 62),Z5245,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2236 107),Z7414,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3375⟩,⟨⟨Z553,(R Z4745 u76 76),Z553,Z553⟩,⟨Z1751,Z5598,Z1751,Z1751⟩,⟨(R u48 Z2458 48),Z7639,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3658⟩,⟨⟨(R u48 Z777 48),(R Z4906 u84 84),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1870 u116 116),Z5784,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2682,Z3878⟩⟩,⟨⟨⟨Z88,Z4195,Z88,Z88⟩,⟨(R u7 Z1145 7),(R Z5117 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),(R Z6969 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z331 71),Z4530,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1604 u127 127),Z5272,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2262,Z7467,Z2262,Z2262⟩,Z3451⟩,⟨⟨(R u93 Z637 93),(R Z4771 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1787 u43 43),Z5639,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2542 121),Z7804,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨Z877,Z4931,Z877,Z877⟩,⟨Z1920,(R Z6750 u82 82),Z1920,Z1920⟩,(R Z2770 u125 125),(R (R Z3980 u76 76) u84 84)⟩⟩,⟨⟨⟨Z163,Z4248,Z163,Z163⟩,⟨Z1187,(R Z5143 u84 84),Z1187,Z1187⟩,⟨(R u121 Z2115 121),Z7195,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u71 Z366 71),Z4583,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1666 1),Z5441,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),(R Z7496 u82 82),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3528⟩,⟨⟨(R u74 Z683 74),(R Z4832 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1821,Z5683,Z1821,Z1821⟩,(R (R (R Z2608 u82 82) u116 116) u122 122),Z3778⟩,⟨⟨Z971,Z4989,Z971,Z971⟩,⟨Z1946,(R Z6798 u82 82),Z1946,Z1946⟩,(R u126 Z2815 126),(R Z4034 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4091,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1056,Z5031,Z1056,Z1056⟩,⟨Z1975,Z6856,Z1975,Z1975⟩,(R u120 Z2913 120)⟩,⟨⟨Z268,Z4432,Z268,Z268⟩,⟨(R u92 Z1375 92),Z5212,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u107 Z2216 107),Z7302,(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3323⟩,⟨⟨Z493,Z4704,Z493,Z493⟩,⟨Z1731,Z5494,Z1731,Z1731⟩,⟨(R u126 Z2393 126),Z7605,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3620⟩,⟨⟨(R u71 Z742 71),(R Z4866 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1845,Z5743,Z1845,Z1845⟩,(R Z2662 u116 116),Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4150 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1101,(R Z5068 u84 84),Z1101,Z1101⟩,⟨(R u71 Z2016 71),(R Z6883 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z318 71),Z4490,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1553,Z5252,Z1553,Z1553⟩,⟨(R u107 Z2240 107),Z7419,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3386⟩,⟨⟨(R Z571 u28 28),(R (R Z4751 u76 76) u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1755,Z5604,Z1755,Z1755⟩,⟨(R (R u48 Z2475 48) u64 64),Z7707,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3672⟩,⟨⟨Z798,(R Z4911 u84 84),Z798,Z798⟩,⟨Z1894,Z5828,Z1894,Z1894⟩,(R Z2740 u61 61),Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4211,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5123 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2068 120),Z6988,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z337 7),Z4539,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5287,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2282,(R Z7472 u116 116),Z2282,Z2282⟩,Z3456⟩,⟨⟨Z647,(R Z4776 u76 76),Z647,Z647⟩,⟨(R Z1791 u43 43),Z5653,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2550 121),(R Z7813 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3738⟩,⟨⟨Z917,Z4954,Z917,Z917⟩,⟨Z1924,(R Z6762 u116 116),Z1924,Z1924⟩,(R u62 Z2780 62),(R Z3998 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4331,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1205 u56 56),(R Z5151 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7211 u82 82),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4630,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1692 65),Z5448,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2347 u125 125),(R Z7500 u82 82),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨(R u74 Z691 74),(R Z4838 u76 76),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1825,Z5696,Z1825,Z1825⟩,Z2613,Z3784⟩,⟨⟨Z977,Z4996,Z977,Z977⟩,⟨Z1951,(R Z6803 u82 82),Z1951,Z1951⟩,(R u63 Z2836 63),(R Z4043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4103,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1067 93),Z5043,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1986 7),Z6862,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 (R Z2925 u116 116) 120)⟩,⟨⟨Z287,Z4447,Z287,Z287⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5220,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u107 Z2221 107),(R Z7381 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3341⟩,⟨⟨(R Z515 u43 43),Z4716,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1739,Z5504,Z1739,Z1739⟩,⟨(R u63 (R u48 Z2404 48) 63),Z7614,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3642⟩,⟨⟨(R u71 Z749 71),(R Z4881 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1855,Z5763,Z1855,Z1855⟩,Z2668,Z3864⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4160 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,(R Z5091 u84 84),Z1112,Z1112⟩,⟨(R u71 Z2022 71),Z6938,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z322 71),Z4495,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u63 Z1571 63),Z5258,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u48 Z2254 48),Z7440,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3425⟩,⟨⟨(R Z620 u29 29),(R (R Z4757 u76 76) u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1759,Z5612,Z1759,Z1759⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z7728 u116 116),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3679⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4917 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1902,Z5858,Z1902,Z1902⟩,(R Z2745 u61 61),Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4223,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5130 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u112 112),Z7012,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z341 7),Z4559,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1637 92),Z5299,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2318 u61 61),(R Z7481 u116 116),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3489⟩,⟨⟨(R Z674 u10 10),(R Z4782 u76 76),(R Z674 u10 10),(R Z674 u10 10)⟩,⟨Z1797,Z5661,Z1797,Z1797⟩,⟨Z2576,(R Z7825 u116 116),Z2576,Z2576⟩,Z3758⟩,⟨⟨Z941,Z4964,Z941,Z941⟩,⟨Z1930,Z6785,Z1930,Z1930⟩,(R u62 Z2792 62),(R Z4004 u76 76)⟩⟩,⟨⟨⟨Z194,Z4351,Z194,Z194⟩,⟨Z1222,(R Z5166 u84 84),Z1222,Z1222⟩,⟨Z2136,(R Z7225 u116 116),Z2136,Z2136⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4641,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u65 Z1700 65),Z5456,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),(R (R Z7520 u82 82) u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3575⟩,⟨⟨(R u7 Z707 7),(R Z4844 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1829,Z5709,Z1829,Z1829⟩,Z2632,Z3801⟩,⟨⟨Z986,Z5002,Z986,Z986⟩,⟨Z1957,Z6810,Z1957,Z1957⟩,(R u63 Z2843 63),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4074,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1027,Z5010,Z1027,Z1027⟩,⟨Z1965,(R Z6816 u116 116),Z1965,Z1965⟩,(R u120 Z2857 120)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4424,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1341,(R Z5179 u84 84),Z1341,Z1341⟩,⟨(R u74 Z2166 74),Z7273,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u74 Z473 74),Z4679,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R u62 Z2365 62),(R (R Z7550 u82 82) u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3613⟩,⟨⟨(R u7 Z722 7),(R Z4853 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,Z5726,Z1834,Z1834⟩,Z2655,Z3809⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4131 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1081,(R Z5058 u84 84),Z1081,Z1081⟩,⟨(R u7 Z1995 7),Z6868,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 (R Z2930 u116 116) 120)⟩,⟨⟨Z292,Z4462,Z292,Z292⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5241,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2230 107),(R Z7407 u82 82),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3357⟩,⟨⟨(R u107 Z538 107),(R Z4740 u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1746,Z5593,Z1746,Z1746⟩,⟨(R u107 Z2440 107),(R Z7628 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3651⟩,⟨⟨(R u48 Z771 48),(R Z4896 u76 76),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R Z1867 u116 116),Z5777,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2676,Z3875⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4182 u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1128 u82 82) u94 94),(R Z5100 u84 84),(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u48 Z2041 48),(R Z6955 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3018⟩,⟨⟨(R u71 Z328 71),Z4515,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1582 93),Z5266,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u48 Z2259 48),Z7464,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3439⟩,⟨⟨(R u93 Z631 93),(R (R Z4764 u76 76) u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1764,Z5628,Z1764,Z1764⟩,⟨(R u121 Z2535 121),Z7799,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3710⟩,⟨⟨(R u65 Z856 65),Z4926,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1911,Z6325,Z1911,Z1911⟩,(R Z2766 u125 125),(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z159,Z4240,Z159,Z159⟩,⟨(R u71 Z1175 71),(R Z5138 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),(R Z7025 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4574,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1651 92),Z5431,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2334,(R Z7488 u116 116),Z2334,Z2334⟩,Z3515⟩,⟨⟨(R u74 Z679 74),(R Z4827 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1818,Z5670,Z1818,Z1818⟩,⟨Z2585,(R Z7844 u116 116),Z2585,Z2585⟩,Z3764⟩,⟨⟨(R Z966 u84 84),Z4985,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1942,(R Z6791 u116 116),Z1942,Z1942⟩,(R u126 (R u120 Z2809 120) 126),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4083,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1051 93),Z5017,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1972,(R Z6837 u116 116),Z1972,Z1972⟩,(R u120 Z2907 120)⟩,⟨⟨Z247,Z4429,Z247,Z247⟩,⟨(R u92 Z1372 92),(R Z5188 u84 84),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u74 Z2177 74),(R Z7285 u116 116),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3318⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4701,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1724,Z5483,Z1724,Z1724⟩,⟨(R u126 Z2382 126),(R (R Z7566 u82 82) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3617⟩,⟨⟨(R u71 Z736 71),(R Z4862 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1838,Z5738,Z1838,Z1838⟩,Z2659,Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4144 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z5063 u84 84),Z1093,Z1093⟩,⟨(R u71 Z2010 71),Z6878,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2937 57)⟩,⟨⟨Z296,Z4482,Z296,Z296⟩,⟨(R u62 Z1516 62),Z5247,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 Z2237 107),Z7415,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3382⟩,⟨⟨Z555,(R Z4746 u76 76),Z555,Z555⟩,⟨Z1752,Z5600,Z1752,Z1752⟩,⟨(R u48 Z2461 48),(R Z7641 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3663⟩,⟨⟨(R u48 Z778 48),(R Z4908 u84 84),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1871,Z5823,Z1871,Z1871⟩,Z2686,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4203,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5119 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,Z6976,Z2057,Z2057⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z332 71),Z4531,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1606,Z5273,Z1606,Z1606⟩,⟨(R u107 Z2270 107),Z7469,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3452⟩,⟨⟨Z638,(R Z4772 u76 76),Z638,Z638⟩,⟨Z1788,Z5641,Z1788,Z1788⟩,⟨(R u121 Z2544 121),Z7808,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3733⟩,⟨⟨Z880,Z4932,Z880,Z880⟩,⟨Z1921,Z6753,Z1921,Z1921⟩,(R Z2771 u125 125),(R Z3982 u76 76)⟩⟩,⟨⟨⟨Z164,Z4318,Z164,Z164⟩,⟨Z1193,(R Z5144 u84 84),Z1193,Z1193⟩,⟨(R u121 Z2117 121),Z7198,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z367 71),Z4625,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u1 Z1668 1),Z5443,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2344 u125 125),(R Z7497 u82 82),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3531⟩,⟨⟨(R u74 Z685 74),(R Z4833 u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1822,Z5685,Z1822,Z1822⟩,(R (R (R Z2610 u82 82) u116 116) u122 122),Z3780⟩,⟨⟨Z973,Z4991,Z973,Z973⟩,⟨Z1948,(R Z6799 u82 82),Z1948,Z1948⟩,(R u126 Z2816 126),(R Z4035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4097,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1058 93),Z5032,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1976,Z6858,Z1976,Z1976⟩,(R u120 Z2914 120)⟩,⟨⟨Z269,Z4438,Z269,Z269⟩,⟨(R u92 Z1376 92),Z5214,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u107 Z2217 107),Z7370,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3326⟩,⟨⟨Z496,Z4713,Z496,Z496⟩,⟨Z1732,Z5495,Z1732,Z1732⟩,⟨(R u126 Z2394 126),Z7607,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3632⟩,⟨⟨(R u71 Z745 71),(R Z4877 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1846,Z5745,Z1846,Z1846⟩,(R Z2663 u116 116),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4151 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1102,(R Z5069 u84 84),Z1102,Z1102⟩,⟨(R u71 Z2018 71),Z6913,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z319 71),Z4491,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u63 Z1560 63),Z5253,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u107 Z2241 107),Z7420,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3388⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4753 u76 76) u84 84),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1756,Z5606,Z1756,Z1756⟩,⟨(R (R u48 Z2477 48) u64 64),Z7708,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3674⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z4913 u84 84),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1897,Z5830,Z1897,Z1897⟩,(R Z2741 u61 61),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4215,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5125 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,(R Z6990 u116 116),Z2069,Z2069⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z338 7),Z4546,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1630 u64 64),Z5288,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7474,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3458⟩,⟨⟨Z652,(R Z4778 u76 76),Z652,Z652⟩,⟨Z1792,Z5657,Z1792,Z1792⟩,⟨(R u121 Z2551 121),Z7816,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3739⟩,⟨⟨Z926,Z4956,Z926,Z926⟩,⟨Z1925,(R Z6779 u82 82),Z1925,Z1925⟩,(R u62 Z2781 62),(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4338,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1210,(R Z5152 u84 84),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7212 u82 82),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3201 126)⟩,⟨⟨Z386,Z4631,Z386,Z386⟩,⟨(R u65 Z1694 65),Z5449,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2348,(R Z7508 u82 82),Z2348,Z2348⟩,Z3547⟩,⟨⟨(R u74 Z696 74),(R Z4839 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1826,Z5698,Z1826,Z1826⟩,Z2619,Z3786⟩,⟨⟨Z980,Z4997,Z980,Z980⟩,⟨Z1952,(R (R Z6804 u82 82) u116 116),Z1952,Z1952⟩,(R u63 Z2839 63),(R Z4044 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4107,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,Z5045,Z1072,Z1072⟩,⟨(R u7 Z1987 7),Z6864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 (R Z2926 u116 116) 120)⟩,⟨⟨Z288,Z4450,Z288,Z288⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5235,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u107 Z2222 107),(R Z7393 u116 116),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3351⟩,⟨⟨(R Z518 u43 43),(R (R Z4733 u76 76) u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1740,Z5587,Z1740,Z1740⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7615,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3644⟩,⟨⟨(R u71 Z751 71),(R Z4889 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1857,Z5764,Z1857,Z1857⟩,Z2669,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4166 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1123 u82 82) u94 94),(R Z5092 u84 84),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u71 Z2023 71),Z6941,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z324 71),Z4498,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u63 Z1572 63),Z5260,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u48 Z2255 48),(R Z7442 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3427⟩,⟨⟨Z621,(R (R Z4758 u76 76) u84 84),Z621,Z621⟩,⟨Z1760,Z5613,Z1760,Z1760⟩,⟨Z2507,Z7769,Z2507,Z2507⟩,Z3689⟩,⟨⟨(R u1 Z814 1),(R Z4919 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z5864,Z1903,Z1903⟩,Z2755,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z141,Z4231,Z141,Z141⟩,⟨(R u71 Z1169 71),(R Z5132 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z7014 u116 116),Z2083,Z2083⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z342 7),Z4567,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1638 92),Z5301,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2319 u61 61),Z7483,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3498⟩,⟨⟨(R Z675 u10 10),(R Z4801 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨(R u107 Z1799 107),Z5664,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2579,Z7827,Z2579,Z2579⟩,Z3759⟩,⟨⟨Z942,Z4979,Z942,Z942⟩,⟨Z1931,Z6786,Z1931,Z1931⟩,(R u126 (R u120 Z2800 120) 126),(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),(R Z5167 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2157,Z7244,Z2157,Z2157⟩,(R u63 Z3231 63)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4642,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u65 Z1701 65),Z5458,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),(R Z7541 u82 82),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3601⟩,⟨⟨(R u7 Z710 7),(R Z4845 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1830,Z5711,Z1830,Z1830⟩,Z2635,Z3803⟩,⟨⟨Z989,Z5004,Z989,Z989⟩,⟨Z1960,Z6811,Z1960,Z1960⟩,(R Z2848 u56 56),Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4075,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1030,Z5013,Z1030,Z1030⟩,⟨Z1968,Z6817,Z1968,Z1968⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4425,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1358,(R Z5181 u84 84),Z1358,Z1358⟩,⟨(R u74 Z2171 74),Z7274,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4687,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1718,Z5469,Z1718,Z1718⟩,⟨(R u62 Z2367 62),(R (R Z7559 u82 82) u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3614⟩,⟨⟨(R u7 Z723 7),(R Z4855 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1835,Z5727,Z1835,Z1835⟩,Z2656,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4138 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z5060 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1996 7),Z6874,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2933 57)⟩,⟨⟨Z293,Z4463,Z293,Z293⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5242,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u107 Z2232 107),(R (R Z7409 u82 82) u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3372⟩,⟨⟨(R Z540 u76 76),(R Z4741 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1749,Z5594,Z1749,Z1749⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7630 u116 116),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3653⟩,⟨⟨(R u48 Z774 48),(R Z4899 u76 76),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1868 u116 116),Z5779,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2680,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4183 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5115 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2045 48),(R (R Z6957 u82 82) u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z329 71),Z4523,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1590 93),Z5269,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u48 Z2260 48),Z7465,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3441⟩,⟨⟨Z632,(R (R Z4766 u76 76) u84 84),Z632,Z632⟩,⟨Z1765,Z5630,Z1765,Z1765⟩,⟨(R u121 Z2538 121),Z7800,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3712⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z4927,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1914,(R Z6621 u116 116),Z1914,Z1914⟩,(R Z2767 u125 125),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨Z161,Z4246,Z161,Z161⟩,⟨Z1177,(R Z5140 u84 84),Z1177,Z1177⟩,⟨(R u57 Z2102 57),(R Z7032 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4575,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1656 u94 94),Z5433,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2336,(R Z7490 u82 82),Z2336,Z2336⟩,Z3521⟩,⟨⟨Z680,(R Z4828 u76 76),Z680,Z680⟩,⟨Z1819,Z5681,Z1819,Z1819⟩,⟨Z2586,(R Z7849 u116 116),Z2586,Z2586⟩,Z3775⟩,⟨⟨(R Z967 u84 84),Z4986,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1943,(R Z6793 u82 82),Z1943,Z1943⟩,(R u126 (R u120 Z2812 120) 126),(R Z4030 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4084,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1053,Z5019,Z1053,Z1053⟩,⟨Z1973,Z6848,Z1973,Z1973⟩,(R u120 Z2908 120)⟩,⟨⟨Z265,Z4430,Z265,Z265⟩,⟨(R u92 Z1373 92),Z5210,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u74 Z2180 74),(R Z7288 u116 116),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3319⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4702,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1726,Z5484,Z1726,Z1726⟩,⟨(R u126 Z2384 126),Z7584,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3618⟩,⟨⟨(R u71 Z739 71),(R Z4863 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1839,Z5739,Z1839,Z1839⟩,(R Z2660 u116 116),Z3858⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4146 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1098,(R Z5065 u84 84),Z1098,Z1098⟩,⟨(R u71 Z2012 71),(R Z6879 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2939 57)⟩,⟨⟨Z298,Z4484,Z298,Z298⟩,⟨(R u62 Z1520 62),Z5248,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u107 Z2238 107),Z7416,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3384⟩,⟨⟨Z564,(R Z4747 u76 76),Z564,Z564⟩,⟨Z1753,Z5602,Z1753,Z1753⟩,⟨(R u48 Z2463 48),Z7663,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3665⟩,⟨⟨Z779,(R Z4909 u84 84),Z779,Z779⟩,⟨Z1879,Z5824,Z1879,Z1879⟩,Z2719,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4206,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5121 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2059 120),Z6978,(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u71 Z333 71),Z4534,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1609,Z5275,Z1609,Z1609⟩,⟨(R u107 Z2271 107),Z7470,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3454⟩,⟨⟨(R u93 Z641 93),(R Z4773 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1789 u43 43),Z5645,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2547 121),(R Z7810 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩,⟨⟨(R Z885 u26 26),Z4933,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1922,Z6756,Z1922,Z1922⟩,Z2772,(R Z3983 u76 76)⟩⟩,⟨⟨⟨Z180,Z4322,Z180,Z180⟩,⟨Z1199,(R Z5146 u84 84),Z1199,Z1199⟩,⟨(R u121 Z2119 121),Z7199,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z368 71),Z4626,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1672 1),Z5444,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2345 u125 125),(R Z7498 u82 82),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3534⟩,⟨⟨Z687,(R Z4834 u76 76),Z687,Z687⟩,⟨Z1823,Z5693,Z1823,Z1823⟩,(R (R Z2611 u82 82) u122 122),Z3782⟩,⟨⟨Z974,Z4992,Z974,Z974⟩,⟨Z1949,(R Z6801 u82 82),Z1949,Z1949⟩,(R u126 Z2818 126),(R Z4041 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4099,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1060 93),Z5034,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1981 7),Z6859,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2920 120)⟩,⟨⟨Z270,Z4439,Z270,Z270⟩,⟨(R Z1393 u89 89),Z5216,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u107 Z2219 107),Z7373,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3328⟩,⟨⟨Z499,Z4714,Z499,Z499⟩,⟨Z1734,Z5497,Z1734,Z1734⟩,⟨(R Z2396 u112 112),Z7608,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3633⟩,⟨⟨(R u71 Z746 71),(R Z4878 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1848,Z5748,Z1848,Z1848⟩,(R Z2664 u116 116),Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4158 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R Z5071 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6926,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),Z4492,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u63 Z1562 63),Z5254,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2242,(R Z7421 u116 116),Z2242,Z2242⟩,Z3390⟩,⟨⟨Z599,(R (R Z4755 u76 76) u84 84),Z599,Z599⟩,⟨Z1757,Z5609,Z1757,Z1757⟩,⟨(R (R u48 Z2478 48) u64 64),(R Z7710 u116 116),(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3675⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R Z4915 u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1899,Z5833,Z1899,Z1899⟩,(R Z2743 u61 61),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4221,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5127 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2072 120),Z7005,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z339 7),Z4547,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5290,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2295,Z7475,Z2295,Z2295⟩,Z3471⟩,⟨⟨Z654,(R Z4779 u76 76),Z654,Z654⟩,⟨(R u107 Z1793 107),Z5658,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2556,(R Z7817 u116 116),Z2556,Z2556⟩,Z3741⟩,⟨⟨Z938,Z4958,Z938,Z938⟩,⟨Z1928,Z6780,Z1928,Z1928⟩,(R u62 Z2789 62),(R Z4000 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4339,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u120 Z1212 120),(R Z5153 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z7223,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z398 1),Z4634,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),Z5450,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R (R Z7510 u82 82) u116 116),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3551⟩,⟨⟨(R Z702 u94 94),(R Z4841 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1827,Z5700,Z1827,Z1827⟩,Z2620,Z3787⟩,⟨⟨Z982,Z4998,Z982,Z982⟩,⟨Z1955,(R Z6805 u82 82),Z1955,Z1955⟩,(R u63 Z2840 63),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,Z5047,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6865,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 (R Z2927 u116 116) 120)⟩,⟨⟨Z289,Z4451,Z289,Z289⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),Z5236,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨(R u107 Z2223 107),(R Z7398 u82 82),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3352⟩,⟨⟨(R Z519 u43 43),(R Z4734 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1741,Z5588,Z1741,Z1741⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z7616 u116 116),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3645⟩,⟨⟨Z758,(R Z4890 u76 76),Z758,Z758⟩,⟨Z1859,Z5766,Z1859,Z1859⟩,Z2670,Z3868⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4167 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1124 u82 82) u94 94),(R Z5094 u84 84),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2030,Z6942,Z2030,Z2030⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z325 71),Z4499,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1574 u29 29),Z5262,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2256,Z7457,Z2256,Z2256⟩,Z3428⟩,⟨⟨(R Z625 u29 29),(R (R Z4760 u76 76) u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1761,Z5615,Z1761,Z1761⟩,⟨(R u57 Z2509 57),Z7772,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩,⟨⟨(R u1 Z817 1),Z4922,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,Z5969,Z1905,Z1905⟩,Z2758,Z3923⟩⟩,⟨⟨⟨Z155,Z4232,Z155,Z155⟩,⟨(R u71 Z1171 71),(R Z5133 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z7020 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3071⟩,⟨⟨(R u7 Z343 7),Z4570,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 Z1639 92),Z5303,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2320 u61 61),(R Z7484 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3501⟩,⟨⟨Z676,(R Z4805 u76 76),Z676,Z676⟩,⟨(R u107 Z1805 107),Z5666,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2581,(R Z7828 u116 116),Z2581,Z2581⟩,Z3760⟩,⟨⟨Z958,Z4980,Z958,Z958⟩,⟨Z1936,Z6788,Z1936,Z1936⟩,(R u126 Z2803 126),(R Z4008 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4363,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),(R Z5168 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2159 u10 10),Z7265,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4643,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1703 65),Z5462,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7542 u82 82),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3602⟩,⟨⟨(R u7 Z713 7),(R Z4847 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,Z2637,Z3805⟩,⟨⟨(R Z992 u28 28),Z5006,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1961,Z6813,Z1961,Z1961⟩,(R u120 Z2852 120),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4077,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1044 u29 29),Z5015,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1969,Z6831,Z1969,Z1969⟩,Z2864⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4426,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5183 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2173,Z7275,Z2173,Z2173⟩,(R u126 Z3303 126)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4688,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1720,Z5471,Z1720,Z1720⟩,⟨(R u62 Z2368 62),(R (R Z7562 u82 82) u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3615⟩,⟨⟨(R u7 Z725 7),(R Z4857 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1836,Z5728,Z1836,Z1836⟩,Z2657,Z3825⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4139 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,(R Z5061 u84 84),Z1084,Z1084⟩,⟨(R u7 Z1997 7),Z6875,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2935 57)⟩,⟨⟨Z294,Z4470,Z294,Z294⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5243,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R u107 Z2233 107),Z7412,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3373⟩,⟨⟨Z551,(R Z4743 u76 76),Z551,Z551⟩,⟨Z1750,Z5596,Z1750,Z1750⟩,⟨(R u48 Z2455 48),(R Z7632 u116 116),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3656⟩,⟨⟨(R u48 Z776 48),(R Z4904 u84 84),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R Z1869 u116 116),Z5781,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2681,Z3877⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4184 u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1139 7),(R Z5116 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2048 48),Z6967,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z330 71),Z4524,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1591 93),Z5271,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u48 Z2261 48),(R Z7466 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3445⟩,⟨⟨(R u93 Z635 93),(R Z4769 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1771,Z5638,Z1771,Z1771⟩,⟨(R u121 Z2541 121),(R Z7801 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨Z868,Z4929,Z868,Z868⟩,⟨Z1919,(R Z6645 u116 116),Z1919,Z1919⟩,(R Z2769 u125 125),(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨Z162,Z4247,Z162,Z162⟩,⟨Z1182,(R Z5142 u84 84),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7189,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u92 Z3116 92)⟩,⟨⟨(R u71 Z364 71),Z4582,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u1 Z1663 1),Z5435,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,(R Z7494 u82 82),Z2339,Z2339⟩,Z3527⟩,⟨⟨Z682,(R Z4830 u76 76),Z682,Z682⟩,⟨Z1820,Z5682,Z1820,Z1820⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7851 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3776⟩,⟨⟨(R Z968 u84 84),Z4987,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1945,(R Z6795 u82 82),Z1945,Z1945⟩,(R u126 (R u120 Z2813 120) 126),(R Z4031 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4089,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1054 93),Z5030,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1974,Z6852,Z1974,Z1974⟩,(R u120 Z2912 120)⟩,⟨⟨Z267,Z4431,Z267,Z267⟩,⟨(R u92 Z1374 92),Z5211,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2183 u122 122),(R Z7290 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3321⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4703,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1729,Z5486,Z1729,Z1729⟩,⟨(R u126 Z2391 126),(R Z7586 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3619⟩,⟨⟨(R u71 Z740 71),(R Z4864 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1844,Z5741,Z1844,Z1844⟩,(R Z2661 u116 116),Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4147 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,(R Z5067 u84 84),Z1100,Z1100⟩,⟨(R u71 Z2013 71),(R Z6881 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z317 7),Z4489,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5250,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨(R u107 Z2239 107),Z7418,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3385⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4749 u76 76),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1754,Z5603,Z1754,Z1754⟩,⟨(R u48 Z2472 48),Z7675,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3671⟩,⟨⟨Z787,(R Z4910 u84 84),Z787,Z787⟩,⟨Z1893,Z5826,Z1893,Z1893⟩,Z2722,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4209,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5122 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2062 120),(R Z6980 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z335 7),Z4535,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5286,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u107 Z2276 107),Z7471,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3455⟩,⟨⟨(R u93 Z644 93),(R Z4774 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1790 u43 43),Z5648,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2548 121),Z7811,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩,⟨⟨(R Z888 u26 26),Z4935,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,Z6760,Z1923,Z1923⟩,(R u62 Z2777 62),(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4330,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1203,(R Z5149 u84 84),Z1203,Z1203⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7200 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z369 71),Z4627,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1689 65),Z5446,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2346 u125 125),(R (R Z7499 u82 82) u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩,⟨⟨(R u74 Z689 74),(R Z4836 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1824,Z5694,Z1824,Z1824⟩,(R (R (R Z2612 u82 82) u116 116) u122 122),Z3783⟩,⟨⟨Z976,Z4994,Z976,Z976⟩,⟨Z1950,(R Z6802 u82 82),Z1950,Z1950⟩,Z2825,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4100,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1064 93),Z5042,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1984 7),(R Z6861 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2924 120)⟩,⟨⟨Z286,Z4446,Z286,Z286⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5218,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u107 Z2220 107),(R Z7375 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3337⟩,⟨⟨Z514,Z4715,Z514,Z514⟩,⟨Z1735,Z5501,Z1735,Z1735⟩,⟨Z2401,(R Z7610 u116 116),Z2401,Z2401⟩,Z3635⟩,⟨⟨(R u71 Z748 71),(R Z4879 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1849,Z5762,Z1849,Z1849⟩,Z2665,Z3863⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4159 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1106,(R Z5090 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2021 71),Z6933,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),Z4494,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u63 Z1563 63),Z5256,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u48 Z2253 48),Z7430,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3422⟩,⟨⟨Z603,(R (R Z4756 u76 76) u84 84),Z603,Z603⟩,⟨Z1758,Z5611,Z1758,Z1758⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z7716 u116 116),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3677⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z4916 u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1900,Z5855,Z1900,Z1900⟩,(R Z2744 u61 61),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4222,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5128 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2075 120),Z7011,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z340 7),Z4558,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5298,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2316 u61 61),(R Z7477 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3488⟩,⟨⟨Z667,(R Z4780 u76 76),Z667,Z667⟩,⟨(R u107 Z1796 107),Z5659,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2560,Z7823,Z2560,Z2560⟩,Z3756⟩,⟨⟨Z940,Z4960,Z940,Z940⟩,⟨Z1929,Z6782,Z1929,Z1929⟩,(R u62 Z2790 62),(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4347,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u120 Z1217 120),(R Z5155 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2128 121),Z7224,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4635,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u65 Z1698 65),Z5454,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),(R Z7518 u82 82),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3572⟩,⟨⟨Z705,(R Z4843 u76 76),Z705,Z705⟩,⟨Z1828,Z5703,Z1828,Z1828⟩,Z2623,Z3789⟩,⟨⟨Z983,Z5000,Z983,Z983⟩,⟨Z1956,Z6807,Z1956,Z1956⟩,(R u63 Z2842 63),(R Z4051 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1077,Z5049,Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2928 120)⟩,⟨⟨Z290,Z4455,Z290,Z290⟩,⟨(R u93 Z1487 93),Z5237,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2224 107),(R Z7404 u82 82),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3353⟩,⟨⟨(R u107 Z532 107),(R Z4738 u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1743,Z5590,Z1743,Z1743⟩,⟨(R u63 Z2415 63),(R Z7625 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3647⟩,⟨⟨(R u48 Z765 48),(R Z4892 u76 76),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1865 u116 116),Z5774,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2674,Z3873⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4170 u84 84),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1126 u94 94),(R Z5096 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2032 48),(R Z6944 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z326 71),Z4506,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1580 93),Z5263,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2257,Z7461,Z2257,Z2257⟩,Z3434⟩,⟨⟨(R u93 Z628 93),(R (R Z4762 u76 76) u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1762,Z5626,Z1762,Z1762⟩,⟨(R u57 Z2512 57),(R Z7792 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3707⟩,⟨⟨(R u65 Z849 65),Z4924,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1908,Z6041,Z1908,Z1908⟩,Z2761,Z3955⟩⟩,⟨⟨⟨Z156,Z4235,Z156,Z156⟩,⟨(R u71 Z1172 71),(R Z5134 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),Z7023,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u7 Z344 7),Z4571,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 Z1649 92),Z5305,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2325,Z7485,Z2325,Z2325⟩,Z3505⟩,⟨⟨(R Z677 u10 10),(R Z4811 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨(R u107 Z1808 107),Z5667,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2582,(R Z7830 u116 116),Z2582,Z2582⟩,Z3762⟩,⟨⟨Z961,Z4981,Z961,Z961⟩,⟨Z1937,Z6789,Z1937,Z1937⟩,(R u126 Z2806 126),(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4422,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5170 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2161 u10 10),Z7268,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z431 65),Z4644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1704 65),Z5465,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R (R Z7544 u82 82) u116 116),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3609⟩,⟨⟨(R u7 Z716 7),(R Z4849 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1832,Z5713,Z1832,Z1832⟩,Z2651,Z3806⟩,⟨⟨(R Z996 u28 28),Z5007,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1962,Z6814,Z1962,Z1962⟩,(R u120 Z2854 120),Z4071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31549 ok31549)
