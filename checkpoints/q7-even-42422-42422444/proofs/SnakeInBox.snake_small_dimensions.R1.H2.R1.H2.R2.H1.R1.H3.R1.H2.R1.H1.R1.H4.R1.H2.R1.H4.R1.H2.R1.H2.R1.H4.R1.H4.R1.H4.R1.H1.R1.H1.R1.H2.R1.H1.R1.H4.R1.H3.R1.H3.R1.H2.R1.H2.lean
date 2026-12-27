import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s17988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035951074228093018) (lf 57349) (lf 57349)) (lf 15235342531) (lf 136904835916005) (lf 125353654517844)) (node (node (lf 1695919) (lf 1130525564072607792) (lf 1695919) (lf 1695919)) (lf 12175328519692063694858) (lf 2023655) (lf 1026940568519524380)) (node (node (lf 15100813457) (lf 891789697402585100) (lf 15100813457) (lf 15100813457)) (lf 135804250415303) (lf 3326231) (lf 9150485875051465343020)) (node (node (lf 7449468967) (lf 7305793455477668479024) (lf 7449468967) (lf 7449468967)) (lf 123710025179297) (lf 3359083) (lf 8486466149786613104704))) (node (node (node (lf 4630585349) (lf 16845438984) (lf 4630585349) (lf 4630585349)) (lf 98531217821732469624815622) (lf 1126030764498763946) (lf 136354475368568)) (node (node (lf 1761431) (lf 1130534361910591562) (lf 1761431) (lf 1761431)) (lf 120959836651660) (lf 893021) (lf 123157785034792)) (node (node (lf 56628003282983) (lf 8781532967083465801750) (lf 56628003282983) (lf 56628003282983)) (lf 66526426865737) (lf 3391789) (lf 1117015864433901612)) (node (node (lf 1369121227842879528) (lf 130855172161606) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 15504007363) (lf 3375485) (lf 1008923977697640520))) (node (node (node (lf 109960827576454) (lf 1130525562327777302) (lf 109960827576454) (lf 109960827576454)) (lf 40136939708425) (lf 1076488969238724782) (lf 1026915279751708700)) (node (node (lf 102265185853578) (lf 93467615510536) (lf 102265185853578) (lf 102265185853578)) (lf 14966972615) (lf 2105569) (lf 119852807913512)) (node (node (lf 58827831877675) (lf 8560262112390119358490) (lf 58827831877675) (lf 58827831877675)) (lf 122610379350171) (lf 3260743) (lf 1116994970223018042)) (node (node (lf 12550758555) (lf 8781541999571487998020) (lf 12550758555) (lf 12550758555)) (lf 108203214782563847118798918) (lf 109960491499548) (lf 9150639012831959007304))) (node (node (node (lf 94567664820362) (lf 1130512369261789222) (lf 94567664820362) (lf 94567664820362)) (lf 119310502125765) (lf 2056403) (lf 1053947873035026460)) (node (node (lf 10805829783) (lf 972852292208951304) (lf 10805829783) (lf 10805829783)) (lf 102762974726248130400632900) (lf 3326217) (lf 8043618180232095678508)) (node (node (lf 59926403964941) (lf 127554489745446) (lf 59926403964941) (lf 59926403964941)) (lf 1826911) (lf 3359067) (lf 8634112156672061128762)) (node (lf 1581121) (lf 9076843046387410583718) (lf 900822189384204346) (lf 1117019159478976596)))) (node (node (node (node (lf 548871) (lf 9150612001129799385178) (lf 548871) (lf 548871)) (lf 55531042054213) (lf 16712016101) (lf 123159664312331)) (node (node (lf 11879456909) (lf 2056272) (lf 11879456909) (lf 11879456909)) (lf 14698504387) (lf 1693419988264583272) (lf 125359358771228)) (node (node (lf 2886000675) (lf 7231844335302459260950) (lf 2886000675) (lf 2886000675)) (lf 118211661586583) (lf 3178785) (lf 1053936877918912556)) (node (node (lf 16040468655) (lf 8191246178216592326704) (lf 16040468655) (lf 16040468655)) (lf 1153045214564941984) (lf 3285391) (lf 8634058116775067467840))) (node (node (node (lf 188423) (lf 1130514566540247052) (lf 188423) (lf 188423)) (lf 127007486189767) (lf 7315742765) (lf 105557411561500)) (node (node (lf 1319049) (lf 1130525566756962392) (lf 1319049) (lf 1319049)) (lf 5436465223) (lf 2105595) (lf 963875879145439272)) (node (node (lf 10847144907794593103878) (lf 7305631313796454940698) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14564384969) (lf 3391803) (lf 8043645209526441345082)) (node (node (lf 106114751766673) (lf 127556905664586) (lf 106114751766673) (lf 106114751766673)) (lf 1876069) (lf 3473789) (lf 9150548940839411433544))) (node (node (node (lf 352267) (lf 1130496975293464602) (lf 352267) (lf 352267)) (lf 57730333745223) (lf 15973810352) (lf 864793387331960860)) (node (node (lf 18143888236557) (lf 108860778528776) (lf 18143888236557) (lf 18143888236557)) (lf 184723389923400) (lf 3195139) (lf 1026938369496236072)) (node (node (lf 90068884532267569981440010) (lf 882793493264105504) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 120410684874907) (lf 3178833) (lf 8634040099078023069754)) (node (node (lf 4094124061) (lf 909835981749305414) (lf 4094124061) (lf 4094124061)) (lf 128108608643239) (lf 125353654517788) (lf 1117010363385823316))) (node (node (node (lf 9961593105864873558022) (lf 1130500274902138922) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 119310502125705) (lf 958565) (lf 1117002666804314140)) (node (node (lf 1302683) (lf 7231799293808627335180) (lf 1302683) (lf 1302683)) (lf 12544308438262711230532) (lf 3260685) (lf 7379562415175108132908)) (node (node (lf 11068532865974057410572) (lf 7969786166841337839658) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 123710025195735) (lf 3162463) (lf 8412616123096857378880)) (node (lf 12953460897) (lf 66527500755045) (lf 963875882702389312) (lf 8634058128869695373398)))) (node (node (node (node (lf 548883) (lf 1035953273654001764) (lf 548883) (lf 548883)) (lf 13490495683) (lf 1925227) (lf 1117010364392734806)) (node (node (lf 792721505079361672) (lf 138001863278660) (lf 792721505079361672) (lf 792721505079361672)) (lf 129207314768067) (lf 141303956185305) (lf 1053967664244621340)) (node (node (lf 11476983971) (lf 6494019608349008805910) (lf 11476983971) (lf 11476983971)) (lf 9076798002144061571222) (lf 3162407) (lf 8634040091381441675308)) (node (node (lf 1433767) (lf 13153992772) (lf 1433767) (lf 1433767)) (lf 6913040483) (lf 3408249) (lf 1117015865776078912))) (node (node (node (lf 1237127) (lf 1130494776001740822) (lf 1237127) (lf 1237127)) (lf 8486430125394151096454) (lf 7449960495) (lf 15032713244)) (node (node (lf 1269787) (lf 6124994647185017716744) (lf 1269787) (lf 1269787)) (lf 6375989323) (lf 210014640652382) (lf 109956800512040)) (node (node (lf 1035923583015338118) (lf 7305703371390492999706) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 16711950553) (lf 3440961) (lf 8043681238323460374586)) (node (node (lf 864788446912544912) (lf 15972810832) (lf 864788446912544912) (lf 864788446912544912)) (lf 13134604257418583777348) (lf 3383707) (lf 9150566955237920948296))) (node (node (node (lf 1400971) (lf 16845635616) (lf 1400971) (lf 1400971)) (lf 57729796874309) (lf 974931) (lf 1026922976333217820)) (node (node (lf 1302559) (lf 122054918258696) (lf 1302559) (lf 1302559)) (lf 1728595) (lf 3350935) (lf 1053962166686400552)) (node (node (lf 129205167038635) (lf 93469628776486) (lf 129205167038635) (lf 129205167038635)) (lf 9224362949183415074970) (lf 3342673) (lf 8634058113476532584506)) (node (node (lf 1581243) (lf 8560262136579375169606) (lf 1581243) (lf 1581243)) (lf 128108608413863) (lf 109960491499560) (lf 1117012562409111636))) (node (node (node (lf 1695889) (lf 1130514568553513002) (lf 1695889) (lf 1695889)) (lf 1044953874296258756) (lf 8121147495) (lf 136347495596060)) (node (node (lf 1826975) (lf 7305631306099873546252) (lf 1826975) (lf 1826975)) (lf 52232775720983) (lf 3244303) (lf 1008911881190506540)) (node (node (lf 11879686285) (lf 130853293113386) (lf 11879686285) (lf 11879686285)) (lf 1008928926708973774) (lf 3514795) (lf 981890277923520576)) (node (lf 5033730115) (lf 66527500754985) (lf 981894679258415176) (lf 1117015867252473942)))) (node (node (node (node (lf 1597579) (lf 1117021365481701482) (lf 1597579) (lf 1597579)) (lf 125357748953282) (lf 13355938164705535475754) (lf 1053962168901124186)) (node (node (lf 10256777031044682629126) (lf 1130531063107223622) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 14832722061) (lf 140754200363224) (lf 864785690750451752)) (node (node (lf 1876131) (lf 108861718052886) (lf 1876131) (lf 1876131)) (lf 1777753) (lf 3162411) (lf 8634058105779951190060)) (node (node (lf 26941189365801) (lf 13288210502) (lf 26941189365801) (lf 26941189365801)) (lf 15772459235) (lf 3506553) (lf 123158724771912))) (node (node (node (lf 1188989884648439812) (lf 1130511268676403222) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1646665) (lf 16040943823) (lf 900814488306286620)) (node (node (lf 50031738740763) (lf 87970057289736) (lf 50031738740763) (lf 50031738740763)) (lf 7449862223) (lf 210014640652382) (lf 1026930672914726952)) (node (node (lf 57727649128457) (lf 7453376403172240179226) (lf 57727649128457) (lf 57727649128457)) (lf 52232909840411) (lf 3195205) (lf 8633977048683239768122)) (node (node (lf 16510140566) (lf 130856782774366) (lf 16510140566) (lf 16510140566)) (lf 127558718603460) (lf 3506559) (lf 8486529204579442917448))) (node (node (node (lf 1206980094170578948) (lf 1130525562998865952) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 57730333810761) (lf 2056439) (lf 981890277923356700)) (node (node (lf 2080595991) (lf 891787498379329544) (lf 2080595991) (lf 2080595991)) (lf 14698602707) (lf 3211529) (lf 1035953265466703912)) (node (node (lf 8633913991695816810634) (lf 111061815083046) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 6241820701) (lf 3473749) (lf 1053965470590124090)) (node (node (lf 1581215) (lf 8560262138778398425162) (lf 1581215) (lf 1581215)) (lf 131407143297191) (lf 128652189450280) (lf 136354475212884))) (node (node (node (lf 1302663) (lf 1130534359763107882) (lf 1302663) (lf 1302663)) (lf 1044953874296242312) (lf 16712130791) (lf 1035945568885194780)) (node (node (lf 158333969637406) (lf 118756651761676) (lf 158333969637406) (lf 158333969637406)) (lf 103367511432038939215151174) (lf 3162391) (lf 9150449846254446313516)) (node (node (lf 3288719399) (lf 111062486171696) (lf 3288719399) (lf 3288719399)) (lf 1008928926440472734) (lf 3457381) (lf 1053947873035190336)) (node (lf 14161584323) (lf 57731139051561) (lf 1035937874786959432) (lf 8634112172065223917654))))) (node (node (node (node (node (lf 90117) (lf 1053965472737607770) (lf 90117) (lf 90117)) (lf 14161633475) (lf 128108608659657) (lf 128652189450324)) (node (node (lf 7600842271574581133446) (lf 1130531061630828592) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 99740291233317385788735498) (lf 2023639) (lf 1035947767908483100)) (node (node (lf 15101075617) (lf 8560181039900245147660) (lf 15101075617) (lf 15101075617)) (lf 119311441649815) (lf 3195163) (lf 981879282807242796)) (node (node (lf 11879702699) (lf 7453376415266868084784) (lf 11879702699) (lf 11879702699)) (lf 141302345490593) (lf 3391851) (lf 8634040102376557953088))) (node (node (node (lf 4630618117) (lf 1130522262853320712) (lf 4630618117) (lf 4630618117)) (lf 98531217821735768226848774) (lf 1126030764498567338) (lf 1117018061242564708)) (node (node (lf 1319063) (lf 138003608223824) (lf 1319063) (lf 1319063)) (lf 14765555852) (lf 892989) (lf 1026922976333217832)) (node (node (lf 10846892702916925472774) (lf 891795194960723990) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1549304248486510664) (lf 3440941) (lf 9150611975841031946284)) (node (node (lf 1369129474381430824) (lf 13556645962) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 15504007331) (lf 3391869) (lf 8412679177889687191624))) (node (node (node (lf 1138699) (lf 1130531059885998102) (lf 1138699) (lf 1138699)) (lf 48933703852103) (lf 16040927409) (lf 1035922479140667420)) (node (node (lf 119857371897994) (lf 7969759126551875895304) (lf 119857371897994) (lf 119857371897994)) (lf 16040714439) (lf 2105537) (lf 15033073704)) (node (node (lf 58827831894059) (lf 91270202834976) (lf 58827831894059) (lf 58827831894059)) (lf 122610245066955) (lf 3342663) (lf 8043744288718243676218)) (node (node (lf 137451504222362) (lf 972885277557784644) (lf 137451504222362) (lf 137451504222362)) (lf 108203214782563847118798886) (lf 119856096296988) (lf 123159664312404))) (node (node (node (lf 385055) (lf 1130514568285077542) (lf 385055) (lf 385055)) (lf 128106595147973) (lf 1859795) (lf 1116998268757737500)) (node (node (lf 1319071) (lf 1044909887320621064) (lf 1319071) (lf 1319071)) (lf 12544308438262711230546) (lf 3178765) (lf 1008908582655574060)) (node (node (lf 11068316686594672508940) (lf 130853024677926) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 6376087639) (lf 3391835) (lf 9150620990736868098106)) (node (lf 175926223011888) (lf 9076870068535266164902) (lf 981886982677020730) (lf 1117021358502264916)))) (node (node (node (node (lf 155659) (lf 8634112174264247173210) (lf 155659) (lf 155659)) (lf 55531042021381) (lf 15638241481) (lf 123159664746582)) (node (node (lf 10805715081) (lf 16846143582) (lf 10805715081) (lf 10805715081)) (lf 15772246211) (lf 1693419988264583256) (lf 126458870415388)) (node (node (lf 1368227) (lf 720658409120333846) (lf 1368227) (lf 1368227)) (lf 122609976533143) (lf 3244321) (lf 1008923975818592300)) (node (node (lf 11745452199) (lf 8781541988576371720240) (lf 11745452199) (lf 11745452199)) (lf 1153045214564909216) (lf 3482023) (lf 9150566950839874437184))) (node (node (node (lf 319495) (lf 1130525561656688652) (lf 319495) (lf 319495)) (lf 127008023060679) (lf 7315693613) (lf 109955994943516)) (node (node (lf 1777825) (lf 1130531064717836382) (lf 1777825) (lf 1777825)) (lf 6376005711) (lf 2056413) (lf 123158187737128)) (node (node (lf 11745419427) (lf 91269800181786) (lf 11745419427) (lf 11745419427)) (lf 16711885015) (lf 3522875) (lf 1008911882130030650)) (node (node (lf 12953460909) (lf 14496235600) (lf 12953460909) (lf 12953460909)) (lf 107598678076773038304280644) (lf 3506557) (lf 1008926176720928840))) (node (node (node (lf 614411) (lf 16845586458) (lf 614411) (lf 614411)) (lf 48933166964745) (lf 17181819056) (lf 102260219002908)) (node (node (lf 51129505521677) (lf 111059801817096) (lf 51129505521677) (lf 51129505521677)) (lf 22549241934) (lf 3252619) (lf 1035945568885194792)) (node (node (lf 129204361732267) (lf 891800692518862880) (lf 129204361732267) (lf 129204361732267)) (lf 9224371956933029675210) (lf 3211601) (lf 1008926175781404730)) (node (node (lf 4362575917) (lf 972886377069412422) (lf 4362575917) (lf 4362575917)) (lf 131407277777095) (lf 126453166161948) (lf 123159932780628))) (node (node (node (lf 1187979) (lf 16845717546) (lf 1187979) (lf 1187979)) (lf 128107668906181) (lf 958549) (lf 119852807913500)) (node (node (lf 14966579355) (lf 7305586270103599759372) (lf 14966579355) (lf 14966579355)) (lf 1761367) (lf 3326221) (lf 864785692092792876)) (node (node (lf 11879686315) (lf 11409162282) (lf 11879686315) (lf 11879686315)) (lf 123710025162959) (lf 3244383) (lf 8486403099391829803072)) (node (lf 140750441808032) (lf 57731273498697) (lf 123158188318784) (lf 1026943874704900182)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053967672163516516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 125907571876035) (lf 61030211084363) (lf 123159933149274)) (node (node (lf 1812127763) (lf 1130514570432561222) (lf 1812127763) (lf 1812127763)) (lf 8634058124478159274122) (lf 1153058410315186392) (lf 1117018059967332380)) (node (node (lf 15235080355) (lf 8781415873493153955862) (lf 15235080355) (lf 15235080355)) (lf 9076770979996205891734) (lf 3227943) (lf 1008926174841880620)) (node (node (lf 16040452263) (lf 118760409858116) (lf 16040452263) (lf 16040452263)) (lf 7181475939) (lf 3424633) (lf 8634103152771341254720))) (node (node (node (lf 1368199) (lf 1130496975025029142) (lf 1368199) (lf 1368199)) (lf 8486466154191170060422) (lf 7449927759) (lf 125351036780572)) (node (node (lf 32437539397651) (lf 82472499068936) (lf 32437539397651) (lf 32437539397651)) (lf 7449731147) (lf 25636552814) (lf 963880277192015912)) (node (node (lf 26940786663433) (lf 108861986488346) (lf 26940786663433) (lf 26940786663433)) (lf 16711885001) (lf 3522881) (lf 1008916280176607290)) (node (node (lf 1368215) (lf 122060286967896) (lf 1368215) (lf 1368215)) (lf 128108474425541) (lf 3408255) (lf 1026943873765376072))) (node (node (node (lf 1663115) (lf 1130512368859136032) (lf 1663115) (lf 1663115)) (lf 44535120437257) (lf 974899) (lf 1116994970222805020)) (node (node (lf 2214846491) (lf 127552476479496) (lf 2214846491) (lf 2214846491)) (lf 5839167571) (lf 3514795) (lf 125359358771240)) (node (node (lf 129205167022243) (lf 96768163708966) (lf 129205167022243) (lf 129205167022243)) (lf 1810525) (lf 3375445) (lf 9150566947541339553850)) (node (node (lf 12953542831) (lf 8781623065464292442182) (lf 12953542831) (lf 12953542831)) (lf 131407143526599) (lf 119856096297000) (lf 125359358771284))) (node (node (node (lf 1302667) (lf 138000118448170) (lf 1302667) (lf 1302667)) (lf 972888033719779464) (lf 8121147479) (lf 981902372551442460)) (node (node (lf 1318945) (lf 91268860657676) (lf 1318945) (lf 1318945)) (lf 65426915254343) (lf 3260687) (lf 8412580083304722071596)) (node (node (lf 96768634470540) (lf 8781541985277836836906) (lf 96768634470540) (lf 96768634470540)) (lf 8265145767599913156766) (lf 3375461) (lf 123158187900992)) (node (lf 5033746499) (lf 57731273269289) (lf 123158724673543) (lf 8486529212276024311894)))) (node (node (node (node (lf 1597603) (lf 9150621013826612281444) (lf 1597603) (lf 1597603)) (lf 1630279) (lf 13355929156955920744490) (lf 125359359058020)) (node (node (lf 1252047977422446598) (lf 1130534361642156102) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 14765605060) (lf 2056427) (lf 900814488306286632)) (node (node (lf 1876141) (lf 127553416003606) (lf 1876141) (lf 1876141)) (lf 48934106603593) (lf 3195179) (lf 1026943871886327852)) (node (node (lf 35737416622121) (lf 118760544075846) (lf 35737416622121) (lf 35737416622121)) (lf 15369789635) (lf 3539321) (lf 1026930672914825288))) (node (node (node (lf 9740205152082650513412) (lf 1130512368188047382) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 44535120453701) (lf 16040943791) (lf 94563637493788)) (node (node (lf 50031738707987) (lf 91268592222216) (lf 50031738707987) (lf 50031738707987)) (lf 13893198023) (lf 2105593) (lf 1035937872303685672)) (node (node (lf 1333122667527872550) (lf 891797393983979546) (lf 1333122667527872550) (lf 1333122667527872550)) (lf 12765570287955625001034) (lf 3162439) (lf 9150485882748046737466)) (node (node (lf 1531963) (lf 130857453863016) (lf 1531963) (lf 1531963)) (lf 1892455) (lf 3539327) (lf 9150611991234194735176))) (node (node (node (lf 1206988890263601156) (lf 1130496976098770982) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 48933703852041) (lf 2023651) (lf 123158187737116)) (node (node (lf 6375596059) (lf 7969885227341442498568) (lf 6375596059) (lf 6375596059)) (lf 14430134467) (lf 3227913) (lf 1117018059967332392)) (node (node (lf 8633913991695749628042) (lf 11140726822) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 15101305051) (lf 3490133) (lf 1117015865373425722)) (node (node (lf 1532079) (lf 1044953867785797712) (lf 1532079) (lf 1532079)) (lf 9076870068535266394310) (lf 900814492802809900) (lf 1035953265466703956))) (node (node (node (lf 1695879) (lf 16845766704) (lf 1695879) (lf 1695879)) (lf 1663051) (lf 16712130775) (lf 1053959967663112220)) (node (node (lf 12953329823) (lf 127552744914956) (lf 12953329823) (lf 12953329823)) (lf 119311441748167) (lf 3211543) (lf 7896107278036934131756)) (node (node (lf 7449485359) (lf 118759067680816) (lf 7449485359) (lf 7449485359)) (lf 1004422578034032798) (lf 3539301) (lf 1116998268757901376)) (node (lf 15235326147) (lf 66527500509225) (lf 1053952273296474184) (lf 9150621006130030886998))))) (node (node (node (node (node (lf 155653) (lf 1117015867520909402) (lf 155653) (lf 155653)) (lf 15235375299) (lf 16712016103) (lf 136348770959444)) (node (node (lf 9731940489) (lf 16845946950) (lf 9731940489) (lf 9731940489)) (lf 13893198019) (lf 2039929) (lf 1053962166686400540)) (node (node (lf 1008911880453079184) (lf 8781541968785162420236) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 122609976631495) (lf 3391773) (lf 123156845723692)) (node (node (lf 11879702695) (lf 891809488611885104) (lf 11879702695) (lf 11879702695)) (lf 1153045214564942040) (lf 3441003) (lf 9150548936441364922432))) (node (node (node (lf 1105927) (lf 1130496974353940492) (lf 1105927) (lf 1105927)) (lf 98531217821735768159698950) (lf 1126029114627145898) (lf 1117019160754192486)) (node (node (lf 1237129) (lf 138004279394384) (lf 1237129) (lf 1237129)) (lf 1695823) (lf 761917) (lf 900825483422728232)) (node (node (lf 88859811084653856798556166) (lf 8781541974282720559126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123709622509769) (lf 3178801) (lf 9150620983040286703660)) (node (node (lf 11879702701) (lf 118760812511306) (lf 11879702701) (lf 11879702701)) (lf 15772442819) (lf 3416479) (lf 8486466154184659615816))) (node (node (node (lf 106507) (lf 1130534358420930582) (lf 106507) (lf 106507)) (lf 57729796874311) (lf 17181819112) (lf 1053936877918584860)) (node (node (lf 119859250946186) (lf 96766150443016) (lf 119859250946186) (lf 119859250946186)) (lf 16040845519) (lf 17248821441) (lf 125351037141032)) (node (node (lf 90068884478223274941366282) (lf 7305703374689027883040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122610245066907) (lf 3162443) (lf 1008923976758116410)) (node (node (lf 4362575931) (lf 1044942872669454404) (lf 4362575931) (lf 4362575931)) (lf 108203214755541699262988326) (lf 15033491484) (lf 1026938369496236116))) (node (node (node (lf 647199) (lf 137999850012710) (lf 647199) (lf 647199)) (lf 110514274869385) (lf 137455464104146) (lf 109956800512028)) (node (node (lf 14966595743) (lf 8560262102494514708488) (lf 14966595743) (lf 14966595743)) (lf 12544308436063486623812) (lf 3195149) (lf 8412553061706957799468)) (node (node (lf 11068532865974057410602) (lf 96768432144426) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 6376054815) (lf 3490139) (lf 9150639005135377612858)) (node (lf 175926223011872) (lf 9076870067985174806694) (lf 123157785698362) (lf 1008926177660452950)))) (node (node (node (node (lf 548875) (lf 9150621008329054142554) (lf 548875) (lf 548875)) (lf 11953868501719538221060) (lf 16712016073) (lf 1026938372113596502)) (node (node (lf 11879456905) (lf 16846225512) (lf 11879456905) (lf 11879456905)) (lf 15772377291) (lf 1693419988130267224) (lf 128657893703708)) (node (node (lf 1400995) (lf 91269531746326) (lf 1400995) (lf 1400995)) (lf 135804653068439) (lf 3277089) (lf 8412679162496524402732)) (node (node (lf 1433771) (lf 8781623053369664536624) (lf 1433771) (lf 1433771)) (lf 1153045214430691488) (lf 3252619) (lf 1026943873228505152))) (node (node (node (lf 581639) (lf 1130488178931875862) (lf 581639) (lf 581639)) (lf 127008023044291) (lf 1957999) (lf 5637472284)) (node (node (lf 1777801) (lf 1130534363252768862) (lf 1777801) (lf 1777801)) (lf 7449747535) (lf 2105565) (lf 1026926274868150312)) (node (node (lf 15503515811) (lf 93468823470106) (lf 15503515811) (lf 15503515811)) (lf 136904298930377) (lf 3350935) (lf 9150449853951027707962)) (node (node (lf 11879686289) (lf 14898937936) (lf 11879686289) (lf 11879686289)) (lf 13134604257418583777378) (lf 3539325) (lf 8412697192288196706376))) (node (node (node (lf 1155211) (lf 1130494776672829472) (lf 1155211) (lf 1155211)) (lf 57729259986953) (lf 17181769904) (lf 981886979388424220)) (node (node (lf 10478164998020038606860) (lf 9127460872) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 184723389923400) (lf 3285391) (lf 1026940568519524392)) (node (node (lf 102815948431523) (lf 8781541979780278698016) (lf 102815948431523) (lf 102815948431523)) (lf 9224371956933029675162) (lf 3244369) (lf 8412697184591615311930)) (node (node (lf 4362575901) (lf 1044943972181082182) (lf 4362575901) (lf 4362575901)) (lf 131407277777063) (lf 94567328481320) (lf 1026940568519524436))) (node (node (node (lf 1302673) (lf 1130511270018580522) (lf 1302673) (lf 1302673)) (lf 119310502109321) (lf 2023543) (lf 15033073692)) (node (node (lf 1302679) (lf 8781325796003048243212) (lf 1302679) (lf 1302679)) (lf 48934106587207) (lf 3162383) (lf 7896071249239915102252)) (node (node (lf 97318390292621) (lf 122057199960106) (lf 97318390292621) (lf 97318390292621)) (lf 123710025162911) (lf 3277151) (lf 9150485886046581620800)) (node (lf 1597507) (lf 57731273498665) (lf 963880277192015879) (lf 1035951073959657558)))) (node (node (node (node (lf 1597575) (lf 1117018066946818148) (lf 1597575) (lf 1597575)) (lf 15369543875) (lf 61030076604459) (lf 123159933182042)) (node (node (lf 1237015) (lf 138001997496390) (lf 1237015) (lf 1237015)) (lf 14832722117) (lf 140754200477928) (lf 1117019159478976540)) (node (node (lf 15235113123) (lf 7305703369191469744150) (lf 15235113123) (lf 15235113123)) (lf 9076798002144061472918) (lf 3309863) (lf 8412697176895033917484)) (node (node (lf 1958063) (lf 127556503011396) (lf 1958063) (lf 1958063)) (lf 7181492323) (lf 3449251) (lf 9150620994035402981440))) (node (node (node (lf 1630343) (lf 1130500273559961622) (lf 1630343) (lf 1630343)) (lf 8486466157489772093574) (lf 7449927727) (lf 837764092583575580)) (node (node (lf 50029725442067) (lf 7305586267904576503816) (lf 50029725442067) (lf 50029725442067)) (lf 6375989319) (lf 25636552798) (lf 981894675969933352)) (node (node (lf 57727649128487) (lf 127553684439066) (lf 57727649128487) (lf 57727649128487)) (lf 1117015867454570696) (lf 3547567) (lf 8412616119798322495546)) (node (node (lf 2023575) (lf 127557845188696) (lf 2023575) (lf 2023575)) (lf 15638241507) (lf 3441023) (lf 1053965471529648200))) (node (node (node (lf 1155085) (lf 1130514567882424352) (lf 1155085) (lf 1155085)) (lf 57730333745221) (lf 811091) (lf 900825483422728220)) (node (node (lf 2214846487) (lf 130851011411976) (lf 2214846487) (lf 2214846487)) (lf 6107603027) (lf 3383707) (lf 126458870415400)) (node (node (lf 6862972516324592599178) (lf 107763280150566) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6241869909) (lf 3391829) (lf 1026943872825851962)) (node (node (lf 12953542815) (lf 1044946171204337738) (lf 12953542815) (lf 12953542815)) (lf 131407143526567) (lf 15033491496) (lf 126458870415444))) (node (node (node (lf 1433739) (lf 1130525563669954602) (lf 1433739) (lf 1433739)) (lf 1044945627757707400) (lf 974951) (lf 123159664312348)) (node (node (lf 1297071879269629980) (lf 7453250294686092181516) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 48934106488855) (lf 3293455) (lf 8486367059599694495788)) (node (node (lf 1433647) (lf 909820588586516522) (lf 1433647) (lf 1433647)) (lf 1008928926708973726) (lf 3391845) (lf 1026926274868314176)) (node (lf 13356277955) (lf 66527500738633) (lf 123158725189704) (lf 8634103164865969160278)))) (node (node (node (node (lf 106663500660870) (lf 9150639028225121796196) (lf 106663500660870) (lf 106663500660870)) (lf 98530627489893313900199942) (lf 131407411765419) (lf 126458870685798)) (node (node (lf 10256777031044682629126) (lf 138002265931850) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 13557596300) (lf 2056411) (lf 900822184887795752)) (node (node (lf 15302230178) (lf 882787995705966614) (lf 15302230178) (lf 15302230178)) (lf 66526426882133) (lf 3309867) (lf 1035951071141085228)) (node (node (lf 35737416605737) (lf 122059079008326) (lf 35737416605737) (lf 35737416605737)) (lf 15369789603) (lf 3187075) (lf 1053952271081701448))) (node (node (node (lf 1188989886728839174) (lf 1130514567211335702) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 48933166964805) (lf 16040911055) (lf 981879282806915100)) (node (node (lf 85232590831888008332066826) (lf 7305658325498614562824) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 14966972619) (lf 17249018081) (lf 1053952271081603112)) (node (node (lf 1333122667527872520) (lf 8560181047596826542106) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 12765570287955625000986) (lf 3211591) (lf 981886979388637242)) (node (node (lf 1414163272303001642) (lf 891820483728162884) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 57731273252903) (lf 15033491467) (lf 8634112164368642523208))) (node (node (node (lf 1206988891270258698) (lf 1130500274633703462) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 57729796874249) (lf 2023635) (lf 1026926274868150300)) (node (node (lf 6375596055) (lf 8560181037701221892104) (lf 6375596055) (lf 6375596055)) (lf 14698569923) (lf 3260681) (lf 1117019159478976552)) (node (node (lf 1417261) (lf 118758396592166) (lf 1417261) (lf 1417261)) (lf 1810651) (lf 3359063) (lf 8634103149472806371386)) (node (node (lf 1532063) (lf 1071978764487606352) (lf 1532063) (lf 1532063)) (lf 9076870068535266394278) (lf 981879286095626284) (lf 1053967664244621396))) (node (node (node (lf 1433759) (lf 1130512369932877872) (lf 1433759) (lf 1433759)) (lf 12175256455500754599946) (lf 2040055) (lf 1117010363385823260)) (node (node (lf 15100813471) (lf 130851279847436) (lf 15100813471) (lf 15100813471)) (lf 122610110881991) (lf 3227927) (lf 1008916279237083180)) (node (node (lf 3154468903) (lf 127555160834096) (lf 3154468903) (lf 3154468903)) (lf 123710025212121) (lf 3457383) (lf 1008923977160769600)) (node (lf 13624729795) (lf 13282196222757367775272) (lf 15033491540) (lf 9150639020528540401750))))) (node (node (node (node (node (lf 548869) (lf 8486529214475047567450) (lf 548869) (lf 548869)) (lf 1613893) (lf 15638257865) (lf 123159664713814)) (node (node (lf 10805715085) (lf 16845979722) (lf 10805715085) (lf 10805715085)) (lf 14698537163) (lf 13872496543863466164312) (lf 1117012562409111580)) (node (node (lf 1335331) (lf 999876089399083020) (lf 1335331) (lf 1335331)) (lf 122609976631447) (lf 3490077) (lf 1026915279752036396)) (node (node (lf 1450159) (lf 7969885249331675054128) (lf 1450159) (lf 1450159)) (lf 1013431976714764448) (lf 3457387) (lf 8412697187890150195264))) (node (node (node (lf 73735) (lf 16845471756) (lf 73735) (lf 73735)) (lf 127007083520195) (lf 7315742821) (lf 94560953106460)) (node (node (lf 1777815) (lf 138004682096720) (lf 1777815) (lf 1777815)) (lf 5436465227) (lf 1711431637323710524) (lf 105558753935400)) (node (node (lf 10847144907794660253702) (lf 999881586957221910) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 15101272279) (lf 3326257) (lf 9150638997438796218412)) (node (node (lf 12953460911) (lf 122059347443786) (lf 12953460911) (lf 12953460911)) (lf 15772442787) (lf 3441021) (lf 8634040106774604464200))) (node (node (node (lf 221195) (lf 1130491477735243802) (lf 221195) (lf 221195)) (lf 44535120453641) (lf 140753462165680) (lf 1116987273641295900)) (node (node (lf 981886983952621706) (lf 107761266884616) (lf 981886983952621706) (lf 981886983952621706)) (lf 184723389923400) (lf 3187075) (lf 123159664312360)) (node (node (lf 90068884532267570048622602) (lf 127554087092256) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 122610245001371) (lf 3195211) (lf 8486466146488078221370)) (node (node (lf 4094124077) (lf 8560262135479863541828) (lf 4094124077) (lf 4094124077)) (lf 128108608643271) (lf 15033524252) (lf 1053959967663112276))) (node (node (node (lf 647215) (lf 1130525563401519142) (lf 647215) (lf 647215)) (lf 128107668906183) (lf 991349) (lf 981894675969933340)) (node (node (lf 10671579287) (lf 8781623031379431981064) (lf 10671579287) (lf 10671579287)) (lf 12544308438262509879364) (lf 3244301) (lf 8633913990591875072044)) (node (node (lf 11068532865973856059404) (lf 7305703380186586021930) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 12913148743045081579550) (lf 3539291) (lf 7896107289032050409536)) (node (lf 1441187618913386528) (lf 1908841) (lf 1035930178205564986) (lf 8412697199984778100822)))) (node (node (node (node (lf 286739) (lf 9150639022727563657306) (lf 286739) (lf 286739)) (lf 11953940559313576148996) (lf 1117020816129425608) (lf 1053959969877868630)) (node (node (lf 11879587985) (lf 16846274670) (lf 11879587985) (lf 11879587985)) (lf 129206509461699) (lf 136905775456473) (lf 136354475212828)) (node (node (lf 1859747) (lf 747680006884605974) (lf 1859747) (lf 1859747)) (lf 8191327264458147414166) (lf 3326241) (lf 8486466138791496826924)) (node (node (lf 16040452267) (lf 108864805060676) (lf 16040452267) (lf 16040452267)) (lf 1859683) (lf 3375481) (lf 1035951072483262528))) (node (node (node (lf 1122439) (lf 1130491477466808342) (lf 1122439) (lf 1122439)) (lf 7896134315035445444742) (lf 7449960551) (lf 119852807553052)) (node (node (lf 118757994446984) (lf 76974940848136) (lf 118757994446984) (lf 118757994446984)) (lf 5302214727) (lf 17181917404) (lf 1116998268757737512)) (node (node (lf 15503581351) (lf 7305676349792728727578) (lf 15503581351) (lf 15503581351)) (lf 15101272265) (lf 3408193) (lf 7896107285733515526202)) (node (node (lf 12953460881) (lf 15570108496) (lf 12953460881) (lf 12953460881)) (lf 13134604257418382426180) (lf 3359103) (lf 8634058121173113978952))) (node (node (node (lf 1269899) (lf 1130496975696117792) (lf 1269899) (lf 1269899)) (lf 48933703852101) (lf 974947) (lf 123157785034780)) (node (node (lf 10478164998020239958028) (lf 118756383326216) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 22549241928) (lf 3318163) (lf 1035947767908483112)) (node (node (lf 129204227498147) (lf 999887084515360800) (lf 129204227498147) (lf 129204227498147)) (lf 9224371956933029609626) (lf 3260753) (lf 8486484160886587736122)) (node (node (lf 4094009373) (lf 1071965570347958342) (lf 4094009373) (lf 4094009373)) (lf 135805324288199) (lf 102263909990440) (lf 1053962166686400596))) (node (node (node (lf 1433745) (lf 1130512369530224682) (lf 1433745) (lf 1433745)) (lf 128106595131529) (lf 991351) (lf 125351037141020)) (node (node (lf 14966579351) (lf 8781343810401557757964) (lf 14966579351) (lf 14966579351)) (lf 52232775721031) (lf 3211535) (lf 8043645201829859950636)) (node (node (lf 11611234445) (lf 127554758180906) (lf 11611234445) (lf 11611234445)) (lf 122610245099727) (lf 3318163) (lf 963875879145603136)) (node (lf 4765294659) (lf 66527500755017) (lf 963880280748900424) (lf 1053965472469172310)))) (node (node (node (node (lf 1335435) (lf 1117019166458445926) (lf 1335435) (lf 1335435)) (lf 15369576645) (lf 13355938164705535475786) (lf 1026940571136852058)) (node (node (lf 1252017190627065862) (lf 1130525565549002822) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 13624713357) (lf 140754200477912) (lf 1117021358502264860)) (node (node (lf 1417379) (lf 8781442895090918227990) (lf 1417379) (lf 1417379)) (lf 9076798001593970114710) (lf 3457321) (lf 8486484153190006341676)) (node (node (lf 1450033) (lf 111063962566726) (lf 1450033) (lf 1450033)) (lf 15504023779) (lf 3473785) (lf 981894675970031688))) (node (node (node (lf 1122313) (lf 16845553686) (lf 1122313) (lf 1122313)) (lf 8486466157489704943750) (lf 16040943847) (lf 864785690750451740)) (node (node (lf 50031738724379) (lf 84671522357256) (lf 50031738724379) (lf 50031738724379)) (lf 7449731143) (lf 25636487262) (lf 123158724673576)) (node (node (lf 57727112241161) (lf 8781532969282489057306) (lf 57727112241161) (lf 57727112241161)) (lf 1794139) (lf 3178821) (lf 8486403096093294919738)) (node (node (lf 16577257623) (lf 127558247841886) (lf 16577257623) (lf 16577257623)) (lf 15638241477) (lf 3473791) (lf 1117015866312949832))) (node (node (node (lf 9887652997285959254020) (lf 137999447359520) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 57729259970569) (lf 679987) (lf 105558753935388)) (node (node (lf 6375612447) (lf 7969876220142187741192) (lf 6375612447) (lf 6375612447)) (lf 6107619411) (lf 3178761) (lf 136354475212840)) (node (node (lf 8633859947400709554314) (lf 108862791794726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6241869853) (lf 3424597) (lf 1035951072080609338)) (node (node (lf 1581231) (lf 1071967769371213898) (lf 1581231) (lf 1581231)) (lf 135805726941383) (lf 125353654517800) (lf 128657893703764))) (node (node (node (lf 1695883) (lf 1130531061228175402) (lf 1695883) (lf 1695883)) (lf 1044953874296258696) (lf 974935) (lf 1026938369496236060)) (node (node (lf 158331889238044) (lf 7305703363693911605260) (lf 158331889238044) (lf 158331889238044)) (lf 52232641372183) (lf 3326223) (lf 8633941012189639344172)) (node (node (lf 3288719403) (lf 8781623050071129653290) (lf 3288719403) (lf 3288719403)) (lf 1008928926708908190) (lf 3424613) (lf 1035933474257272896)) (node (lf 13624713411) (lf 66527500738601) (lf 123158725222472) (lf 9150611998930776129622)))) (node (node (node (node (lf 872488965) (lf 9150639029324633423974) (lf 872488965) (lf 872488965)) (lf 98531217785703672605851654) (lf 1126030764498763978) (lf 136354475335800)) (node (node (lf 1302679) (lf 1130525565817438282) (lf 1302679) (lf 1302679)) (lf 14765605004) (lf 2056379) (lf 981886979388424232)) (node (node (lf 1368103) (lf 8191237156723686408214) (lf 1368103) (lf 1368103)) (lf 66526426882121) (lf 3375405) (lf 1053965469650599980)) (node (node (lf 11215908654132681343016) (lf 127556637229126) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 15772475619) (lf 3219847) (lf 1117002666804412488))) (node (node (node (lf 13490069641) (lf 137998776270870) (lf 13490069641) (lf 13490069641)) (lf 57729259987013) (lf 16040911023) (lf 123156845395996)) (node (node (lf 120409073901723) (lf 8191102041038283653128) (lf 120409073901723) (lf 120409073901723)) (lf 16040714443) (lf 17249018049) (lf 1117002666804314152)) (node (node (lf 1400875) (lf 8781541976481743814682) (lf 1400875) (lf 1400875)) (lf 12765561280206010400794) (lf 3227975) (lf 123157785247802)) (node (node (lf 1414163272303001626) (lf 8560181070686570725444) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 61029808136231) (lf 9328459804) (lf 9150620998433449492552))) (node (node (node (lf 11611021453) (lf 16845684774) (lf 11611021453) (lf 11611021453)) (lf 57730333745161) (lf 2056419) (lf 1035933474257109020)) (node (node (lf 10805829787) (lf 7969903241739952013320) (lf 10805829787) (lf 10805829787)) (lf 119861130453186) (lf 3293449) (lf 7084387488397454164012)) (node (node (lf 26941055131661) (lf 122056931524646) (lf 26941055131661) (lf 26941055131661)) (lf 1843421) (lf 3227993) (lf 9150611983537613340730)) (node (lf 105565599940766) (lf 8781695141208057757862) (lf 123156846141484) (lf 1117018059967332436))) (node (node (node (lf 1695903) (lf 138000521101360) (lf 1695903) (lf 1695903)) (lf 12175328513094792527882) (lf 16577781975) (lf 123159932780572)) (node (node (lf 12953329809) (lf 7305793435686459179020) (lf 12953329809) (lf 12953329809)) (lf 122610110881943) (lf 3277079) (lf 8486403088396713525292)) (node (node (lf 7449468971) (lf 130853695766576) (lf 7449468971) (lf 7449468971)) (lf 141302345490649) (lf 3309929) (lf 8412679173491640680512)) (node (lf 14161600707) (lf 15638257893) (lf 15033524308) (lf 1026943874973335642))))))
set_option maxRecDepth 524288 in
private def p17988 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4c45081f7107102ce05b80b3152b03c4421888f01da086c0928abf093a116424d8461062e2a54564c17f106621d417b84310fd12a560768125109603a455f8a7901a2009c03484f10b1a13f441b88ab05ee222a455c02701310a0e20a8282914313c42c6853f03da006c01382411592087a425c843056e223a421c843056a0aa407888a2908703a4425807f093601f422083bb024a22840688acb114a03b4078824710862a544554acb81e2222c126807f093601f422083bb01a203b441b8a9581262a52563c4db0a992a5601382f7013228841114a8b89362b2a441ca29113d218e17b809c906312a42258125095220c2422c4ed00d120c6450844c824b03b4092482d91060f2c43e44cf9516227a140c247058d049643180730936127c03e812514de20ca092c86301e221045638831159e03a4416804701a201fc03e8027093605f4140884508820eec54a84cf02492a560998137106a110c421428190c620c40be80f110822b1c074882d008e03440138a95107a0ce420a806909de167c2a38280952b03a4416804701a201fc0398027093a126c5148293107607b40fb83bf1072090454a4acf80fa01cc24d849f020e04240ad8832824f1444093452580d213b42ce85250345144628881a290c702544314acd8b12143407b48ad80fe01f424d82af0566225c4568acb87b21102564c3bb0261228603f807d09360f3422042b98572228252bc06914ae03e2563c49d09360ac415a883d145220ea28ec56f0a392b160c484409577043455d4ac38a5a150a0b6c04d0936127c0b6815889ef13dc0344ac189de01a255fc05115512af604481b0904f032403088269577126c24f8051155d2ae626d84e6956f024c04b4ab5830e077a559caa50276145c2cb4aa588ce2a920f3c1cb033a079a558c1c503c52abe0c1815a9553126c24f8aa88a5316942944aad804e035407a80971502142a555c5510a5a13aa030c04d011205c40304aa98222062c0ad4aa78912129c2c885a50b45145e2c5851689a7134c2ad4aa588de1222551c5b30ac716942b14aa1832a112a2c9c5950b2513d627a80688aab16942aa4a5f94be212a54fc3e913d92a760f5808714ed294e036808b14a52a3e254844c9513024c04e4a5182ee05e442d4847805221d44378a8901ba13320d0c08514ed048e036807300c100ae0ca81790056126c0848123054a11041dd81a1151d20be423882d01a620ba424c0d1109e034c528884894fb127424d8871145221ba4f8c051031a127c24d815b020e048a279c4f314b1136e2c684da813b00a40348a7d0139211e06a80d9108d218e22c81b88a33218c1df889289cb167c272414989da146403480b9029116be25a84a713e216ba54dc57309ab13542d784b49533225454688a289e713cc2894a8d85822a3227bc4ed0b3a138a268c54300d2134427b4a9789e201a254ac069043e13c4549c58d0a7d2a4615e837a951f04240924a8d893a0c2c1bd4a8b9452225a544c09314be2122543c09309952a16254844a950729f403444cb899601a2540c58d09f929fe17b883694fb13f4279c58d09e1132e26584f294f7036406d884094f3011c024884894ef01340304a758b3a13e2530c02914c1133617b809c8997133427f8096824705e4015806909e2132c289812294e7036404b419f833e14440914a7180a20634537c10d02b514ee2ce853a94db0aa401680db14d701a4534c4ed098f131c533c549058d2996071849f030e07a40ef4a538952127c5294a5794ae1422531c459006200cc0dc4a6180d213b4263850901ed297e0748a5094bb13e42ce84d694b7127c24d805114b528460298a108b0716cc28ac5a50b05133e28a8069099e13d252dc18d02b12966084812294af167427648a1893a126c15a82b11137226c51488a094ab00cc0c8810b0261294e037808d03d6077a4f1c46f0966278c2434a51893e1274063c04f018d279e23789e6949f127c24d81950882166603f81de8227044c23244d389a61662526c0a10371292e23784b4948303c452081de949311f424b4a3b88fa28ea523c0a10625291650a801c9487043408e4a4181020de2245c467091528fe1ae84ae947b11ec1958a3b897e125a2abc5950aad15862d8856094731034249455d8b62157251bc1af034e020a51ac18b02ad28ce1ae828d053528c608681c2945f070c516c051021a06340ab4a2980a60aec0fe829291b728a4470824511b528ae25e849894532374471824911b106860d085118a22167429241c3893e070a513c06d00e20dda46ec25904862372512c035046211fc1174a23800e001400082a904860bd410e80991443150450fc58909fd28761188a1b878e0f3c2324a1980ee01ec00e4a17894e15dc2ca85a6942b043c2324a13806a0aec1174a11857a0a4a507c47b06e12836222844d0312282e162808294130d7c14f4a0781ca0dca502c2a70595280e0fc81fb08c915a62ce856894030d7c15149ff805e023402049fd843a27ee163853b0b3a152218ac11700390c3e18a845d061d0dd625484ab07190dc61ba807f06e127e625381e30b46169429749f7823200724fac33b13e7129c2b089f18b6216824f7c11102a927b62338489075a27ae2c885758b4a15d24f4c35f095d279e24489e58966278e2c789e18b6216ba4efc4bd0662125a243c467090d) (ReplayFast.packedGroup 6 0x110422683e7079620b40bc886082db02ec03d81290172049e05980270952126c24f819503be11040f0844d07760f9c1e5882d10c204cc0934129893a02cc255849b0862062401a8a2902da013414f40b980f602e409481471509052601c80070439051e254849b0e9104a605c8a85025202e424e807b0936117c0d182af028e09044148053052607dc448414780f602e409480bb093a02cc1bd82eb032a117c05980270936127c22083bb10ca21fc0a381df026608840f0814888bf21940bc887e834704a405c80bb093a02cc03d837b05d6009c24d849f032a077c22081e10776051c432887f044a04cc0a4c543034614b4293414783da07cc22f889c8213064c08441298172127405d80b300f60dec1758a85048e009c0ca8108817302e444440d1816206cc41740b981a20614059849d017601ec1bb8839157e0dec1758047004e0aa41238109111e02e44388a6502fe21540d980d3151220f205cc02700f602ec24e80b306f60bac12382a901710426154849b08820eec0a340d1843601ec05d8047004e10c444782b701a20524084853f0b1a13c403480d30251042615b821b093a02cc1bd82eb004e04240f681f308be1464414822288bf127424d828180a60a4a0a4c18110c9042615b849d01660dec1758027044a0efc43240d1843601ec218888f056e011c013824701a204240a483bf050205fc532806901a621320a4c02700f602ec24e80b306f60bac10d8431111e091c0a442818436127424d849f0a320efc029829310b6006c5574149856e051e4fd822282130adc53440d1848e086c03d8431111e0adc24e80bb01660dec1758027017307cc4fe407b81760b04442888901760af444380b901a202ec162888f021205fc12382c1054a020403d8047004e10540a38131020e131c0a44147893e126c123873908be116420383da81730a9402380bb058a223c084817f004e02e403484ed0b3a152414040d18176042415e80d1110e02ec16284590582117c1f2888f0936127c20a8761077e217a068c0bb058a223c084817f054a011c01380b900d213c42c6851301a2217a084c0bb058a12a4225850301760b1444782bd054a020403b80470166009c425884f104a042442d8a650302051c42484d0909f12ac02a829e9097126c24f887102b206ac0ef482595762092218c45f08b2126c21848438952126c15680bd0e93064c3a4484184a60b1a41cc053093a126c14981f7002a06140418089140120c60c98a8a9053091c44e474988820f3422644318312110422183e082db12ac24e84a905820dec1bb808305fa023c1c64147877e146c43941258952126c0c7844107961132084c18302d902ee44581470572011c06d80bb024a223c0bf802700d213b42ce854902122222094ca6510ad042624d849d14520a0444240d182120efc09440bb893612740928a29028e0ae406d80470166116424f8461111e034455f80bb0322077c54281b303c229944198317109e024c17b8aad013a02dc218874881a303440c680d1024a126c029882881a3051c43c885b030202ec06888729057007c02d4829893e29ba398c1330a21146e153802703e6091c10f45118a22296227fca63146d051e445819509360494029849d057e12ac14981f70546005400d80b309521104041805f011211341ff811c824b0ce444340d1808e091c53640b595162252059ca5f01e2049455f80b309fe223c0bf886a816713fc09280b3028e03b444780e9024a2afc53c80d1004e01a4277859f0a8e02d424e849b0a361cc451488290022024c141883c90531cc428d849b093a28a40748125157e29e4068802700d213c42c684fd09de167c2a384ed0b3a135c05a883711560bac4148283110d20a603f8079004e07b4003822f047200e2398c0b31109146e0928503957e21aa05ac0e301e202cc0748125157e29e406880270176051c07684ff111e05fc03484f10b1a13f405a8123956e210205ac0b5024a2afc05980bb01d203b427f888f02fe051c53c80d1093a126c19c812314522154530883c824702cc0748125157e29e4068885314c220ea05ac0e9024a2afc53c80b3028e034401380bb09fe223c0bf806909de167c28d849d093602dc05a8123112d02d60748125157e29e441880b3028e034401380bb01da13fc447817f00d213c42c684fd093a126c19c80b5145221540648061105102d605a80d110760d8c45544ff824a02cc03f807d151622120a3c07f00fa127424d81470572225c4568882828f2a2c44b82ab1129048e42c8a290192227c4158415024605740a340bd893a126c44d40bb94fa0ce443a40b394be1274059849b093e02ec3a880ed1086086c22f8459111e10bc3a78a9507b6101c0498731048e20fa05dc0f101da212c42180e9024a2afc53c80d1004e223c41c806902fe13fc0498832816702cc076884b108603a40928abf14f2034401380bb017a01a4078821b093a116424d8461062e2b2444740bd81da03a40928abf14f20344277859f0a0602f40498836817703b4425884301d2049455f8a7901a2009c05d88a100d203c427fc125157e034403f8073004e127424d888f02fe20cc43a82f7067222ac43884ff052616240f681f70a820874120886c914303c441cc4f10b1a13f40688027156e03b4425812500fe01f403c8073093a126c4208339107a)) (q (ReplayFast.packedGroup 6 0x11ac171448988ce1222246c46709190b8623582e0876311a41d843ab88d20eaa1d6c4690759146e2ca85768953169425445198b4a1482282c5a50a09144e2c6855e8a231674422450d8b3a1512283c5350a65140e29a852a89ff15c42b244fd8ae2156a27cc5710a0d13de2c5858689e7162c2be44f18b1615e2277c5b10b0113b6296855089a315bc2bf44cf8b1215b2264c5890a19004e2cf8012898f167c29c44a78b5a129a255c5ab094d12a62d184a6884b168425344238b52129a210c5a7094d004e2648012883f024c0148a7286a3014451a434f897628e21a6c49b084104c6019813082b701440ad415580a205520abc05102ad0d2e02889ee859712741a642b989361092141c49d069d08de24e8350846b12741a54231806a08c2119c49b084508be24d841e8187013c06140c1809e0302062c04f0189088601a8232835b00d411a41a3806a08ba0cfc1fd142505e6015882282db0e9400e4159898a27a20a4c5490595050e01a8236824f03941bd412581c21164091c0a50371042626384f881c300ac41040d1854e0b1a05ec0e1010502ee085811c816b08ac1894041805e0102059c32f071901ee27b805a805700ac52f40698a76135a015c0bd016a01a405980bb09360a94032807b008e127424f887f028e2194099802b0d3e050436840bb817621fa05ec0b300d2127424d88a7056e0acc44a8a29113902ce05a80b3150902ee439818d017902ce05d8069016a03440bb80b3008e21940d98147107e048c084809301b2218a059c0bb01a205dc059849f032a077c0f080270e6103460ca80bb00d202f6059849f03be0784013849b10e601445548a5b02b621940ae8107026605e40cf40bb816a21ea034c0b500d20a9403382a9055a0a9c05e8843024d01a605a84a9089602ec05a80690506051a034c0b501a201a40938a5102f204944304069808e009c16282c310c2225c099817901b627c403484f310dd034643e82c3024a20c4093814910d102ee05a84a9089602ec12380b500f61274254849b085a0654220844d080e0ffc20283e70f5a1ec423489e6817702d4254844b01760b1406881b314f5034615f82c501762afc123821b016a01ec013849d08b2126c24f846103660c5c0ac80d102ee05b43f481430e8505b644082f71069056610d887510e220cc0f9884705ee1404561821c817702d4254844b010202d40598027093e0b1405d806301b6219c44081df026607840ac851110e9056604080770936127c0ad8159020e05740cf40bb816a02ec09f80d114a205260be885c81a3011c0a440bb893e020405981df03c201dc05a8047093629bc013886910b605e40998524816b02cc05d818501a20a940b681ad016a0ae444782b3034506b60b682a5055e0ad40d1c49d1146227441c837682db0a9424e82a9055a0a9c0d680bd06ee20c441c889282470b0c44a40d181a22222084c2c51145034605d810914ca0342084c16d01762afc02380b3095612742548a650366042426781a3111e048c1bd837705d60882091c047004e21d4091817f1505042605d816d008e009c12384d1099e0424447817f14d50426084888a899f134405d80b3030a127c0ef8a6502da01ec255849d0952126c1b08389099e13fc0d5861902821772084c2470166009c24e837b05d60422266c04d00a60a7a0b6c0bb157e299406881b302da0a0c266888e8247009c09144cd808e009c435817f00d213c42c684fd156e20da141c2c3110905b605d80b3030a127c0d981df03c229940688abf00f6011c01384cd111e05b444582bd09a205fc03484ed09de16742cf85090a8e0a0c07c8854850707cc14144d18a0602ea0b6c247043601ec023802708b211841b084d1062e05fc03484f10b1a14fc53f849d093605b2266c2c5111602ec0d982c514ca12a4255838901a22afc03d8047004e127424d84d1099a01a426781431005133e24e849f0e95133615f80bb03662994068802709e2163427e84cf107a024c26644cf89de167c2a3807b008e133a268c46108b2086c18b84a909560e2424e883305ee1f92267c1f304f905b63f4842f044502ee0598459037202ec152816d09a210c454684ce89a3223c15c82b7153105b615282a902da06b205dc0bb093e061c05981df14ca01ec255849d095205b41c4861509fd03d623389e68177299405d80d310a102ee05d888f10be02cc0c3849f03be07845328047004e060403484ed0b3a2144284882701e902ee4448a65058a134416180bb1109134606d80d310b102ee42f82bf00ee127c0c380b303be011c0a4817d09a2221c0f980bb0a35134624d849f077a110c0d5815910ed02ee03d8047017505261238148899f0a9424e849b086228a445182b11139117e29e82ff8b3e151a149c0510306020a0d6c49d09360aac15384ce8293009c5354129835a020a05dc53d0b3e151c13e40b9804e052203dc49b00f604a405c8191150a11041e68a8e81730a4c05c849d017602cc03d837706f6299425584a9112a0bf41c64293817201ec09481a3150a01ec05d849d01660dec1bb80b90252068c44782ad157e0bac02384ab095229940d980d104430e3417e886f107605fc54441a390622212094c0bb016601ec2548129089605b624e837706f612ac22c84a914ca0e3417f81b8825302e403d80bb0952126c094816d02ea) (ReplayFast.packedGroup 6 0xc4459803311760c6401284910302187a03cc015006a0d7c1ae829500f2184c29f89970b8a24ca309c02f06ba01e414a835f119622dc2e2c3390c2514fe11c824706ff093429f89ae830306044f142e5806a0dfc172824b048e26aa172c99b04b62662120c24b048e09344ed4015802a0d7c172801509820902172c2e506fd0ece4108aa486ff00d401788c9119e090c46642e585ca00bc4688015005e0df41bf80e1095d0ba61aa888685cb00ac00a8a89006a267412389ac848300ac257401594a2187c53c82e50632005430e83ef08e2121c2c885550766090418c85fd05d20d642e243b394a2187c00a861d07de0b9418c8471090e163c4f08a79006600bc45d83bf09610056172831914f2294430f8239006a00cc00a88e107ce235c19a821908fe0ecc1f2842d13c5235e53c82e511ae00bc4e1c8c704762332470c8d714a2187c11c802f11a62a2c19a48d794a208e401a801511ae29fc19a8a390431235e11c801511ae0ffc10c48d7848e114601a8a7c85cb29e4528861f005e17f419089c305ca235c11d88e085cb294430f85fd064200bc4e18035040e14ac24685910b1e15544f0845105c9270e528861f0bfa0c8453c8239048e09344e1853f13b5270e1208247138529e65468035005e232452d8a7895170fbc5454a8d94f208e401a802f1192097429f899e84bf097c12d825d13a1097e4e5825f13992a2e1fa861d1472186a0c0c3bf03022a5c549822500220272544c37d06fe12ba542c5411526287c54b800b01312a0e1c9842707590f8e231845b06250eae1c883aa87bf0f8c22d83de94ff29fc12b8241133d29fe4c7824d132929f64cc8a7b8482264229fc0150a7d29e601a899894730ffc23f8a3894e711bc2584a6f851a08ba228c451096929b60f9827c94d30364544407980f2030a457c02f008a012c45782971195299652d88c88027004c01c4a61806a00bc464824511a50ec621583b094b7091c129898e94b30b4c1704a3f893a28fa528c033006211f40dc45bb83c6141c2dd4a39806a00cc51ac39707c128ae26e8541048e02e250ec1ef047a0872509c2c70aa315442a64a0b858608c24fec07100de11024f8c0d9012602624f7c2db040b0814232436f86ba0a1c1b749e7810a010246ec42309ee105a46dc5910aea0eaa456c49f095d22ae2418464911f082441dc39307550c5e0508483111e0b6411a883b062d226e1cb889a8427084c00e48a78856072c0ce8168914725444ac841512c5228623c84bf0929227e4b788fb02be25f244ec05300a2116c15c489b88060ee244bc35f0999224e08181ea912312a42c8848c911f0ca418847498e921082445c07700e6014c027887d06f20a0a444c3930759221e16a82e2910b13dc20c4883809a01440d58172910302dc0a0892c90ff27fc0f5487d80a6013c43dc2d9046d21e600f803915721492269c4d305c5155e2ab842090ef062c088813090eb0614439411588ca04540e14873821604c22cec1f50b3921c602582b10a2121be09c896090db03a40e080c090d711d4259486981c6020a433c08f01ca020a432c99304a626aa431c2c3035921860c1816b02ab04340aa485d93d612221d7c393075d01a6034821c90b72a8c19e4859867209f242ac1870361214e2b7803890a301440c680828027004c26c484f8742120423241a98352017c0b9484d85fa212e16081ac90770aec41d484981aa2a0c04d4847866228aa422c3910759210e23e8409107f12ec24a483d835607aa41dc1fd046120e625d8834906f12ec25744bd897a12ba41ac49b095d20ce21684b29063102c1dc482f8142120c18b482d89820e32415c42309ee106a414c35b093a13042574827873208ba412c35d051a08d22abc55705c5208e237848b104311bc26a858e8fd311bc24547e5898612ba0d2c39d07360072094c1a502510cfe1aa833e8f5b05441a64761821a055a3a4c59309151d0e26284ae867f0b5419f473986ba08da398c1f504c2068a368c28103ee280230cc4e50a791776010813904ae00ea2d8c39f045d01ee011807a80d301a401c436f86de0b6411a4345868a030a1c5c32f070f0e2c25683868b5b037c06045ab83ea0c2c2b645a98046016a2d3c0f106f105b61d3816c87a70f4c1eb84648b4b08040ff84648b470d7c14d45a185aa0cea2cfc2c10285167613182308b2b0aac288458b803e162a2c6c03101da020a2c5c0c900b116261cc83b8817b00c405e455f8abe00e22c3c1d50105160607885768aff07bc10e457d8872020a2bcca03043115de0ca8a0a8ae30e6415c456f958e0b1a2b6c2c103451596078837a8abf136427280588ab701bc03681de8aa3136c01d454784b60b222a2c1ef043d052628881488a87285c1d7453f876e086229cc09301a6139c54080968a6b07d410c405780ae2b3427444a7894e141c0f240db81b61442164c2ad0591126625d849880f7011403d4533806a2872296c2ab059914ae1f388da8a4f03544554525808a20aa290c25b11b900ee013803a8073009c01c403d804e00f21d7c469075d016e022805a828b01240a2421f805a087a02bc04500ad09fe025827e843b00b410e4225805a0892111c02d044502660148098813700a404d40978052025a13ec04b04f90166022805880bb011402e42e588d60b92174c46b05d10b9e23582e685c7))) (q (q (ReplayFast.packedGroup 6 0xd842fe860706ca0bdc0a4890e8bbf0bdc03445c59672161c56389b91672187400a85f504ea102c30d839108e2161c2ef842b13d909d659c861d08e2161c51c8b390b0e09d42e285fc915f130c0d584468bfb00542fa80350062239213ac0150bea09d44e1861a84eb181c59c861d090a09d445785fc84eb00542fa8035005e09d22fec555040e22dc2508a590bf9270e01a802f13852ce601a802f002a2ce42fa83f71386186a59dc5910aaa296259cc035006600542fa840707be2b1e21680f4915f0bac457861e882f109c20b4419884e106233fc67f158d20ee213883a8aef03c42bb49df88fa277a265c02909952a160148a849457094c293c021007101a65158247143e149c008800500d129a60238a68958b11a4562427784560ca413b4b3788d212a259ac3a1034506260c48866955b2ab42224b33809e014c11b4b3185620ce45364b0b88de2c2a597c2d505cd2cb607881de87c312041f04b2b95a62012573c48315cd2ca608587ca964f05040b24b25886e0d32591c45309692c864fe8448963b014c58e41b1893a06c2455c39b042a0ee20d8c2d91155020604081b090ab156c42a41b180e206c258fc02300b12c760fb801c95d31ccc190873e831b06340ad4145882a0512570cae9115525ee0e58ae0919f233c4bd813312b92c0e0368b02961711dc5854b1b8f962c660c88130962f06542204b15858208c22ccc0810b312c4e18c830f15b92246233889083cb07140f248c985120a6a09dc19d02750916122825d11912c4607780ae961f064c098448b88de122a526c8d312fa04cc4b047cb890629323e1c7c306c61f2a462c0e506f11b4607181de826b04d44a981371189161e2ea83f10c3904d609a8139117511462288a7283a7074c2c3428594121b441428a108f8f1f1c190831d0f4d1f1e3ce831f0f8d2c360548272961711d43fd44178726105a579c407064a2bca584c48107b92c1e197882c8ac30c94416432d88fa0cb2212c56108492c1617f854a960701c41bd4b0186c20602564c1cb15912bfe2618a3703d52bf623f846511c30e844704ad595aa007257dc3630e152be61b1882095ef006c08e4af58726109c57a4889884e222257ac3f713d92bce115827095e314642974aef85b6213a393c42b084e1c9a269c4d3091916162c2841895db0fa41fb86d48e33109c38c49eb8856109c3844889890e27ac444485b88ee0b5c1b1858390b612d225bc4190b0612da202c4bb08fa1012150c20705412b0656082ff11ad13de27b84198726106208ac49f022a0952442c42307262212575c2bd06e529862348a6093cb01c41bc448b93ca122a574c2db13ed2b9e16d846489ab13542a94ae584f6081c14d45618ac20cf20c1c10d030529fe1158a7e95c70d842584ae1833a078a56fc28705352b765708adf15b92b863e187d9063e1e6256fc31d06421e8256ec7b706361fc23a4c4670e912a1e03883728307060c0ab45bb80522a1a259c5bb09652b6e1b18a7295b30f841ee8ad78586068a348c69108561912559c19d15652b5624083a308c92b4e1b187f095a320141ab868e84ab070c0c681568493096412a824913791fae1b187ea959f27ac2434acd872e0ffc1dc4acb884e10a43204ab9884e2ae2564c19d13f12a362178a8d0b0621aa563c7cb06ae19b242ec42710ba20ea562c42b095119fe1ac83550cfd2aee0798386896310bc23a84b083bb070c0ee80c2957310a43794ab7857e1112557c35f07092a7e1c88471153d2ab6562844c955312040dc4aa381121122202c4050929223e1fa888e869f101c222432d865a0d3a54cc42d089508161018204952b12ec2048444951f0c743f54a8d872a10bc20b4a8b880e0f7a544c2bf089529fe23f83da8ceb0c7433a4a7d88de11d440d47ef863a1fba53cc0e9018529861c98427142f285c1d648dd8726109c46e46d987f60fbc36c45af88ee0d8c2d745858b0a146c41d49f385b600722dac0a111c90cfe4f9833e88a311442da489b842e226a51cc591091127be4f782808483090412f486590ca233a505c2bf11b513de27b85b70965270e205821704e926e60d588da935b12a44d3c591154921260148848933b11bc4f6482b88d220aa082c0df020920ae2138393105522de1f488b6862f0b6418b4577809a15da447c427111d265e260844c91af0a9c46b483d81d6221a1d7c4c310790d2e21383ae868b03ac1a2418b83160d2a4b6c2c105fa1cc2472c329061d238e1f6842b108914ae16280f106ed1486241848104410906120852a84bf0904471852111c90906120825e9267120c18581b88aef00bc042857691c30e8c00e48db8986112a46bc1f104f90d461e58a0a822304441a848d1874a0a2c1174185830a04c245bc4710722236c24448af8bfa0c7430342e186aa0b541704887868e030a309c0d50139184619b827c8b8b0d841d9453f83ca124629884518b262a921bfc9b9134e10544b642e581ba0bdc04c429586ba0a7a03cc4c113d1005603c8015006a00bc4e188c8830313041c440798302094c03c41818302005401a898e8303091c03cc451002b00bc11c8a8d002a0dfc4664015802a2a3415a8079005e0b941b080330062091c1228a61117622cc45780ab01ba0bdc14a838909220c6401283270302184214ac02f01c200c445982f701ba22bc15a84af005e) (ReplayFast.packedGroup 6 0x150450f85e1083e250231cc2230c720bd44ec4539920624f4064853900b92dee03a8873113602ea5bcc0d505520034265809312812dde017810b090204c403a8b75842200725b9c0a512352dc60548946870b0e340728384961b2c34416492d925a0262553c467154d18662bf86190b51036e02380da96df0bc44f84871854e21c45334b6d83d603fc4344b23805e0072188c2d906212a8610888c8944328844f84033821600cc02885f888bf29b422f8034903b13041af844d053e0224393ca77053d1c8e3938723085220722dcc28d0b61114e22985908acf022c020450388e20fc424444ff8ace13fc28185b91645061e0ef81871541052e0a5823296d7109c4b8409d85660272229c55505d106fe22981be96472c8c0df486b93c221aa5b4c7d3084e1f5a5b3c777085e1de2544c3691359034e0698a88816b11fc05a4839856a20e25b2c0d50135175614485d4911f10a4447486f826621ba536c2af14d911661af84588aff0aa42bf4b5188fe2d4201dc01f0075287624d8a1c81cf039c06344f7884e13da25bc427096d06fe0e281be91930d7446440b386be02ca2c2c4270b092b7e1ae8ade8db30fd436c4aeb868e2baa557c2b111ae2c14420434181d60d02508c3471421063e0c7841d0ec1117622e81b894cb29944cc49ad89822aba2abc46b0aad10961ab80b7084925c623389ac871313041af838891fb25c447e815f12fd2d8e213842b0ded243e10b88308323243c2264113837206440894833871e113c419834c96c305b415c4b5f898620d2034c2a900d12d7606a80f68c93192431b81c50c6919260e581c70c912d6e2d281a296b30a8c1ae828105392166158885895ab213c56a40df81be030a3a1c4c1106902d619480b488b311643a14b57874e2d0217cc42705f115f626181ab089910ee21d857c96ab12b41514b5381420c9c3e5812d003a0b6c116831296a30e8411683da946b08ac51a4b4f872e2b825a6c10107152d2e0e681c50c99199e1ac866695d703ac5754b3980662ce25a4c3f70d8d2d1e0e58ac4968b054415c4b43874e054c5a0c28d05712cfe34783590fb12cf6256829a90d306544344b3b853a28a41ae82a29673042c2fc4b2983ea068a1a0c3410185154601082530aa12a1643a8a5d87fe02ea089c1130261283e0bd8a968bb31304222400d8552035412182f5141e00342ec4a0f8486283a526c0d50291283e06a82f5141d1516154823b0a890d460fa835090e3035c438415b883a056a523ca2b09c213b442045fb81ae17ea0a2c17f0289283e542821c9397136c515421f8072001c10f457f847615fa496ca5d0079229e2808ac304452206510809a90730bdc11140bd811e02f23fdc2a703e209fa31cc1f3043d185e01f80908bf70aac53545f9940600722f8c2650081179e175809881732a4c26d80b886a3098c1a8430186020bec23245518aa203422f0c0d505ea026a2dec2a90b79176e3fd83f70d950f1621b83c48bb3027454285cf802208722b2c0e9038512be07e8386826b04d4526449386ee222c041447b8976126c25784450b9e124c23d84390bb20d6c2b245d98976126c25785cf09260d7450745d38196229a2e8c1cb039a18e22e7c5cb06ba20e22e6c2511395172e198832b06e117061af84bc8b7f16fc2f385cd148e0fec2e885e70b82046c2ed45c1964a17e22dfc5e714a20ea42e98051009e17042ec85bf1102173a2e0c5e714a2174452383fb0b9617042f045cb8bce270c59285fa8b83291c1fd81410bce174c028804f125a02dc2e085ca8ba3291c1f885e707de2c942e845e7959e005c2f845e18bc2226c2f345c1913617022edc89b0bb517c6441811c8ba7291c2f885d28c1717fc18e860a8be30d7444b888a8ba72ca430b8b250be20fec2e94b29948e0fdc2e945cb948e16fc1f885ca964f0b4c18e82e28b9b046c2e645c78b8e0d6444b85fe8b8f225c2e345d98bb2270c2eb4b2580a6013410b829c91bb11a446e4a59809a01440b94a4794b2291a567c07500e629440ef4a5988fa296241fc47d107d2b1e029805105712a2606480f694b30f9c41f4a5180a2013c0e14a47912e18822eac2dd0e72175411a4a39959e20ea30ec3f50c391cf639e835706aa192a39ec64d06b21cf250ec49f093a1d424e1c05100a615c2192c32506d20e1229bc53b0a6d243e0c4844491b30e7c1a648b782a2054c08e48b585fa067a447c1c7164d05360a681c283130b140c44885804e00a401688b48c3f120c523461d911e0c84567461b873e2c92303c4370b61056e0c7815a8bfb11ac1ac84a8827304e401e45f583e60abc10f45eb803e00e22eac0eb0181171615682b71201050e15d81fd028516f612182c68b0f0a3439c44d3814202ba21ac2d3063a134a219cb2916350f161cf83dc87872a2421c822e877f0d5c1d6c1c909510d961c984f107590be6234888484eb0c7459d87e882430aa417a8a1c806b0abc0f9821c80630e641a6402585a60be200ac5d5002a294430f40159672187401881210b0e11c42e284890b36141c2c789e10bd600542fa82750816186c1c885bd01ea10cc25a83bf06c217f43038365004a078c25189ec804b00d401780250266144453388d8806300542fa82750816186c59c85870c3a11c4244858f13c2165c27983910b7a00cc018802507860f1415b8435096a)) (q (ReplayFast.packedGroup 6 0xd841c445d1898a224a2e6c42d06c2026a111c2230cca0d641ab8796844b08942d845c587e21ee220cc1410831005600a88f68b77005445245a9802a25122c3c0151205160600a88a68a8b00545b6453d802a29120c8c015032114de00a8b608a3b00545a944fb802a2d3a27ac01513e5138e00a88e08997005457e4493802a2b5221dc0150875118600a85f887d7005443441a5802a06921eac0150925062600a81888757005458e4375802a2b820e9c01503a50c5600a8afe842700541094293802a0a4a189c01510cd0ade00a88508253005409442b3802a1602140c015146d09c600a8a0c84df005418a426d802a27da041c0150105007600a801c847f174432a81cf0dd108960cf83e481830304141422386aa199a107c3f707d21aea0fcc01507320a3415c8153114a00542c3828d03822d820b6c01502d907b617b87a08027008400940c78382031a0c2c12d161105fe261844c82e70fb41d5414786b61d0a0a2c4ad089504461ac8274818b1304225409b94de118c4124015802a298c03c409782a6070a03dc07b012e206c1fc87be812f0fcc1f687ba80f71afc36d83eb0db901ce385831d0e09018e4db899f056a267c4a389af1236177c4694033882a25e2017c35b05bd002e0858073008201bc439800b090201ac017801d14a61692007c00f132608fc2e6400b80e6010408589ff00e2002c0a3806b00de21cc1ea817e801f271c4e8823b13b5002e0858073008201bc4398481077601c4036806b13fe159c4f3802f04de0f24019809b00f60c640528313001600b40078243012e018c062890911d201142fd891f11ee0dea062c2430a8a2a4c2a682c880c723b40318920812f0aa412182f513f6088a007c06b06320c4c24083bb00e201b4007890b1292215c11e8839129e0de44ef81ec801f01ac18c8313090201c4036800f06f2277c1ba81ec801f0c641c3800f05de0ad43d08609047a212448e400f924e277448382f5056e0114424400b80e6010400589cf112a00bc037887300d609bc1e4800f056607e44e4400f805e01cc020806f10e601ac085826f014a002c49185671296035401983c9090216ec0c2893a801700bc039804100de21cc035826f00f602944f389ff0902026c0198567001e23ac478890511fe00a406a85c5049e0b242a68549150214440058096801f003c0528918801f01cc085804100de21cc240802f00d609bc1e480330ace003c4a680c5030a24a2007c9a1006603540148045055a132c2dd851109ea003c27185090a3a01cc4f389ff008201bc4398481005e01ac13783c901360514088815d0b52263a0a2c073008201bc439802f00d6042c13783c9090227fc2b389e7030a294c0fc892f0c7224e40af814480f701ec056899a80f701cc020806f10e600bc035826f13ce27fc240809b00f602b44d5409b876e02ec0b9857880f701cc4f3807b015a23e203dc073008201bc43983bb00c602b44c940638a8a018c29e83a909ca02ec0ae85a880c7008c11d81ef0a8a14dc107403380e627fc04d803300c605ec05689d280c702b44c3403380e627fc04d84fb008201bc439802f00d609bc1e4811100e201b42b389e7044a042c18c8095062613ec0ae8abf00ce018c13783c909020eec019890311ee030c1bd807b139e2704127826c80f70c641c3817b00f624c44c189811312093c19c87aa844b026c03989ff014a24940bd891483f3042c039804100de21cc240827083db0c6403588f7128a118456e411180e601040858a53017601bc4398481022209c4413409b805e01cc020806f10e601ac085826f01362afc1e4817f8902279c2328b2304e207e414e409b80e60104037887313fe236404d81ed02fe05ec056896883db07b40bb80ad12ed07b6056898c813701cc020806f10e60f240858481077601c403589ff005e026c0f680a5122605dc48b41ed80e627fc0bf817b0366244204dc06700c60bd404d85011586089411181ed03e6090c47b828113ae05fc4ba44fb89f6262c0bf896689f705dc0bd897284db1864049841f04da13ec4e0890509ca16a230cc93f126e1864477407380e6042c2038b189073037417b8881107116ee02385ba84e3014c23282031645061602780e911ee030a062c2ad008e03642dd407b80f626f2039c185015a0314085802f120201cc138490182160314056802f120209c600e822704e12406054889b01760ebc5288ab514b1216e05b885a88c32c0c1c3407b8052261448089c9129605ec15980d500f50c4e241831307c611844a249d588d211ac3ef48f5854e0b1c555805a80930124022804b11e92516573801c8c330bd430c4941809a014c14e41858216061249ec1cd14c1240e0298899003923de24e88a508c9229e4f980b4914b0b7400e48998406213a0b9cabf02e5025e06a8096830b0614587844884db09b404b4639928a24c406988f68bc30c74363426f8902042c1ed83a100390316085826f018a16fc0178b748a730b141bd426d85ea229a062cb7316e209b41328239021600bc58e8539093e12744528899018a0aa458c83bb0bc114e6017810b163a2dcc5b8826d04ca08e45bb85f9009e01d443983bb0a7227344ea82af0bc114e629c8043009e2dcc5b8826d04ca2de44cf453980ea21cc1dd804d009e2dcc5b8826d04ca08e403385e10a7205745bd45e18c72) (ReplayFast.packedGroup 6 0x2b741c68b17058a0e1a092c1b5093205e44da807b02320ee2074c1a7035e18640da81b315ba05e4074843d024a163412085f681d30f7c07487928093012409b81ed054a0afc58b42a5875e0e6c40e41ed80920e6c2ec413787360ebc26181eb009204dc222843d024a10c403c412595ae0f5c09285a4826f21d405d8acd0e0e2072024c0a7098607ac03081af075e28b41cd81e1066a228443a83eb0d6e17dc222886305662c5c15f8885054a0124031813703da22e445988c101aa05f452b41ed917a22c40f688be826f04dc4ab8943121a257c4ad82f700d10fae261839b114209141d1c86308890e6e2618567091e0e6c2e8833515ba0e8c46783eb0266219435b43eb898607ac07f811b07d6103c21e89b88747042c58c83ff079a26e408e439b8cbe06ac09981a70ec20e8c221848f0d72029c05181b50736067c0928b5b0b4a01dc160853d070e0b7c56e87b5066e10544d986f713262abc4d2439b83561ae405381b50cbe04cc030848f140206ac09983a300c2110c56e85f702f20e6c23183e5081e1bd4136439b942a119429e839b02391ae60f481ab0266018424780af14020cd232fc1ab0266197c0cf86b88f2f2b74432465f83561b6c099c3b70f3500ce01981330cbd00ce4b2803312fd123e261848f14910fae44183eb1371123e204848f0f2e02ac1d7431b8f8e1ff43f1831b0f811e863ce84350f811e6e57b821885af072416b479781760f3e05381b883070f3c5ad416b82d6060a3c9c5a514322d6a383c3ab03ee046410c45678ace21fa37ac2030539105646188e7082a237a12bc2570dea097412888c68deb234c1298994848b091437a46db94ca1b6c53d88cc8def26c44d1841512d51bd646989af048e267a379c35906aa1a1a36dca5b0476231a12bc9af119a095c4c8438586be13044d685a3070a2a420c8c4c1135a1864203819089630e5421784b105de0f0232bc775063a1dfa316c62f06aa18b228ac65706ae1dc220bc5750a2a20ec57284168cdf1e843e683570cdd1a2e345835710011a363eb83590d191a6611389708c930d8455d43f586b21922080c3270c322a244d6810114ee0a1210ac215038a0fd2344c16f0539197e46588d5082a230218ac3150f3519261aa8658824f0d7c260832f01660a6c4d682bd024d100e455826c842b1a64378420f842a232203dc20f00f50e8e0d58a84830b100c324415989360562074c3a30309031e07480c68bab0d742ea451d88ce275223fc47f0a39165606b85948ca3130445646458c8a1bdc0e786608c8b072c0e686448c83127443e82d9099518c634481cf0e3510962128651039e1b92212c1c70392190216bc2d706c61092314c7d506b21a2a05fc0bf01e20a0a30bc0ff035e185a313ca8f0fa5084e109883087c30f84318865c863f0c7c31481cb0c4d190e36d86430396197a36dc1cd039e1bd236cc71b0852204a35cc06105391a660e3872a8d232d8c55c87928ceb2b2c348466d93d61c1c21487dc8c9311fc51a43218db61f4a126c3210d85091612288cd049a2662318c1cf0de50c861ac8630863f073c0e68698862b0c7c19087c483ab07540e980ff062917e610382748bc3178436145c5949e01e22dac77d063a1dca257c6750cd9118653b806116410ee62df83e7034a11841dc443f84da0e6c1ba43e396b22adc14e4227844e0f8c10a85bf04d90fc652a81b887c7089c1f383b90b7e06921f0c1cb039a19021b5c49f00f1089e1b58227041e0cbc295436b844e2bb41b543db8c9220e40e481cf0dbd0dae1b586d287431fac3ff438d898611121b5c3f11021083e36c820f0db2171435c427780da2792113c3a104ee089c07885bf06d610f41c6436b81e20f9c1b5822907b60f821b5c5bf06d604bc1f1438d887e0dae1bc837b0106130419781010719089e1d0827706d6089c1d0827706d61e5c1f1c4810b7e0f9c27183dc844f089c3cb83db825a12041f3888107b5089e096822711290dae1f383e309820dac21e844487c70f8c36183f70fa5122e3e18a7287c72a3c18e8b4886d716fc1f384c1065e2d3422284af07c509de24083e70456028413b836a87eb072c37143a18bf20e8421685b509150e862fc8849074212741b883f4874312041f38893025a22541d085a507b522562df801c912712042df83e707be0f742d283a300390fd624283350b6a12741fa88a8909317e42da8797109122062df83fb8742007211bc37901d608da1fac60907f60fd4369486986ba219e2dd823490af0f7c1ee82c1166921462bc829a8b6b16d442883f70f371e8c18e879a90a31acc18e86b090930f9c2ec4839839a19222fcc5f90f2e0f9c5a885bf0f9604b400e45f98bf212042df851c8bf316d42fc87b28b6b0fec1fa83210d8914ae26085bf07ce26b40c88618888f12b422343e3887e020a1f0c43d04520f7a1b5c329016a16d41f182d90a560f6a13bc0a10b7e0f9c05a822b08c616d41f0836d06d604bc041803f04ed1eae0ce8ab0898b131408180b2871b0d6c1c647a186b20d543404797885a122a385c5bb09251ba60ec80828db70d64344469b839a17f216dc2db0995195634d86550c55199e1488b448ccb130c51f45df81e6177a32ac1cf158918e64f086391495186626086188c730d844d6461986be0e321b2c42706c918263d583630f4117e61fb86b68bbf)))) (q (q (q (ReplayFast.packedGroup 6 0x6fc3468377085e18a433f849d06a620dc59f85c7049a2bd419083ff08050dde33f849d06a620dc3008b3e837f19fc24e8353106e2cfc23c809a837b163c4f08a4b0b9a18020b1c3610969058624887aa81e3205c078836b0ec503c636e85ef0f2a071434a80f10e4a1eac0ce852f0a3214a4447881f0b8a10ac40d839902c2058c09f8031168210b440684b3016e06fa0b0c0f10e4a17bc3ca86950dba1eac2978529102e171425081c50aaa01540b08a01037a081c22b83768b8b17bc3ca869b0fc103c640b84c101e217bc2e240f188960dac26085ef01e201fc0c340f18c4a04a407886250252038c1c445ef8a2a205a1e6c399121e01220c9c3cd032621ca2d8c4db0bd516260fa85888a63032447d4503852a28245134479885a1802231c601085a1006468826e87bb029c467436386c6047a124c479080104ee09d842d049218043df4249827610b412486010f75092609d842d023e11dc03d8391049211444f68363084e1ebc41487b48493111c3e0413b881e01ec4dd811f08ee01ec12484890b2215d409d87b915061ef209dc11f00f6092421783b30f6a0d8c41487ae823f047c3d283dd08c610b424b842f02761e9a231c6b3023e1e941ee87a307da03d424b87a8888f10bc213846287bb046c37d80490ece1acc08f87a512f614c442185930a061ea208fc11f085a101430087a8844b089c4ce411f844a10143d4813b044e0ffc08f42258f4e089420286b30f5211bc57a83ff0f4508963d384050f52089c55285910aea047c54187a2823f120402487670d660e5c08d83dd0df6047c559413b8d661ea43d183f7154a16442ba85970a2e04ec37d8225081e22bc3b38aa50b36141c2c789e10bde292c223872f0f5a0e94137444786c22ac40cb84470e86026c304422589360fdc55285910aea165c28b813b0df617bc2d8889904dd04ee1fb8a8311c61e9c3d28049090208943b3811f0275197e257868e855f00b402582af152d14f6501853c8c93127c52884928c8f089c15f463b860a14ca316c399121d173e1728b0511ad0cc635b83310c310b961538840856b29d429d82f7056a173c1724165833a0592300c22701e917262df860d0c02188c21a85c906b21802116c0b50f9604bc0968b2d003a08b4417440188021252040c1ad10c6020230dc85b0ebd17de1978b0c878b0e941e245e184220a721e2c667077102d602480b50865062e240861b03160f1224bc47d0976101424b83f1814e0fc2199ca3b06660122060c35d0181103625d840d0929160658584b4813f027c07e80ae816b028405a8581025a1172067c35f0536280413d805513ea1924067428b842207b60f6828b0d11175624e870a8b1b05bc29b457d893622643034573887626e22b8c28b00390f56215823a82970a341ae888b05b20dbc43d882501d60a7c02f83d50876052a2b3c35f0e85150e2868a668a2b131402444d3885a0d3a25fc151106508a621e82291515123e45b81dc88c72114435857288b7101c2be445388a612320fcc9c303f1064644b8190864b13041924255880e09520f6c3a503d9004e0138012889f01ac43442bf857e2a9a141c04f00a60a0a192c35b06490eae1d58866888b12b411a44398e960b8439f443182060e2a040c081089504ae3e584d302561b4220ac437080e17621fac71f084e1c6a095c075025600721f5c06d150d08961cf822482cb072c0b28af112f50f7e203844887b31fbc3eb43c7823206921e1c62d06ae0d6436042138bc21b5a0d2c1a504250c06180866303921cb21dcc15103b90e6e54d8a82871b11a42a1437785ce1f82180c1cd038a194a120ca770112090216dc43b06990ae615c8ac6852300741488536857f113c11d42a5854a0d641ab87028573118c59942b78e7e0c743a242a58c760d5431e4255886e0e7c53f424193fa03120abc24102ae1be2124c7c1085e1efa03ec25500fa030a0a2c1450535055e120824880fb01f40ab85648527081c5194249839a191a007c00f04920a4c4e28243137d0a4e127823d13990a3e37987d106ae19c2123c3f50a2909060e781cb0cc508ee2348a16846717541ae888b003907b614582b881d3002c3e5404981d207b408181ed00920c9c26941ed81c2012451e804903da045c08d88830afa069c20741ed809210cc02484c3147e07640f484fb07fe01dc22283770f96028421683d9162618842df89e283d302ec3e540338066228a0eac3b7081d06d61e38300835f126c0d3c2db003905fe0bf88ba82f3018454e413786e205e207fc9ab133608ec4c940fb8c3600c42074049826e01240d780ff01f615f40d3843b002e270c08e41af826e130c02483af03d606bc0d3843903aa06d402981d90875075602881d510c106d615c8571074e04720d3c16d00a2100c5214137809204dc26181b501fe03ec0d381e9081e270c1da843b069a0f0c15b41e9886e236a0d3c1ab088605b4028810d14860a4c0d3801c836b130c1d781eb088605b4028810d10c2290c00e81d5034f0a3c41341378812130c09b80ff01f602ac24b845b113a10ec1a688b710c2236a09bc409026e0ebc2218a4302d905fe4ab824712b505e630489b282db0d34119805302d904de25f81ea80930124074c4c30acd01261cd80e9009104962df840300f503a60f4817e80930e6c26181eb0092126405780e9024a) (ReplayFast.packedGroup 6 0x257402e88bb12b60aa412585bd0172153201fc11f049600fa042c087010a14d2043c1f500ee1f2c0d1408583ea09b202ec001008101664ab81f1033e256201fc041117500ee15682ab12c606244af402d899e153c1664009866e235a001c0df066e0d1c46b89588003256c00488f30076255400082a7007d000602e88bb12b60524429802d05d600ec4aa800911e6021c4a1805d117600044ad806b10be0014001896300b2255c034890d061a0c1c29e4059805a0bac01d8955001223cc04389430112017445d800102920c2c1a8890d026a03544964003800a001c001802d05d6002447980871286256c0448953000205240bd82c90c2615344868a93061608744ab402d801223cc0168087000201c458185a706b620b201dc02d00ba22ec00488f312b600040a482070076149c27084ed05920b944b1895903fa24cc0cf859f079609e2004c00912aa01ac038800100de01644a1831312a6017445d802d12ba05244ad85eb10f2135c270815d02be143427689510a8e1d844b18411083a1fec4ac400980d601c4000806f00b2250c189895300ba22ec016895d0292256c2f5887909c205740af84ed12a2151c521876112c60edc20e8009054e256202cc05d1176007c00081490072136427084e509da05244ad806d00b2019616382a704a10176000814912b601b4042808b11e6250c02e895500ca032449584b50123030c4ac8337054e150c46b4065810a23cc4ad805d12aa022c4a18149163e13a427584c909da0b1c03280f680bb01744ab808d000201c442f81f504ca2c540d1863b060a0f4c224405d92b60aa4016895d000205242de854d0a962a4c17f84e500ba001c10e808f85ea0294486405d810a23cc045894300da016404780c9066e030c495402d815a0174016895711e622ec4ad82a901b5023e036805914da094202ec02d0292021404488bb12a600ec4aa805d02722584135805f026501764ad802d12ae0aa40a4856e807f0a5c4ac403b810a22ec4ab8149004200e427084ed12b60aa40a482cc805b0c6400083610292256c038885f12da0bf44aa802d12c200ec4798085011222ec09a89530bba137c2a884d112b2050c1dd882307f900ee000896d05fa05244ad803b12a6023445d824f0592258c01f8143008900fe4ad80550002052442f83d3007e01160688958807f0d0c50083ea807700044b6895512b6015442f8071005a0bf40cb803b04d222ec048813500120e045038551055a25644b1814306860f4a01dc84b16b60f5c224402d85fa099c0c1884a801305244ad856f007500064ad895f055605240008957018e23cc01689430116023c45d8953003e00fc4ac800911ea0664509403f811622ec0478953031e256c1558149058e152c27284910a4900b6022802d12b60aac0a4803f0b2a299a01fc18f12b60aac0a481b5117602344a9817712a200fc2a6854b15260bfc272805d12b207cc01a885904fa0bdc4958337121a0704073405d80de1074086876102b605740e0815500b9063e4b1818f12a602340da88ba849f15340a485b0831f0114016895b029205ec16485fb0a9a250c26d808b06ed031e000895712be031c4ac8087128602244a9802d12b6257c1558149058e21c42a5817705fe2544598886d1255031e4ad82ab02920b1c0438943010a22ec4ad8149031e02f2000c95f0002031c4ac824f11e6063e044895302f605dc4b1895100be063a127c95f0002031c4ac81fd00d606d445d808d12a605dc4a8810d003906d64ad82ab01b705242b780da82ab032449540db829217aa063c95b0556052401f854d0a96136c17f80c712a60224046837711e5031e4ad817712a2043406380db12a9031e46b83370672031c49540db80d607d400e403b90de00ea000c95b12be0aac00088f3010a021c01f88bb1286256c0a480bd804e15342a484db0b2a000c01c403f82920b344ad400192b6257c1558149008a0004486802901ba29aa000c95b12be0aac038806f00d600044a1808b017a22ec013824f01b624ac45d801f12a605242f584d909ca0c82004c8bb003e009c4a9895b0556052403788f5058e05740af854912a2036c0aa81c112550006022895b12be0aac0a4806f036a0bac127850d0b2a009c0008009117602344a9803f12b223d413f815d02be10443b08950807f009c45d803f033d093e0a48a6712b506d64af80d7008a256c155814914d603cc0a48027117600fc2f685f306060e1a0a4c95b00e2217c11c81b512ba096c127824304b222ec4aa895712c20234042808b03ea0d444a988f31286068c4b1817b04ba257c06b853302920c24014890c84bb256c0da895d04b622ec04689530486255c12c8961049e25541a8896302f60ab411c808b1286021447980450b5624340148a4c84a312d44ac41b58472256c038885f0a5206d44b0825d04a222ec4aa808d010a022c0fa873112da254c479894304620c0c17d895f01ae2434014814902f60f4c4b1414992b60aac0228148836b14a4038885f04a625542ce81b50e61094e4ad8253015a22ea294c0ad02fd12d60648887125512ce43c849182ba057c0c7895088af029c48643778bd622ea190c05b02be21b44a8421f85520b1c2a68a9309b6087a126c361037f089c1d941638cfe12741a98837167e089c552846f0b1e27840b1867f093a0d4c41b8b3f08de)) (q (ReplayFast.packedGroup 6 0xe5c07480e106e9007e074887300ea038421f4013846e0dc2001c1fd0576067c512883d0622030a000c003003e00b4000801f0c32000a000c00310be00044af838313d10006000892b003e25745b78a1f09ba009c00989551456256a000c01312aa00044af8025015222ec023895a804b000400f8387000500060278029004a255c009895500020b04075883d0186020c4ac833702ea012c019894301aa256c1538ac08067004c4aa80a912b6173c45d4025803e000c012802d921a028c30c402580060d7c00f895d0026255411e821b05ea00b408f895b053609cc012892b015220f41c5402d803e257417a80950436004c4aa8003061e0da41b680c3125600944ad401392b6004c4ab801f12ba0aa412180330a9a152426d802d12b20a5c47985eb11760294054890d12860bd406a80108067004c4ab801f0b7a2572016c01f12ba090c54984db006a0bbc047895f117617ac01b88f28027004c01688ba8027256c00988f3003e257412d85eb09c213b426e84c9058e0aac15682a712be258c4ac883d00a612cc495895301a600ec4a14013803e25740008a77052e256c4ac82a7005a22ec12d80130a9a152c26d82ff007200f4003806102de09fc09a8351006500b600085f08027256c00f895d04b6004a00fc02d003e00fc0428954807f256c00f802d015a22ec52382ab054e257c45a8958805b000c05688bb10be255c00f895b02fe0aa45238955043e0b1c1dd854d00ba0d7c1db84bd081d007e197800280270a5c02240098a12066c07c400380062554004895b0026007c051890d005a0aa4153895712b2098c132805312c200ec09a8499044e1b5a016c02d12be007c004895d007e0bac17a89570582231201fc01f005a257c0098239009a255c01f80d91256037c41e833708be2562026c02d12be039400189550026000413182c112c216fc041817514d224ac2d681d3020900fe004895d12b6004c11c8a230022135c01f8039117500fe054801f80062554004895d12b6004c11c8943003e09940528957121a0bd415480d5002215242de40118a7629d410e80110131007e4ad8943005a257c00189550012004c11c88bb006e23cc2f5801f015e138407784ed00c900de000804d14ee0a5c4ac82a7058e15342a584db05fe00e4003827f02de0acc451401f803e157a016c95b055600244ae8013005a250c051890d007e08e401b403f85e2037453a856916de0d9c495833701bd00b64ad800900062554009802d121a03cc11c80af04ca255c15a80378a9214b2016c95b0556004c11c80a511760b1c06b854d0a9e02f426d84c90bd600f407c88f3033601844a94003801225744ad80130472000c4af82ab006e250c016890d014a291c45d402d81ae0aac178802d06ce0cdc53c892b02122dba01bc95b0006257c155800912ba028c48682f1006e037449580df066e0d9c054856b139622ea01bc00312be00244ae895b014624345b78a1f09ba28ac013c0a91175000e0138943015200240138943014624344ad88bb1456135c53a850d000624ac4f882eb010d009e10380090026009c48680ef014a09cc160830b06f1009e4ad80130472009c49580eb107a0242013c95b002608e401382eb13e200dc2804027807e256c06988f30026009c45d823900b2153416382ad0aee258a02cc95b00122574549812112ae0b042d3403f92b6004c11c850f006f13b41674027812a00240798037015d00264ad801304720ca405580ad014e250c45d890d007e255c130826712aa258451584d70a1a011c4af8009004e24aa023ca2b09c213b4155884080130b0457580eb12b200241b940279456135c2df80d5004e000402380590b2a14444af82ad0111016651584e109da019c163403f8156250c053890d01aa02b445d802712b6004c1948239055201a417b895f007e09ac4b085bf00b224ac023805d09ce02e44a980610b1623ca05cc001141e0226159896280bb017445d405992c222ec009823915d603ac4ac805900bb136c2f5803d11e6018409a40598b7e00042a682af02ea020c16282c912c500fe053890d0156250c4ad80ad117601a417b895f00260ca44aa8a2b09ae29d420f892b06822bac14d4025944215fa009c05d007e2554129805d014e2434044832b023e00fc4aa82eb002607bc02c401380ba0bac05688bb007e2554010803909b2131c26b850d0632058c10682d305c6154c2ae801312ae067c4ac80b91256009430482b10c2100964ab82eb0632217c4af8025109a0d1423683d31436215a05cca75083d004e02e80ad117600fc4aa80210072135c2868089056a257c2e5833706ba29b4445895915d60a24495801d008e024c08380128113017401f8955066a02ac17580ad014e250c45d890d0042022401c84d714ea2d92044c05d007e094c4aa405d80ba25743e58adc810f0dc419b88bb1456135c28688d712b20af44628b1106f1017625d8a48807f0004042895700ba021c4ae808912be0bbc01f4089810e01744ae808512ae081c0b1836112b6090c08f82f305da1e6426a82e6810f01740558943014e243405688bb066a02144ab895b02fe0aa403482f712be021c10c81f70b96256419b854314d9021e19a8409152a11ec25d82c504922ab202ec05d015a22ec4ad805d05d602144ab8087128601a422b408781560176175808512ae) (ReplayFast.packedGroup 6 0x79a047c1d70dd102261de899a810f0384529804080a7014c2b8408387220fb41ea40758fee186c4044069881e10dc07d404d807214540418473063a01cc01c8319044e12242cb858f09e6278403483150fba013403a406980ce020c18e8473044e12142448591007201a418d86030ef22d1c0478708810700e403484850106021c044831b0c1e1e0c33d8045039a16445628711011f09bc4148211024d02260338087810601cc01c8069044e0c5432b87f50c1a19dc0e68971098210a43868a3f024e0216108826e8107145401c4073806a00e601c822707b201142578591039e15d40398a830236189a01cc069044e00e408d83d916d6189a01cc069044e0f6401c807280eb06443ed406982c60c6402286390b1d019e02285910aea089c541406595f61c4a02fc3630f6101760e5842b0a32174c59b403b885200ea02ccac705b501461aa85a0809f0d54597404d88ea12c2025c4ad0a89011e025804d009e1024023404f808e00b421386bd0936170435b404b80960f9c026c047108e1ada025c6b7008e012c20286ba809700d401680490d4a012c422857b0a0e07941b5869c8097011c0798330808f1afc35b862b008e012c5528591006a00b432a83590d61012e11386be808f1afc113862b0d6e0d7c35f8467154a164408d802d0ca220a43a1869d0d6a1af421383be808b089c552402d805a1cd41b587b2805b01243b481c5092e1eec11381bf0a7e0d8407983890f6500a659e89e88043008439580290eb600b43aa86a107ee2a942c8857515061d642aa85e516be02d41a9874500872c9c013402d808617941e3402183c200a43ad822700421d5408d86e3042a00b402184290c5a1d62010c64f039a1a84014875b044e2a942c8857515061d6424d80430472179401086e304de0e94573802702c610d43a240218b2206740108ac4805300a4021c0450eb62ba439980430eae0fbc23884870b2215540b18027008e2c9c3a240478866010e022875b15d2058c01380430bca2b3410387e904ea16443a285550872127427d40459086010e3aa84970eb6193c024872b0d421ccc1fc8aa50b221554237802702c62ba4104861d02222d1c21c87590e8a052c371403f87260e3201ec9350a62251a01bc03700ee0dea01bcb0304e100d601a838906be159c2608829050a046c0308037089900ee0a08164807310a44b8403586be13044568103006303f40c34013806a004c51f8b3d051a00c41a48a2e8063004c51f84c306ba13044458035167a0a34144801d03b60a8c55e81a100aa00f414381630976127424982cb162e02c422483e7062e09b450a8143081e11b40188273063200e40ab8a61102900e624688890b220f8401c88908063058c3228031103212343a48591007319d428280cc806b28fc260835d111600fc1d58035021e06c201ac03f006a00e451f80130982130c25d83e7040e0edc01d403f807228fc00984c1007e28fc260835d002600f4393827705b212ec10782110c92103a01fc35d007a1274393827705b2222c00e84cb06ba1c9c038859d05b212740d88483073a2144135861e807b00fc01e4039802628fc2608039007a0d74445849d0086006c0fd85a8808728fc260835d111600745a1835d147e13040098039007a00fc320836f162e1c9c5518502807f0b6414682891422120c08a403d84ee29dc14a82870b4d00e651f84c106ba222c01c810b075500e601a87cb007100d61ae8a3f0982222c1468035013602fc0a9844f087500e651f84bb007214742608163040e004c261803d044e055c391842309e220541a58818807b28fc26082070026130c25d803b8a3a058c01d8043007a00fc109831f1121010e039848d0b2215d438d8a830e3d00fe01e8163159225c42da846f0c8a28e41f0403d8cea19b4214842b02221fd201dc1570e46108c40a8365103100e61ae8a3f0982222c2014037876e0ffc12082a2806b0d7415c8b570521004e51f84c1006e0d74445829500be02fc01a803b00720d140098129093a20dc137811b0c820acc2248aa1081d00ee01b829502e200d4162803706ba2b7c260888b00720d1424e883708920edc24e826f1542213c20740398e7205342dd4037851200d41a380531462007201ac35d050600d41ae823505ba0a0c1374035851209ba019c22710b900c61ec8818804f125c012c0250e0a009c3eb87d902361f4c5b483930449009e3ec8479004a1c142ff8400804b00943b98163004e1f4c21580310fb2191c0e381d10e7d00c601283330ee500a623e840c804f00943b985ff078e0122012c0290fb2089c55280250fae009c39f803308561f4c018858f13c20e643ec849b0bfe07e41ba848a806300cc01287d708561f4c013873f0bfe10b401888d102a60072019c7d9044e072c016c16312e1009e01380298396058c4218405107e1f4c3ea83e707220f52013c7d9044e05843614025839610a401284bb08fa058c2028843092a1f543e983e7072a08ea012c1630d321f62010c42b0b22165c2cd85750a32145c28383b102d204f40f380210196157a00fc0e901c210fc00f800105d6013c028804300a616fc4b789a9126a05f40508025123626ec06c8093013900964e1807700ea007c0c28440803f0bac11c801f077608ac012804f00a616fc4d4899f126a17d42a08a1f13e206cc48d4025803e))) (q (q (ReplayFast.packedGroup 6 0xf3432c40578236073c0e681d10ddd011e20880418236046403e403d808a16442ba8227150600f43a68681039a07443c3403d8822046c08c807d0dc1006e0cb801a80772b3c01cc883022e007401c800103a229c410881a9075e023c05489b9058602ac13940399106045c00e828b000100de1d38153012e2d0453c4033953203d2017c1c30aca004c061402d8c4e2052014c3290c3d008e19781908037130454c401986ae12a200ac3950781004600880150fe5004600884270ff2126c03c87ec802300443c08469092e017400c80f10bb61d1c2c78593038a14fc4f084210b0203cc1a9836103021fb200cc0450125004619980f10fda00543f98045044e16442ba8a830021005601a87ec802305643fc400b804e00d43ba800b0eee277c3bd83e9098201142c8835f106a1de45b38416801f000401a800f065a1dea007c7750dd610ac0058a9f0eed003620a80008017000401388290ee210143bd80350eea1a9c1fb8aa50b1e27842378407082a17643bc842d00662b6c1038af30edd00260d585d080070f0c152897b048d0006004810b0006064c000849707ce002c2078875026221dc011811b076a01bc1a687b714ee2a942cd85070dfa003c00888fc8017000c004810b001a002c070801909020f24232801505be000400183e70012042c00684810792005400c84970afa00a400d802d023601f200dc11f0036017c3e08477073500a60248009025e2cb4240800b01c20814000800307ce064c085800d0792005400c8497031a297408d802d0036017c1bf87c08037047c239804d11121e7422987ae80330024006810b14aa021c0d3400d80922b3a004c7cb0092000c24b800d00462b3c0048019093e04cc249801b0232161c014401b95ee130401788ac8033000c24b800d00462aa40768009009221540ef8195018900360008049001208fc08f849700060cd456e8163026e003408c8013046500361f3802d1486298403487a08013125c00183e70002011c024811b005a103c08b848115522b3c04380ed003a175427185a50afa2bbc1f280a5014e110c29c8223119e26b401c876d0cd224f43e0400380020024219811f007a12640068003136a2b7401a84c1013e04ec1d18147133e00dc17789b6801b00f424c8124801300f424c8481001a16fc2718009080602ec57b87cb15b1002600082270cd21e7c1ac80490eda07342df8117023609bc2ea802d0afa1ec43e082d5084e155c2958add09ea0024116400d807a1264024888d000626d400c81170236003400d8aef0255006e03c8adc801b12042bc8a51001a17541c28adc803300f44da8003111a120424c801914a200342718add006a02ec57b8ad88033000402380490032062c05d803b00e62bbc00d403b8eda1f04380803b0e7500f641f8049007a0f3c00580e1021601042c38acf07f62ce42d485a3066901061f8803d88fa120c05680a701560cd4240847d0906000401a84c100f604ec41a83a306fa018a00cc8550269004621787b4801f0004023804900ba1cdc3b587ab0dfd00363e584330216069a000c001001a1b6c000800d0016006400880a5015a2aa40078023806a103a00cc47d02450046020800b0f9609dc000800d014a02b458980fe8003000400c800d014a0384053857908fa1204207807b04bd000600c80a500320284006804901c2008c01e8a0308fa06dc00080a703aa097c113801101e22b74044403d8092006a011c4811406006e567826c80330034024801908fa120400d855b00820754122401b803211f424081d500ba006c4ff8003132e089c1f986d6803700341224019809206e45678019093e2ce200cc049159e156c02080e10af2280c136400d809200340fa8019159e007200cc00d03ea006400d80490b31006e0fa8a5104da086200cc231034604b43e5400d801a08040ff81fd0032006c02480870b4a16a4249847d1096218c0d680710b32010412b840f0236209c03e84450101004601a807a801b0034020807101d2068a006c0e104ae00340088a1b07a21174184856d0146029c1c38796802300342078221046201dc21f400d8a4212ec2028a4904420c0c17d81128013127c0ee810d034d001e0488718800b1c0c04887cc8007279c020806b00de01b4038808d011626bc00480ad014a000c0ae889f021a1d8452185890039000e4a3891b11f6001401e80c300060cdc4d482a7000e152c502400785fe139413e800700b5001606a805716ba0014011850b132a2a042f38b288013267c02089af0552022c4a3808d12fa02b44da8243008e029448d82f5001a03540088008813b126c03c80248133226400e405d80ba024e24b80f080bb011404c805d0126027401a86d5033a1c7204ec59b0a0e074404c864303c6024a04cc11b044e011404c85910aea294413783c508661fcc54187f880bb011404e859b0a0e164404984330e1e1b2c33c805d0fe5027604c804501262be4009859b0a0e1c5c4bd86ce81330114009809915f2201a04cc013008a024c1dc849f0132109c04e8af90d0502760e6869900f21a2a04ccaf91015024e0e8849f00f21e3a048c09103a2089c04c8163012610ac237804512e227b42c881c708aa155415b82e30c9502660ae83a903d1024604980910396196a048c2270121025621589708127089c0e780918856058c15f405d80ba) (ReplayFast.packedGroup 6 0xc2428025004200643c68433005a00aa00bc013091d00460088009073e120424d846505a201142c88563006e000c00084370c0e10542dc827b02c600141d0833a8023002412a8000801f120c0dc4009802e000c004800f003600c400084c507c1003e00d800f001200c4113800312e20044337403182c6000c113863112e1006e00780090006040436c40198006010a008c3250001003e004802300060044018800f06d600ec00c80650d21003e008804d044e2244001866f093a0d4c01983590fca006c0074033893a000c3f2801b0cb900460b18003009a089c0088891006310940e883e0802319b4022859b0a0e16442b1804d044e000c01586910022004c021803a8023000c00283a10022014420988128057199401e4009800600240158812802b11fc2194009802a002400a803900020d7c2608031160d00ae113802309822a942cb851700f200ac09e8197006500e61b580158072089c0008aa50b2e13cc23780030026001441083610fd60284472821b0456204421780148073089c552859b0a0e0084000800300721e345588601032e10b42178449080e2042021c7ab0e3500ee3ae84290dc900de44d800080530e6448780008047000c11380230052175c31986c5016a0d6421a86c8805301142c885550002046444d8b1b006a1b1c0b180428047000c01186ad006a1aaa011c003002e1b4c032836b0d45005e08d800d800e0002001c003001a00ec137400d800600340008211022e01142c789e10b22155455080050046018400b85a305360514256842d089a101c58d804d05d2122a00bc005042201142c88555090a28a41018299005217dc00b402380022a840028211008a16442aa848514020a7459d82030052005e02682e900490036001800d128207b4137400d8002000c0068255010a005c58d400d80020844001849b00f2017401b801306ba1994006888b00450176305826e806f081c02285910aaa001417084850139008e2dd8a41104900360a78b568007000c0068091003300041268430801b0ea4521800d08f205b2006c0670e12000c0008067008a16442aa8665000a0ba4026871f004610ca001c063008a16442ba82270006003400c863715060ec41498660803301142c789e1044e00dc29f85df149500360018037001a0064215801b844e017200cc003001a089c01b80190942017200cc05f001a01142c8803708ce12a421380450b36141c00c801b0dcd00660de8044801b0004022859100be1214233800b06b2006436f83ad16c60c9400685f91465006611380370129000e11380370752001400183570ace0064348897080330d5c022859100be00dc2338b470032109c03286e68007017c022859b0a0e164401b806b00062b1400d863480d7091c562863680cb01142cd85070037180400d8ab080c701142cd85070b1e27842c8805f0752119c04880210de218fc0b18001075a18045258ab107ea10b41b081970892026c203843300c9017e1d48a43005d00de1d48227008a16442ba83db15ee2944541801d006e191202ec53f12e20ecc07983531601015e40a805d00ae0dac3af405d893a01e440a40599052001202bc0050376188c349835700ea015c23f8a7c80af001434983570fbe0b5405b805706c2160a02bc1bb000a1a4c1ab8075064e26b2008c22708a100363c280010d520044376800d0efe04642f481a4801b089c00689a6802311bc08d877f044e00443c1804d1111004624d80790ef900362ba88e3002215d402b8a830f06003420287850bd20244376857d04dd015e1fb84970f09011e05d8aa880830d74002403d88a6001624b8005100a001402088090d0e000401e835f0fa2011c2d9835f065e008c3a189ad01e22b8c40740478bfa109c3a1880e8083001424b80351009001e205890f1136085c455839908c22d541f14005800200142058b2508050016022859b0a0e163c4f085910002011c020803d000a001c02c8ac500ae0f0a02cc6e10dde079452580f306c20e2c38940078d9a1d3438a87ab0f0d001602285910aaa0004023803d098605e4521811d002e043c05a84c503b2185c0b1800500b21a6459380070fcd015e2508047008211bc02285910b360a94283809115ea1cf402e87ab02b2091a023c05f0072015c21380450b36141c000804700820d7c031835f0e8613043c481e500d303cc05940638e861d4202fc03d0d320d4c02b80450b22165c11380470e860d9402ec03d0d0a17f43e74057823601043a680450b36141c2c789e10002011c01c878703ca292c07983610715011e08d87ff044e00f40b18971084e18542318802808301041d4848f06d6200c033804180820dac3ff404180820004316848e807b01740e6849700ae00f40e8878a807b01740e681cf00ae06ec023848f03a200f43c4405d80ae01740e8865880bb072c31e84970d0e011c34080450b1e278431783f700ae06ec251805d007a1a1202ec46f097e27b202bcb4b00be0724394805706661d4a02bc05f03921a7c023874d0bc6017402b84a308de0fdc01e811713da2a7c3a88a1d071e1d3c04c8479045d017e02e8b4b008e129425185c30c5e196434083330d0e0fdc0228591022e15d454f8a830d061a140d78673086a19aa023c0470236017602b863d03921b8202bc1c7039e1932023c057023618f402386850396)) (q (ReplayFast.packedGroup 5 0x265c2b0840700650036005801302361474002806b005200bc16b800d00a2009c00a8044801b0b5c05b84ab09fa13e4000811b0006057416a804f019a155c105805b09ce144c02540058016046c0018059004e002c009806b003211ac02c81630052108c2788059000a015c3038207001a01b200cc46b001601640b18029004a006410380010056004c035402b80b200ec4fc819700820a6c13d88dd151a10b41ef806c8033002c02c801300d6058c014803e801b05cc018400b801a00d428e800b00ce00a42608001005e01a4253400d805a00c4005816300522b24006851c8017002c00180350075002e00c802b00ce00a4029803d0016009402f814100aa00bc041804d05f2000403684ad09a50136012882b007e09ec150400b80a6002c014803d00560064033802f003a0134030c08300d90136303827b000a02dc026405f872600ac00c802900a600f40a081670a46147c28d84ef11c60d2c20d841900da081c000827b085a2cf41a7405386d600ea014c0290006109c012856700a600a4001842b0059014e00780130052000c2138025022e014c3038033099a163414f4029805200942148035023600b202bc041000a0a6a01fc03f00490136235804c80670d7c01c804100ae009c05b835305aa00ec019843300c1015e1af8020809b0d5419f404b84720132002c28d000900de1ab80ce806713fc19e402f80c620a40b14013805e05440b5800106d6054409f811b0026017c0078025000600cc1f38449085a0be401d81cd007100ce0098025093e111c0368407089a1124256842d087a161425b84f7040e019423689ef0535003e02481ab0986003c0128033006e038c0f54037910615ca019c00f004a2d7c44181ab0986112c038804a801f130c0d581eb006601fc0d58a0b0986112c16280370236000c22683e706ca16dc216845b14aa028c0dc800f08da116403284b8806f004c060403388b606ac261844b08222c5a012c025000a20a40194025806600dc1b58024806f00dc05b8a5f00f1000e001805680db000c078406b80060c02033c00302ad01960018b2a80c7000c147406180062b4a02fc00315a10176001862080a3000c302404d80060c8a022c0030f91010e00187f0807b000c396403b80061e4201cc0030d1d00de00186968067000c40c403180061b5a016c0030e4100ae00186f8804b000c3b2402380061d0200ec0030cc5006e00186528033000c3574017800619f2008c0a507b9002608c801d000f0f1c57b40038012126c03c8001002200240018485000e046c21981170b92014c29b801d02de1782003c0090002001c00b80450b36141c11380110046) (ReplayFast.packedGroup 3 0x497000a002c0b180010092130c007805d000e0024016821304da05e432f80030176185c0e7808f04520182004c00b000201740b18049001e009c016803100860024169800301760b8c2ac81d909e2238c036804704520a04008400980020124007805d0011002e00080490016102c00f400b8002003c0f440058a2a0006014800b0026046c28e8001004600bc035801b095613e427e800d040e001416a82e9063200dc010400d805212ac27e8023009e001602c802080030004002800b023614740098029005e01ac254852f001a007455881e5032e03cc2d780170072)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17988 : (runProg 6 (evenMask 217) (s17988,get4 s17988 0) p17988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h8 h28 h31 h48 h63 h64 h76 h84 h90 h91 h94 h95 h102 h104 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u91 (R u90 (R u76 Z1423 76) 90) 91)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s17988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5818 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u65 Z1701 65),Z2694,(R Z4568 u106 106)⟩,⟨⟨(R u71 Z332 71),Z6524,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1895 u38 38),(R u121 (R u91 Z3059 91) 121),(R Z5030 u78 78)⟩,⟨⟨(R u76 Z802 76),(R Z7017 u104 104),(R u76 Z802 76),(R u76 Z802 76)⟩,Z2223,Z3430,Z5256⟩,⟨⟨(R u7 Z1148 7),Z7705,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2487,Z3801,Z5620⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5992 u28 28) u92 92),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1789,(R Z2767 u118 118),(R Z4668 u48 48)⟩,⟨⟨(R u91 (R u76 Z529 76) 91),Z6672,(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,(R (R u102 Z1975 102) u118 118),(R u62 Z3191 62),(R (R Z5108 u48 48) u84 84)⟩,⟨⟨Z924,Z7271,Z924,Z924⟩,Z2256,Z3528,(R Z5296 u48 48)⟩,⟨⟨(R (R Z1205 u8 8) u56 56),(R (R Z7753 u28 28) u92 92),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,(R u121 Z2547 121),Z3873,(R Z5673 u48 48)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z6224,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1822,(R Z2877 u127 127),(R Z4931 u78 78)⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R (R Z6819 u28 28) u92 92),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,(R u71 Z2021 71),(R u126 (R u120 Z3304 120) 126),(R (R Z5149 u84 84) u106 106)⟩,⟨⟨Z1032,Z7393,Z1032,Z1032⟩,Z2325,Z3647,(R Z5549 u106 106)⟩,⟨⟨(R u95 Z1487 95),Z7802,(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z2634,(R Z4076 u78 78),Z5703⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z6424,(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,Z1846,(R u121 Z2959 121),(R Z4987 u78 78)⟩,⟨⟨(R u71 Z736 71),(R Z6874 u104 104),(R u71 Z736 71),(R u71 Z736 71)⟩,Z2157,Z3359,Z5227⟩,⟨⟨Z1086,(R (R Z7595 u28 28) u92 92),Z1086,Z1086⟩,Z2401,Z3733,Z5577⟩,⟨Z1606,Z2663,Z4376,(R Z5781 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5826,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1726,(R u120 Z2703 120),(R Z4595 u48 48)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u102 Z1902 102),(R (R Z3093 u28 28) u64 64),(R (R Z5036 u48 48) u78 78)⟩,⟨⟨(R u1 Z823 1),Z7194,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2230,Z3469,(R Z5273 u106 106)⟩,⟨⟨(R u71 Z1165 71),Z7715,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2504 u104 104),Z3823,Z5628⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6080,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1797,(R u62 Z2781 62),(R (R Z4908 u78 78) u84 84)⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z6692,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,(R u7 Z1984 7),(R u126 Z3195 126),(R Z5118 u84 84)⟩,⟨⟨(R Z943 u27 27),Z7300,(R Z943 u27 27),(R Z943 u27 27)⟩,(R u76 Z2277 76),Z3591,Z5513⟩,⟨⟨Z1222,(R (R Z7757 u28 28) u92 92),Z1222,Z1222⟩,Z2560,Z3877,Z5678⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6248,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1826,(R u120 (R (R Z2927 u104 104) u118 118) 120),(R Z4966 u78 78)⟩,⟨⟨Z654,(R (R Z6841 u28 28) u92 92),Z654,Z654⟩,(R (R (R Z2053 u8 8) u38 38) u56 56),Z3319,(R Z5159 u84 84)⟩,⟨⟨Z1049,(R Z7463 u104 104),Z1049,Z1049⟩,Z2339,Z3689,Z5555⟩,⟨⟨(R u62 Z1510 62),(R Z7818 u104 104),(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2643,(R Z4100 u78 78),(R Z5759 u106 106)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z6452,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,Z1853,(R u62 (R u57 Z2970 57) 62),(R Z5000 u78 78)⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z6909,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,(R Z2162 u10 10),Z3376,Z5235⟩,⟨⟨(R Z1102 u18 18),Z7639,(R Z1102 u18 18),(R Z1102 u18 18)⟩,Z2428,Z3750,Z5592⟩,⟨(R u95 Z1640 95),Z2668,Z4436,Z5792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5838 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u102 Z1739 102),Z2719,Z4614⟩,⟨⟨(R Z386 u104 104),(R Z6612 u104 104),(R Z386 u104 104),(R Z386 u104 104)⟩,Z1914,Z3114,(R Z5043 u78 78)⟩,⟨⟨(R u65 Z849 65),Z7227,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2238,Z3498,Z5281⟩,⟨⟨(R u95 (R u71 Z1172 71) 95),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R u57 Z2509 57),Z3859,(R Z5636 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6184,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1814,(R u63 Z2840 63),(R (R (R Z4914 u48 48) u78 78) u84 84)⟩,⟨⟨Z599,Z6751,Z599,Z599⟩,(R u7 Z1992 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5128 u84 84) u106 106)⟩,⟨⟨(R Z966 u84 84),Z7346,(R Z966 u84 84),(R Z966 u84 84)⟩,(R u76 Z2287 76),Z3616,Z5524⟩,⟨⟨(R Z1229 u84 84),(R (R (R Z7762 u28 28) u92 92) u104 104),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R Z2586 u18 18),Z3881,Z5685⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z6312 u28 28) u92 92),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1830,(R u57 Z2940 57),(R Z4973 u78 78)⟩,⟨⟨Z705,(R (R Z6845 u28 28) u92 92),Z705,Z705⟩,Z2083,Z3328,(R Z5168 u84 84)⟩,⟨⟨Z1058,(R (R Z7568 u28 28) u92 92),Z1058,Z1058⟩,Z2346,Z3696,Z5562⟩,⟨⟨(R u95 (R u91 Z1580 91) 95),Z7828,(R u95 (R u91 Z1580 91) 95),(R u95 (R u91 Z1580 91) 95)⟩,Z2649,(R Z4144 u84 84),(R Z5766 u106 106)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6472,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1865 u104 104),(R u57 Z3020 57),(R (R Z5019 u78 78) u106 106)⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z6939,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,Z2196,Z3385,(R Z5240 u48 48)⟩,⟨⟨(R u82 Z1114 82),(R (R Z7651 u28 28) u92 92),(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R Z2448 u127 127),Z3763,(R Z5609 u106 106)⟩,⟨(R u1 Z1666 1),Z2675,Z4484,(R Z5800 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5848 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1762 u66 66) u106 106),(R Z2741 u61 61),Z4636⟩,⟨⟨(R Z515 u12 12),Z6648,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u102 Z1959 102),(R (R Z3123 u92 92) u122 122),(R Z5060 u84 84)⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z7250 u28 28) u92 92),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,Z2242,Z3517,Z5288⟩,⟨⟨Z1183,(R (R (R Z7749 u28 28) u92 92) u104 104),Z1183,Z1183⟩,(R u121 Z2538 121),Z3863,(R (R Z5665 u48 48) u106 106)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z6204,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,Z1818,(R u120 Z2854 120),(R Z4925 u78 78)⟩,⟨⟨Z615,(R (R Z6783 u28 28) u92 92),Z615,Z615⟩,(R u7 Z1997 7),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z5132 u84 84)⟩,⟨⟨Z989,Z7377,Z989,Z989⟩,Z2310,Z3633,Z5528⟩,⟨⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R Z7767 u28 28) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,(R (R Z2607 u118 118) u122 122),Z3885,Z5693⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z6340,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1835,(R u121 Z2954 121),(R Z4983 u78 78)⟩,⟨⟨(R u7 Z716 7),(R Z6864 u104 104),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u121 Z2121 121),Z3352,(R Z5178 u84 84)⟩,⟨⟨Z1073,(R (R Z7591 u28 28) u92 92),Z1073,Z1073⟩,(R u62 Z2367 62),Z3712,(R Z5568 u48 48)⟩,⟨⟨(R u95 (R u91 Z1585 91) 95),Z7838,(R u95 (R u91 Z1585 91) 95),(R u95 (R u91 Z1585 91) 95)⟩,Z2658,(R Z4176 u84 84),(R (R Z5772 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z6492,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1870 u104 104),(R u121 Z3046 121),(R Z5024 u78 78)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),(R (R Z6997 u28 28) u92 92),(R (R (R Z783 u8 8) u12 12) u48 48),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,Z2210,Z3422,Z5245⟩,⟨⟨(R u7 Z1135 7),(R (R Z7691 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2452 u127 127),Z3780,(R Z5613 u106 106)⟩,⟨(R u65 Z1694 65),Z2682,Z4496,Z5807⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5819 u48 48),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u65 Z1703 65),Z2695,(R Z4576 u106 106)⟩,⟨⟨(R u71 Z333 71),Z6528,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1897,(R u121 (R u91 Z3060 91) 121),(R Z5031 u78 78)⟩,⟨⟨(R u76 Z803 76),Z7020,(R u76 Z803 76),(R u76 Z803 76)⟩,Z2224,Z3443,(R Z5269 u106 106)⟩,⟨⟨(R u71 Z1158 71),Z7712,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2490,Z3803,Z5621⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6016,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1790,(R Z2769 u118 118),Z4688⟩,⟨⟨(R u76 (R u74 Z573 74) 76),(R Z6680 u104 104),(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,(R (R (R u102 Z1976 102) u104 104) u118 118),(R u62 Z3192 62),(R Z5109 u84 84)⟩,⟨⟨(R Z938 u27 27),(R Z7273 u104 104),(R Z938 u27 27),(R Z938 u27 27)⟩,(R (R Z2267 u12 12) u48 48),Z3530,Z5301⟩,⟨⟨(R (R Z1207 u8 8) u56 56),(R (R (R Z7754 u28 28) u92 92) u104 104),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,(R u121 Z2548 121),Z3874,Z5674⟩⟩,⟨⟨⟨Z194,Z6228,Z194,Z194⟩,Z1823,(R u120 Z2911 120),(R Z4932 u78 78)⟩,⟨⟨(R (R Z647 u73 73) u78 78),Z6825,(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,(R u71 Z2022 71),(R u126 (R u120 Z3305 120) 126),(R (R (R Z5150 u48 48) u84 84) u106 106)⟩,⟨⟨Z1038,(R (R Z7413 u28 28) u92 92),Z1038,Z1038⟩,Z2332,Z3651,Z5551⟩,⟨⟨(R (R Z1498 u89 89) u94 94),(R Z7808 u104 104),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,Z2635,(R Z4092 u78 78),(R (R Z5754 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6428,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1847,(R u121 Z2961 121),(R Z4989 u78 78)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z6876 u104 104),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,(R Z2159 u10 10),Z3372,(R Z5228 u48 48)⟩,⟨⟨(R Z1097 u18 18),(R (R Z7596 u28 28) u92 92),(R Z1097 u18 18),(R Z1097 u18 18)⟩,(R u63 Z2413 63),Z3735,Z5579⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z2664,Z4392,(R Z5784 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5828,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1732,(R u120 Z2704 120),(R Z4596 u48 48)⟩,⟨⟨(R u71 Z365 71),(R (R Z6560 u28 28) u92 92),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u102 Z1903 102),(R (R Z3094 u28 28) u64 64),(R (R Z5037 u48 48) u78 78)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z7197 u104 104),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,Z2233,Z3471,(R Z5278 u48 48)⟩,⟨⟨(R u71 Z1167 71),Z7717,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2505 u104 104),Z3830,Z5630⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6092,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1799,(R u62 Z2790 62),(R (R Z4909 u78 78) u84 84)⟩,⟨⟨(R u76 (R u74 Z585 74) 76),Z6704,(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,(R u7 Z1986 7),(R u126 Z3198 126),(R (R Z5120 u48 48) u84 84)⟩,⟨⟨(R u91 Z954 91),(R (R Z7322 u28 28) u92 92),(R u91 Z954 91),(R u91 Z954 91)⟩,(R u76 Z2278 76),Z3596,(R Z5514 u48 48)⟩,⟨⟨(R u120 Z1223 120),(R (R (R Z7759 u28 28) u92 92) u104 104),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2581,Z3878,(R Z5680 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6256 u28 28) u92 92),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1827,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z4969 u78 78) u106 106)⟩,⟨⟨Z667,(R (R Z6842 u28 28) u92 92),Z667,Z667⟩,(R (R (R (R Z2054 u8 8) u38 38) u48 48) u56 56),Z3322,(R Z5160 u84 84)⟩,⟨⟨Z1053,(R Z7469 u104 104),Z1053,Z1053⟩,Z2342,Z3690,(R Z5559 u48 48)⟩,⟨⟨(R u62 Z1515 62),(R Z7823 u104 104),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2645,(R Z4104 u78 78),(R (R Z5761 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z6456 u28 28) u92 92),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1858,(R u62 (R u57 Z2971 57) 62),(R (R Z5013 u78 78) u106 106)⟩,⟨⟨(R u71 Z746 71),Z6910,(R u71 Z746 71),(R u71 Z746 71)⟩,Z2189,Z3380,(R Z5237 u106 106)⟩,⟨⟨(R u82 Z1103 82),(R (R (R Z7647 u28 28) u92 92) u104 104),(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z2432,Z3753,Z5593⟩,⟨(R (R Z1658 u92 92) u94 94),Z2669,(R Z4442 u48 48),(R Z5796 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5839 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1741,Z2722,(R Z4622 u48 48)⟩,⟨⟨(R u1 Z398 1),Z6632,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1923,(R Z3118 u122 122),(R Z5045 u78 78)⟩,⟨⟨(R u65 Z853 65),Z7237,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2239,Z3501,(R Z5285 u48 48)⟩,⟨⟨(R u71 Z1174 71),(R (R Z7744 u28 28) u92 92),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2512 57),Z3860,Z5639⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6188,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1815,(R u63 Z2842 63),(R (R Z4915 u78 78) u84 84)⟩,⟨⟨Z605,(R (R Z6754 u28 28) u92 92),Z605,Z605⟩,(R u7 Z1993 7),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z5129 u84 84)⟩,⟨⟨Z976,(R (R Z7355 u28 28) u92 92),Z976,Z976⟩,(R u76 Z2288 76),Z3619,(R Z5525 u48 48)⟩,⟨⟨(R u95 (R u91 Z1384 91) 95),(R (R Z7763 u28 28) u92 92),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,Z2589,Z3882,(R Z5687 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6324,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1831,(R u57 Z2941 57),(R Z4977 u78 78)⟩,⟨⟨(R u7 Z707 7),(R (R Z6846 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u57 Z2086 57),Z3337,(R (R Z5172 u48 48) u84 84)⟩,⟨⟨Z1067,(R (R Z7578 u28 28) u92 92),Z1067,Z1067⟩,Z2348,Z3707,Z5564⟩,⟨⟨(R u95 Z1581 95),Z7829,(R u95 Z1581 95),(R u95 Z1581 95)⟩,Z2651,(R Z4160 u84 84),(R (R Z5768 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z6476 u104 104),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1866 u104 104),(R u57 Z3021 57),(R Z5021 u78 78)⟩,⟨⟨Z758,(R (R Z6961 u28 28) u92 92),Z758,Z758⟩,Z2197,Z3386,Z5241⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z7672,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2449,Z3775,(R (R Z5610 u48 48) u106 106)⟩,⟨(R u1 Z1672 1),Z2676,(R Z4485 u48 48),Z5802⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5855,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1765,(R Z2744 u61 61),(R Z4650 u48 48)⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z6652,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,(R (R (R u102 Z1971 102) u104 104) u118 118),(R u126 (R u121 Z3155 121) 126),(R Z5061 u84 84)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z7255 u28 28) u92 92),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,Z2244,Z3519,(R Z5292 u48 48)⟩,⟨⟨Z1187,(R (R Z7750 u28 28) u92 92),Z1187,Z1187⟩,(R u121 Z2541 121),Z3864,(R Z5666 u106 106)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6208,(R Z165 u12 12),(R Z165 u12 12)⟩,Z1819,(R u120 Z2855 120),(R (R Z4927 u78 78) u106 106)⟩,⟨⟨Z618,(R (R Z6808 u28 28) u92 92),Z618,Z618⟩,(R u71 Z2016 71),(R u126 (R u120 Z3301 120) 126),(R Z5133 u84 84)⟩,⟨⟨(R (R Z992 u18 18) u28 28),(R Z7378 u104 104),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,(R Z2316 u61 61),Z3642,Z5530⟩,⟨⟨Z1447,(R (R Z7768 u28 28) u92 92),Z1447,Z1447⟩,Z2613,Z3886,Z5696⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6404,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1836,(R u121 Z2955 121),(R (R Z4984 u48 48) u78 78)⟩,⟨⟨(R u7 Z720 7),Z6865,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u121 Z2123 121),Z3353,(R Z5181 u84 84)⟩,⟨⟨Z1075,(R (R (R Z7592 u28 28) u92 92) u104 104),Z1075,Z1075⟩,(R u126 Z2377 126),Z3713,(R Z5570 u48 48)⟩,⟨⟨(R u95 (R u91 Z1590 91) 95),(R Z7844 u104 104),(R u95 (R u91 Z1590 91) 95),(R u95 (R u91 Z1590 91) 95)⟩,Z2660,Z4208,(R Z5774 u106 106)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z6496 u28 28) u92 92),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1871,(R u121 Z3047 121),(R Z5025 u78 78)⟩,⟨⟨(R u76 Z790 76),(R (R Z6999 u28 28) u92 92),(R u76 Z790 76),(R u76 Z790 76)⟩,Z2217,Z3424,Z5249⟩,⟨⟨(R u7 Z1139 7),(R (R Z7693 u28 28) u92 92),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2453 u127 127),Z3783,(R Z5615 u106 106)⟩,⟨(R u65 Z1695 65),Z2686,Z4500,Z5809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5821 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z1704 65),(R u120 Z2697 120),(R Z4584 u106 106)⟩,⟨⟨(R u71 Z361 71),(R (R Z6544 u28 28) u92 92),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u102 Z1898 102),Z3071,(R Z5032 u78 78)⟩,⟨⟨(R Z808 u78 78),Z7021,(R Z808 u78 78),(R Z808 u78 78)⟩,Z2226,Z3452,(R (R Z5270 u48 48) u106 106)⟩,⟨⟨(R u71 Z1161 71),(R Z7713 u104 104),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2501 u104 104),Z3805,Z5623⟩⟩,⟨⟨⟨Z88,Z6056,Z88,Z88⟩,Z1791,(R Z2770 u118 118),Z4704⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R Z6684 u104 104),(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,Z1977,(R u62 Z3193 62),(R Z5115 u84 84)⟩,⟨⟨Z940,Z7277,Z940,Z940⟩,Z2273,Z3545,Z5305⟩,⟨⟨(R u120 Z1212 120),(R (R Z7755 u28 28) u92 92),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u121 Z2550 121),Z3875,Z5675⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6232,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1824,(R u120 (R (R Z2925 u104 104) u118 118) 120),(R Z4933 u78 78)⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z6829 u28 28) u92 92),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,(R u71 Z2023 71),(R u126 Z3306 126),(R (R Z5151 u84 84) u106 106)⟩,⟨⟨Z1046,Z7437,Z1046,Z1046⟩,Z2334,Z3661,(R Z5552 u48 48)⟩,⟨⟨(R u62 Z1504 62),(R Z7810 u104 104),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2637,(R (R Z4094 u48 48) u78 78),(R Z5755 u106 106)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6432 u104 104),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1848,(R (R u121 (R Z2964 u89 89) 121) u122 122),(R (R Z4992 u78 78) u106 106)⟩,⟨⟨(R u71 Z740 71),Z6879,(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z2160 u10 10),Z3373,Z5229⟩,⟨⟨(R Z1098 u18 18),(R (R Z7633 u28 28) u92 92),(R Z1098 u18 18),(R Z1098 u18 18)⟩,(R u63 Z2420 63),Z3739,Z5582⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z2665,(R Z4396 u48 48),(R Z5789 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5830,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1734 u38 38),(R u120 Z2709 120),Z4600⟩,⟨⟨(R u71 Z366 71),(R (R Z6564 u28 28) u92 92),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u102 Z1905 102),(R (R Z3097 u28 28) u64 64),(R (R Z5038 u48 48) u78 78)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z7217 u28 28) u92 92),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,Z2234,Z3472,Z5279⟩,⟨⟨(R u95 (R u71 Z1169 71) 95),Z7729,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R Z2506 u104 104),Z3854,(R Z5632 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6172,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1805,Z2825,(R (R (R Z4911 u78 78) u84 84) u106 106)⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z6708,(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,(R u7 Z1987 7),(R u126 Z3202 126),(R Z5121 u84 84)⟩,⟨⟨(R u91 Z958 91),(R (R Z7333 u28 28) u92 92),(R u91 Z958 91),(R u91 Z958 91)⟩,Z2285,Z3613,Z5519⟩,⟨⟨(R u120 Z1224 120),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2582 u18 18),Z3879,Z5681⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6300,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1828,(R u120 (R (R Z2930 u104 104) u118 118) 120),(R Z4971 u78 78)⟩,⟨⟨(R Z677 u10 10),(R (R (R Z6843 u28 28) u92 92) u104 104),(R Z677 u10 10),(R Z677 u10 10)⟩,(R (R (R Z2055 u8 8) u48 48) u56 56),Z3324,(R Z5166 u84 84)⟩,⟨⟨Z1054,Z7473,Z1054,Z1054⟩,Z2344,Z3691,Z5560⟩,⟨⟨(R u62 Z1516 62),(R Z7825 u104 104),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2646,(R Z4124 u84 84),(R Z5762 u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6464,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1859,Z3018,(R (R (R Z5014 u48 48) u78 78) u106 106)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z6916,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,Z2191,Z3382,Z5238⟩,⟨⟨Z1105,(R (R Z7649 u28 28) u92 92),Z1105,Z1105⟩,Z2434,Z3754,Z5596⟩,⟨Z1659,Z2670,Z4477,(R Z5797 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5841 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u102 Z1744 102),Z2735,(R Z4624 u48 48)⟩,⟨⟨Z493,(R Z6636 u104 104),Z493,Z493⟩,(R u102 Z1955 102),(R (R Z3119 u92 92) u122 122),(R Z5049 u78 78)⟩,⟨⟨(R u65 Z856 65),Z7241,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2240,Z3505,Z5286⟩,⟨⟨(R u95 (R u71 Z1175 71) 95),(R (R Z7746 u28 28) u92 92),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,(R u57 Z2518 57),Z3861,Z5645⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6192,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1816,(R u63 Z2843 63),(R Z4923 u78 78)⟩,⟨⟨Z606,Z6757,Z606,Z606⟩,(R u7 Z1995 7),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z5130 u84 84)⟩,⟨⟨Z977,(R (R Z7360 u28 28) u92 92),Z977,Z977⟩,(R Z2289 u106 106),Z3620,Z5526⟩,⟨⟨(R u95 (R u91 Z1386 91) 95),(R (R Z7764 u28 28) u92 92),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,(R u82 Z2590 82),Z3883,(R Z5689 u48 48)⟩⟩,⟨⟨⟨Z247,Z6328,Z247,Z247⟩,Z1832,(R u57 Z2945 57),(R Z4979 u78 78)⟩,⟨⟨(R u7 Z710 7),(R (R Z6847 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u57 Z2089 57),Z3341,(R (R Z5173 u48 48) u84 84)⟩,⟨⟨Z1070,(R (R Z7589 u28 28) u92 92),Z1070,Z1070⟩,(R u62 Z2354 62),Z3708,(R Z5566 u48 48)⟩,⟨⟨(R u95 Z1582 95),(R Z7835 u104 104),(R u95 Z1582 95),(R u95 Z1582 95)⟩,Z2652,(R (R Z4162 u48 48) u84 84),(R (R Z5769 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z6484,(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1867 u104 104),(R u63 (R u57 Z3029 57) 63),(R (R Z5022 u48 48) u78 78)⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z6976,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,Z2198,Z3388,Z5242⟩,⟨⟨Z1129,(R Z7673 u104 104),Z1129,Z1129⟩,(R Z2450 u127 127),Z3776,(R Z5611 u106 106)⟩,⟨(R u65 Z1689 65),Z2680,(R Z4486 u48 48),Z5803⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z5858,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,Z1787,Z2761,(R Z4654 u48 48)⟩,⟨⟨(R Z519 u27 27),(R Z6656 u104 104),(R Z519 u27 27),(R Z519 u27 27)⟩,(R (R (R u102 Z1973 102) u104 104) u118 118),(R u126 (R u121 Z3156 121) 126),(R Z5103 u84 84)⟩,⟨⟨(R (R u82 (R Z913 u66 66) 82) u84 84),(R Z7267 u104 104),(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R u82 (R Z913 u66 66) 82) u84 84)⟩,Z2245,Z3524,(R Z5293 u48 48)⟩,⟨⟨Z1193,(R (R Z7751 u28 28) u92 92),Z1193,Z1193⟩,(R u121 Z2542 121),Z3866,(R Z5668 u106 106)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z6212,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,Z1820,(R u120 Z2857 120),(R Z4929 u78 78)⟩,⟨⟨Z621,Z6811,Z621,Z621⟩,(R u71 Z2018 71),(R u126 Z3302 126),(R Z5134 u84 84)⟩,⟨⟨(R (R Z996 u18 18) u28 28),Z7381,(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,(R Z2318 u61 61),Z3644,(R Z5543 u106 106)⟩,⟨⟨(R (R Z1469 u31 31) u61 61),(R Z7798 u104 104),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2623,(R Z3947 u48 48),Z5698⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z6408,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1837,(R u121 Z2956 121),(R Z4985 u78 78)⟩,⟨⟨(R u7 Z723 7),Z6867,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u121 Z2126 121),Z3355,(R Z5185 u84 84)⟩,⟨⟨Z1076,(R (R Z7593 u28 28) u92 92),Z1076,Z1076⟩,(R u126 (R u102 Z2382 102) 126),Z3716,Z5573⟩,⟨⟨(R u95 (R u91 Z1591 91) 95),(R Z7847 u104 104),(R u95 (R u91 Z1591 91) 95),(R u95 (R u91 Z1591 91) 95)⟩,Z2661,Z4224,(R Z5775 u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6508,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1893 u38 38),(R u121 (R u91 Z3048 91) 121),(R Z5027 u78 78)⟩,⟨⟨(R u76 Z791 76),(R (R Z7000 u28 28) u92 92),(R u76 Z791 76),(R u76 Z791 76)⟩,Z2220,Z3425,(R Z5251 u48 48)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7695 u28 28) u92 92),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2481,Z3789,(R Z5618 u48 48)⟩,⟨(R u65 Z1698 65),(R Z2691 u56 56),(R (R Z4562 u48 48) u106 106),Z5812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5823,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1712,(R u120 Z2698 120),(R Z4594 u48 48)⟩,⟨⟨(R u71 Z362 71),(R (R Z6548 u28 28) u92 92),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u102 Z1899 102),(R Z3092 u64 64),(R Z5034 u78 78)⟩,⟨⟨Z811,(R Z7028 u104 104),Z811,Z811⟩,Z2228,Z3456,(R Z5271 u106 106)⟩,⟨⟨(R u95 (R u71 Z1163 71) 95),Z7714,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,(R Z2502 u104 104),Z3806,Z5626⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z6064 u28 28) u92 92),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1794,(R u62 Z2777 62),(R (R Z4904 u78 78) u84 84)⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R Z6688 u104 104),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,(R u7 Z1981 7),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z5117 u84 84) u106 106)⟩,⟨⟨(R Z942 u27 27),(R Z7284 u104 104),(R Z942 u27 27),(R Z942 u27 27)⟩,(R u76 Z2275 76),Z3551,Z5308⟩,⟨⟨(R u120 Z1217 120),(R (R Z7756 u28 28) u92 92),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u121 Z2551 121),Z3876,Z5676⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6236,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1825,(R u120 (R Z2926 u118 118) 120),(R Z4935 u78 78)⟩,⟨⟨(R Z651 u73 73),(R (R Z6840 u28 28) u92 92),(R Z651 u73 73),(R Z651 u73 73)⟩,(R (R (R Z2052 u8 8) u38 38) u48 48),Z3318,(R (R Z5158 u48 48) u84 84)⟩,⟨⟨Z1047,(R (R Z7451 u28 28) u92 92),Z1047,Z1047⟩,Z2336,Z3663,Z5554⟩,⟨⟨(R u62 Z1509 62),Z7813,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2642,(R (R Z4096 u48 48) u78 78),(R Z5757 u106 106)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6440,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1852,(R u62 (R u57 Z2966 57) 62),(R Z4994 u78 78)⟩,⟨⟨(R u71 Z742 71),Z6880,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2161 u10 10),Z3375,Z5231⟩,⟨⟨(R Z1101 u18 18),Z7636,(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R Z2423 u48 48),Z3741,Z5589⟩,⟨(R (R Z1632 u28 28) u64 64),Z2666,Z4404,Z5790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5833,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1735 u38 38),(R Z2716 u84 84),Z4608⟩,⟨⟨(R u71 Z368 71),(R (R Z6568 u28 28) u92 92),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1909,Z3105,(R (R Z5040 u48 48) u78 78)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R Z7222 u104 104),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,Z2237,Z3475,Z5280⟩,⟨⟨(R u71 Z1171 71),(R (R Z7741 u28 28) u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2507,Z3858,(R Z5633 u48 48)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6176,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1813,(R u63 Z2836 63),(R (R Z4913 u78 78) u84 84)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z6721 u28 28) u92 92),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u7 Z1990 7),(R u126 (R (R (R Z3210 u94 94) u118 118) u122 122) 126),(R Z5125 u84 84)⟩,⟨⟨(R u91 Z961 91),Z7336,(R u91 Z961 91),(R u91 Z961 91)⟩,(R u76 Z2286 76),Z3615,Z5523⟩,⟨⟨(R u120 Z1228 120),(R (R (R Z7761 u28 28) u92 92) u104 104),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2585 u18 18),Z3880,Z5683⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6304,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1829,(R u57 Z2939 57),(R (R Z4972 u48 48) u78 78)⟩,⟨⟨(R Z678 u10 10),(R (R Z6844 u28 28) u92 92),(R Z678 u10 10),(R Z678 u10 10)⟩,(R (R (R (R Z2056 u8 8) u38 38) u48 48) u56 56),Z3326,(R Z5167 u84 84)⟩,⟨⟨Z1056,(R Z7480 u104 104),Z1056,Z1056⟩,Z2345,Z3692,Z5561⟩,⟨⟨(R u62 Z1520 62),(R Z7826 u104 104),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2647,(R Z4136 u84 84),(R Z5764 u106 106)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6468,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1860,(R u63 (R u57 Z3019 57) 63),(R (R Z5015 u78 78) u106 106)⟩,⟨⟨(R u71 Z749 71),Z6931,(R u71 Z749 71),(R u71 Z749 71)⟩,Z2194,Z3384,Z5239⟩,⟨⟨(R u82 Z1108 82),(R (R Z7650 u28 28) u92 92),(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2438,Z3756,(R Z5608 u106 106)⟩,⟨(R u1 Z1663 1),Z2674,Z4480,(R Z5798 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5845 u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u102 Z1750 102),(R Z2740 u61 61),Z4628⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z6644,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,(R u102 Z1957 102),(R (R Z3120 u92 92) u122 122),(R Z5052 u78 78)⟩,⟨⟨(R u90 (R u82 Z895 82) 90),Z7247,(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,Z2241,Z3512,Z5287⟩,⟨⟨Z1182,(R (R Z7748 u28 28) u92 92),Z1182,Z1182⟩,(R u121 Z2535 121),Z3862,(R Z5664 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z6196 u28 28) u92 92),Z141,Z141⟩,Z1817,(R u120 Z2852 120),(R Z4924 u78 78)⟩,⟨⟨Z609,(R (R Z6769 u28 28) u92 92),Z609,Z609⟩,(R u7 Z1996 7),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z5131 u48 48) u84 84)⟩,⟨⟨Z980,Z7376,Z980,Z980⟩,Z2295,Z3632,Z5527⟩,⟨⟨(R u91 Z1387 91),(R (R Z7766 u28 28) u92 92),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u82 Z2602 82),Z3884,(R Z5691 u48 48)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z6332 u104 104),(R Z268 u8 8),(R Z268 u8 8)⟩,Z1834,(R u57 Z2947 57),(R (R Z4981 u78 78) u106 106)⟩,⟨⟨(R u7 Z714 7),Z6859,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u57 Z2095 57),Z3351,(R (R Z5176 u48 48) u84 84)⟩,⟨⟨Z1072,(R (R Z7590 u28 28) u92 92),Z1072,Z1072⟩,(R u62 Z2358 62),Z3710,(R Z5567 u48 48)⟩,⟨⟨(R u95 (R u91 Z1584 91) 95),(R Z7836 u104 104),(R u95 (R u91 Z1584 91) 95),(R u95 (R u91 Z1584 91) 95)⟩,Z2656,(R Z4168 u84 84),(R (R Z5770 u48 48) u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z6488,(R u71 Z326 71),(R u71 Z326 71)⟩,(R Z1869 u104 104),(R u63 (R u57 Z3030 57) 63),(R Z5023 u78 78)⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u48 48),Z6985,(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z780 u8 8) u12 12) u48 48)⟩,Z2207,Z3390,Z5243⟩,⟨⟨(R u7 Z1132 7),Z7684,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2451 u127 127),Z3778,(R Z5612 u106 106)⟩,⟨(R u65 Z1692 65),Z2681,(R Z4488 u48 48),Z5805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5864,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1788,(R Z2766 u118 118),(R Z4666 u48 48)⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z6664,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,(R (R (R u102 Z1974 102) u104 104) u118 118),(R u126 (R u121 Z3157 121) 126),(R Z5107 u84 84)⟩,⟨⟨Z917,Z7269,Z917,Z917⟩,Z2250,Z3527,(R Z5294 u48 48)⟩,⟨⟨(R Z1203 u8 8),(R (R Z7752 u28 28) u92 92),(R Z1203 u8 8),(R Z1203 u8 8)⟩,(R u121 Z2544 121),Z3868,(R Z5670 u106 106)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z6216 u104 104),(R u76 Z185 76),(R u76 Z185 76)⟩,Z1821,(R u120 Z2858 120),(R (R Z4930 u48 48) u78 78)⟩,⟨⟨Z641,Z6815,Z641,Z641⟩,(R u71 Z2019 71),(R u126 Z3303 126),(R Z5136 u84 84)⟩,⟨⟨Z1023,Z7382,Z1023,Z1023⟩,(R Z2320 u61 61),Z3645,(R (R Z5544 u48 48) u106 106)⟩,⟨⟨(R (R Z1470 u31 31) u61 61),Z7801,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2632,(R (R Z4052 u78 78) u84 84),Z5700⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z6412 u28 28) u92 92),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1838,(R u121 Z2958 121),(R Z4986 u78 78)⟩,⟨⟨(R u71 Z733 71),Z6870,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z2131 u73 73) u106 106),Z3357,Z5222⟩,⟨⟨Z1079,(R (R Z7594 u28 28) u92 92),Z1079,Z1079⟩,(R u126 (R u102 Z2388 102) 126),Z3727,Z5575⟩,⟨(R (R u95 Z1603 95) u127 127),Z2662,(R Z4226 u48 48),(R Z5777 u106 106)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6516 u104 104),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1894 u38 38),(R u121 Z3058 121),(R (R Z5029 u48 48) u78 78)⟩,⟨⟨(R u76 Z801 76),Z7009,(R u76 Z801 76),(R u76 Z801 76)⟩,Z2222,Z3427,Z5253⟩,⟨⟨(R u7 Z1145 7),(R (R Z7696 u28 28) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2486,Z3799,Z5619⟩,⟨(R u65 Z1700 65),(R u120 Z2693 120),(R (R Z4564 u48 48) u106 106),(R Z5817 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17988 ok17988)
