import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s33701 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490135) (lf 7305658327697637818380) (lf 155653)) (node (lf 864779649745649816) (lf 1035953267949748324) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15235326147) (lf 1080983768879988780) (lf 15235326147) (lf 15235326147)) (node (lf 16711999717) (lf 1117018059967332438) (lf 16711999717) (lf 16711999717))) (node (node (lf 614411) (lf 83569326358535) (lf 972891874627551252) (lf 614411)) (node (lf 1515685) (lf 7379562404179991855128) (lf 1515685) (lf 1515685)) (node (lf 114912455598217) (lf 1026940573888315444) (lf 114912455598217) (lf 114912455598217)) (node (lf 1974385) (lf 9126969352) (lf 1974385) (lf 1974385))) (node (node (lf 7674638256168252833928) (lf 98962489376775) (lf 7305658335394219212826) (lf 7674638256168252833928)) (node (lf 11216124835161333678096) (lf 8412490002516081475612) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714443) (lf 981894682815037504) (lf 16040714443) (lf 16040714443)) (node (lf 17249067257) (lf 118761215164496) (lf 17249067257) (lf 17249067257))) (node (node (lf 10537361555) (lf 1026930675263766600) (lf 8191327237512327004198) (lf 10537361555)) (node (lf 12416622745) (lf 8855473069064303984668) (lf 12416622745) (lf 12416622745)) (node (lf 136354006106264) (lf 128656283009096) (lf 136354006106264) (lf 136354006106264)) (node (lf 3162407) (lf 7231871349203642138632) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3359079) (lf 999900281742016524) (lf 1335431)) (node (lf 8338730055520019054755) (lf 131957099913328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840311491) (lf 1144046258291081260) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407546245323) (lf 17047437408) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 95118293049477) (lf 810733704162213916) (lf 7969732112650693017622) (lf 95118293049477)) (node (lf 15771984035) (lf 9150485864056349065240) (lf 15771984035) (lf 15771984035)) (node (lf 120410416439491) (lf 1144039661758087220) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507057660081) (lf 108861046964236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1237015) (lf 1116991672695062580) (lf 8191102054232423186464) (lf 1237015)) (node (lf 132504104607889) (lf 8855247889082935050268) (lf 132504104607889) (lf 132504104607889)) (node (lf 62127843385361) (lf 128655746056256) (lf 62127843385361) (lf 62127843385361)) (node (lf 3482023) (lf 720650709317615624) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 1080976069815566412) (lf 8191246178216592326704) (lf 88521223397517)) (node (lf 1564735) (lf 8855247897879028072492) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 119860458340428) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211569) (lf 7969786148149640167432) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 738678302235164692) (lf 4630683653)) (node (lf 11611185285) (lf 8412417942723020161048) (lf 11611185285) (lf 11611185285)) (node (lf 56630151028807) (lf 8412580087702768582708) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175177933) (lf 1035953265466703968) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433745) (lf 810742494416699403) (lf 8781442895090918227990) (lf 1433745)) (node (lf 97318390243469) (lf 119856968761368) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495239061920104460) (lf 1144019870682710070) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 17114783975) (lf 130851950936086) (lf 17114783975) (lf 17114783975))) (node (node (lf 819742003801809030) (lf 1080963975187660854) (lf 7969930276531855818784) (lf 819742003801809030)) (node (lf 101167217918116) (lf 8412616103305648078876) (lf 101167217918116) (lf 101167217918116)) (node (lf 1728707) (lf 8855464081656258527296) (lf 1728707) (lf 1728707)) (node (lf 3293455) (lf 7305586267904576503816) (lf 3293455) (lf 3293455))) (node (node (lf 10805829783) (lf 17046355979) (lf 972891881070067792) (lf 10805829783)) (node (lf 17114325175) (lf 8412580083304722071596) (lf 17114325175) (lf 17114325175)) (node (lf 15369789635) (lf 128656551444556) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 8191237149027105013768) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1630343) (lf 9060401163) (lf 104465953177620) (lf 1630343)) (node (lf 12282290339) (lf 1144008873553002520) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 981896881033019444) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203907735783) (lf 1080992568731107428) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435957261) (lf 1116987273641295883) (lf 7453376400973216923670) (lf 5435957261)) (node (lf 7449600047) (lf 9150611964845915668504) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 1026920777310273590) (lf 5436465227) (lf 5436465227)) (node (lf 2105581) (lf 111062083518506) (lf 2105581) (lf 2105581))) (node (node (lf 119307817394327) (lf 128655745875975) (lf 882806693175001126) (lf 119307817394327)) (node (lf 7010591510958326464662) (lf 119857237196828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1540279456911376406) (lf 8855355999663247949896) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3195163) (lf 7010483398720960593928) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293661) (lf 17047437447) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288670369) (lf 8412634126500250615852) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369543845) (lf 1144050658485141580) (lf 15369543845) (lf 15369543845)) (node (lf 3457353) (lf 6493929530858903093260) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 286731) (lf 3342687) (lf 7010528436916257636364) (lf 286731)) (node (lf 1335331) (lf 1080989263955099748) (lf 1335331) (lf 1335331)) (node (lf 14161633475) (lf 128654403960876) (lf 14161633475) (lf 14161633475)) (node (lf 1974503) (lf 139653412601942) (lf 1974503) (lf 1974503))) (node (node (lf 1663115) (lf 1026904286984699928) (lf 8781343815899115896854) (lf 1663115)) (node (lf 1515657) (lf 864774697781821464) (lf 1515657) (lf 1515657)) (node (lf 14564335817) (lf 1117012566435889204) (lf 14564335817) (lf 14564335817)) (node (lf 1657386792661942320) (lf 96766150443016) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 1026919680147488820) (lf 891813891624452122) (lf 10403111059)) (node (lf 12953460911) (lf 9150359765465805717532) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 1144024269400375360) (lf 1712209) (lf 1712209)) (node (lf 17249018049) (lf 5903588682303826657288) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698143899) (lf 1080973870792310856) (lf 7453376411968333201450) (lf 14698143899)) (node (lf 136902151184537) (lf 1117021360918298652) (lf 136902151184537) (lf 136902151184537)) (node (lf 122060489244874) (lf 1053967670552854600) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326247) (lf 7969741112153366380552) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597579) (lf 3285391) (lf 7969885229540465754124) (lf 1597579)) (node (lf 55528894341157) (lf 136355146457208) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713432342661) (lf 981884786404933684) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407411765419) (lf 1117018066544164964) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 1026906486007955484) (lf 7010510428015306260502) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 918817893310365720) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 1144040761269731380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303419117745) (lf 11006148628) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 47832447000599) (lf 139650056749067) (lf 891813892027105312) (lf 47832447000599)) (node (lf 12148170915) (lf 819740900531290140) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298487312) (lf 119859653115968) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211529) (lf 101164196724744) (lf 3211529) (lf 3211529))) (node (node (lf 10738704524) (lf 139651667558411) (lf 909831590682116158) (lf 10738704524)) (node (lf 1432179870104207390) (lf 981884785868062764) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1144036915530023070) (lf 1080976068271849548) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3424565) (lf 891813890416492552) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 972865486348091412) (lf 11074117765)) (node (lf 15369281669) (lf 6641602569237720039448) (lf 15369281669) (lf 15369281669)) (node (lf 98530627489893313900199942) (lf 9150449850652492824628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906480301) (lf 139653278367840) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 918828891312324652) (lf 972878684648833046) (lf 1695883)) (node (lf 1062946280693907620) (lf 1080983767537811480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912724082829) (lf 1053954475205165110) (lf 114912724082829) (lf 114912724082829)) (node (lf 2039929) (lf 90170691190816) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 139650191646774) (lf 7453250307880231714852) (lf 13745439023113)) (node (lf 1499191) (lf 918820092333621276) (lf 1499191) (lf 1499191)) (node (lf 14564352197) (lf 9150620994035402981440) (lf 14564352197) (lf 14564352197)) (node (lf 3227925) (lf 8781325793804024987656) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 125358956118023) (lf 7674737351848366751806) (lf 12819095707)) (node (lf 9371810785588483047582) (lf 7527172396562072010796) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 1053967670821290060) (lf 15504007331) (lf 15504007331)) (node (lf 3506497) (lf 7674755336560062316552) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523915) (lf 114361557975060) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 810731501582188568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8855355988668131672116) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994831) (lf 1144046262049177700) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288604689) (lf 819754097288069172) (lf 8781541974282720559126) (lf 3288604689)) (node (lf 12819226795) (lf 1080992563630833688) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 1053967669344895030) (lf 5302214727) (lf 5302214727)) (node (lf 141304358887647) (lf 13154844740) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 119309428072601) (lf 1080969472745799744) (lf 999900283486847014) (lf 119309428072601)) (node (lf 9076653869361651826838) (lf 1117012564825276444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 109957605933128) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440925) (lf 7674566185375712411656) (lf 3440925) (lf 3440925))) (node (node (lf 87045020344130017658339344) (lf 125353386082400) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620231119024) (lf 1144026467081486380) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 196819964190790) (lf 15705260118) (lf 196819964190790) (lf 196819964190790)) (node (lf 3244363) (lf 7453160222693544607756) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 7969759128750899150860) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1117018061242564708) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 1053967668673806380) (lf 55530236715075) (lf 55530236715075)) (node (lf 1974501) (lf 1117024657037197398) (lf 1974501) (lf 1974501))) (node (node (lf 80999653353768227677749252) (lf 1116976279532273688) (lf 7674566193072293806102) (lf 80999653353768227677749252)) (node (lf 10994466657705893576714) (lf 9150449835259330035736) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7969930299079227113608) (lf 128654940831796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17248952559) (lf 118756383326216) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161240211) (lf 128654940471303) (lf 7453376403172240179226) (lf 14161240211)) (node (lf 11879686289) (lf 7379508363183486566428) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 1053954475876253760) (lf 62128917192783) (lf 62128917192783)) (node (lf 3195139) (lf 6493884492663606050824) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 139651399090183) (lf 891813893100847152) (lf 18143888236565)) (node (lf 12819259547) (lf 1144050655263916060) (lf 12819259547) (lf 12819259547)) (node (lf 999919527894007962) (lf 9150620998433449492552) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 828755799051681800) (lf 3260715) (lf 3260715)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 8781587004781436207116) (lf 7158066364012550996100)) (node (lf 10773348927598900822020) (lf 1117024657037197323) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758931077) (lf 1053942380442861620) (lf 13758931077) (lf 13758931077)) (node (lf 1071986469458493610) (lf 1117019166055792742) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046286980775231620) (lf 128653330538524) (lf 8191102048734865047574) (lf 7527046286980775231620)) (node (lf 1351106279510458380) (lf 9150503878454858579992) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634058124478159274122) (lf 9150666023434607001652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023603) (lf 87970996813846) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 918834388602028086) (lf 999900283084193824) (lf 84023517438318590189256710)) (node (lf 12282388627) (lf 981890282352541724) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579089) (lf 1080983770222166080) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178765) (lf 972852292208459784) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 125351037157387) (lf 909834889216999492) (lf 6375612447)) (node (lf 12953575599) (lf 8855256905078282829868) (lf 12953575599) (lf 12953575599)) (node (lf 53332689952801) (lf 1026940575498928204) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359031) (lf 999900281473581064) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3383707) (lf 936838887815544852) (lf 1105927)) (node (lf 125906229436549) (lf 774702704563159064) (lf 125906229436549) (lf 125906229436549)) (node (lf 927851487757353094) (lf 981894682009731124) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856897071) (lf 139653412601952) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1433759) (lf 119858310512651) (lf 8191210135125922136086) (lf 1433759)) (node (lf 3288719403) (lf 1035911484024815640) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 128655074967606) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233924184) (lf 114359947362336) (lf 25233924184) (lf 25233924184))) (node (node (lf 48929945346057) (lf 105562445103168) (lf 855785095276511268) (lf 48929945346057)) (node (lf 170428463505430) (lf 9150503880653881835548) (lf 170428463505430) (lf 170428463505430)) (node (lf 1720516) (lf 139653681774656) (lf 1720516) (lf 1720516)) (node (lf 3211543) (lf 7674539163777948139528) (lf 3211543) (lf 3211543))) (node (node (lf 14966841503) (lf 126458468032614) (lf 8781560015069509140550) (lf 14966841503)) (node (lf 175926223028256) (lf 8412616112101741101100) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 8855473095452583051340) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 8781587002582412951560) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10268778629) (lf 810731504870522904) (lf 936853181466918932) (lf 10268778629)) (node (lf 12416589991) (lf 8486313005409049673752) (lf 12416589991) (lf 12416589991)) (node (lf 12101460473106039095304) (lf 98962489655348) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 140203773452495) (lf 139653682085990) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10805715085) (lf 900818886352863243) (lf 8191291199919214952470) (lf 10805715085)) (node (lf 16040583343) (lf 1144046256948903960) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1053968768856539190) (lf 7449731143) (lf 7449731143)) (node (lf 140204310388927) (lf 14497022040) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972878684850667656) (lf 139650862153739) (lf 7674728331454972461094) (lf 972878684850667656)) (node (lf 12953526455) (lf 1116978477548699676) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882073) (lf 139651399204936) (lf 66526426882073) (lf 66526426882073)) (node (lf 3490079) (lf 6272631650169745866760) (lf 3490079) (lf 3490079))) (node (node (lf 106113677910173) (lf 15704612960) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 1035922479141011500) (lf 1597507) (lf 1597507)) (node (lf 15504007335) (lf 125351037239382) (lf 15504007335) (lf 15504007335)) (node (lf 3440973) (lf 828747003226963980) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 882806691430170636) (lf 1335429)) (node (lf 12013854883) (lf 139653278687332) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150469) (lf 1144040760732860460) (lf 55530505150469) (lf 55530505150469)) (node (lf 1974473) (lf 126458467762272) (lf 1974473) (lf 1974473))) (node (node (lf 112709673787525) (lf 774704906874748956) (lf 6493992586751244533782) (lf 112709673787525)) (node (lf 11611234467) (lf 900803494800850968) (lf 11611234467) (lf 11611234467)) (node (lf 129206509478091) (lf 8486529193584326639668) (lf 129206509478091) (lf 129206509478091)) (node (lf 141303419363505) (lf 90169349013516) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 29139004497941) (lf 1080962874132037639) (lf 7674584212968361459744) (lf 29139004497941)) (node (lf 132503030833297) (lf 810733701276532764) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395921) (lf 119859653034048) (lf 53331750395921) (lf 53331750395921)) (node (lf 3318163) (lf 7674476113383164837896) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635348) (lf 112159246516300) (lf 7305766433879904206896) (lf 1279039888305635348)) (node (lf 12752142490) (lf 981883686356418604) (lf 12752142490) (lf 12752142490)) (node (lf 12913153249393488019486) (lf 139653681840200) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457325) (lf 828759097586614280) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 936831191234035732) (lf 4630585349)) (node (lf 99517413499043) (lf 139654620831864) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 7527136372163099492404) (lf 1630279) (lf 1630279)) (node (lf 15906726117) (lf 17047568602) (lf 15906726117) (lf 15906726117))) (node (node (lf 81605370723245044590002182) (lf 1080949679992307723) (lf 7969759134248457289750) (lf 81605370723245044590002182)) (node (lf 130304007577771) (lf 1026904284635775000) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 864791190456238134) (lf 42336231399437) (lf 42336231399437)) (node (lf 135255098540210) (lf 104463671476246) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 100615985504407) (lf 1026920779927552054) (lf 7674737335355692335136) (lf 100615985504407)) (node (lf 20669964324) (lf 1144019868937879580) (lf 20669964324) (lf 20669964324)) (node (lf 1080978823360118928) (lf 128655746138176) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 131950455947350) (lf 972886383511928902) (lf 6375596055)) (node (lf 140200686117039) (lf 7527136367765052981292) (lf 140200686117039) (lf 140200686117039)) (node (lf 12986944728738332016672) (lf 1117012568046501964) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244351) (lf 7969849198544423469064) (lf 3244351) (lf 3244351)))) (node (node (node (lf 581639) (lf 100064618266635) (lf 936839987327189012) (lf 581639)) (node (lf 56628540203047) (lf 8486276976612030644248) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177349128326) (lf 8855337974269622157364) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090855) (lf 1117024657037197408) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1187857) (lf 128654403534859) (lf 7674728322658879438870) (lf 1187857)) (node (lf 3154468903) (lf 139648178061336) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027697804) (lf 128657491673142) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17249018041) (lf 111061680865316) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330573015638421454868) (lf 105562176749632) (lf 7969885242734605287460) (lf 10330573015638421454868)) (node (lf 135802102669463) (lf 1026906483659030556) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 918844280918343752) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408153) (lf 6125039683181291503624) (lf 3408153) (lf 3408153))) (node (node (lf 53328528793625) (lf 136354072682616) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744825) (lf 1144024268058198060) (lf 141300197744825) (lf 141300197744825)) (node (lf 195719848296484) (lf 1117021364139524172) (lf 195719848296484) (lf 195719848296484)) (node (lf 3260743) (lf 891789696731086860) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 900803497418096664) (lf 936857579513495572) (lf 1138699)) (node (lf 1368201) (lf 1144013271599579160) (lf 1368201) (lf 1368201)) (node (lf 119311039013063) (lf 1080962874132316212) (lf 119311039013063) (lf 119311039013063)) (node (lf 8855513644349823500462) (lf 1117024664687673456) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14026940553) (lf 98961818288139) (lf 828750302701420570) (lf 14026940553)) (node (lf 62125695672337) (lf 7527046286976412385308) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966989007) (lf 1117021362663129142) (lf 14966989007) (lf 14966989007)) (node (lf 1153061708850118846) (lf 130854635290686) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 10404098780955983101962) (lf 119860190306376) (lf 7969885243834116915238) (lf 10404098780955983101962)) (node (lf 16711622839) (lf 8855464061865049227292) (lf 16711622839) (lf 16711622839)) (node (lf 66526426767385) (lf 1080983770759037000) (lf 66526426767385) (lf 66526426767385)) (node (lf 3277089) (lf 6272640657369000624136) (lf 3277089) (lf 3277089))) (node (node (lf 106113677893777) (lf 136348770959456) (lf 106113677893777) (lf 106113677893777)) (node (lf 1450199766641705027) (lf 119858310938668) (lf 1450199766641705027) (lf 1450199766641705027)) (node (lf 131407143526567) (lf 17046437974) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178833) (lf 828750301761896460) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 7674593209172499939340) (lf 286725)) (node (lf 864779649745649808) (lf 128658162089991) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13624729795) (lf 1117012565899018284) (lf 13624729795) (lf 13624729795)) (node (lf 15504023753) (lf 139653278367830) (lf 15504023753) (lf 15504023753))) (node (node (lf 1155211) (lf 83571944194072) (lf 999913472794427412) (lf 1155211)) (node (lf 1351817) (lf 7527136356769936703512) (lf 1351817) (lf 1351817)) (node (lf 14564270277) (lf 1035947773143072820) (lf 14564270277) (lf 14564270277)) (node (lf 62129856716849) (lf 82472499068936) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1543675923) (lf 98965106982964) (lf 7453250302382673575962) (lf 1543675923)) (node (lf 11879702701) (lf 8486276978811053899804) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 8412616123096857378880) (lf 14966972615) (lf 14966972615)) (node (lf 17249067249) (lf 122059750096976) (lf 17249067249) (lf 17249067249))) (node (node (lf 120407060603027) (lf 1035937874518523976) (lf 7305703380186586021930) (lf 120407060603027)) (node (lf 16711622837) (lf 9150620974244193681436) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 1080973869248675912) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 7305658325498614562824) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3457383) (lf 7674701295563557027852) (lf 1597575)) (node (lf 1351717) (lf 131957099724811) (lf 1351717) (lf 1351717)) (node (lf 15369543875) (lf 1144050656337657900) (lf 15369543875) (lf 15369543875)) (node (lf 131407546245291) (lf 1035953273251348580) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 112710479093893) (lf 819740903148535836) (lf 8781388851895389683734) (lf 112710479093893)) (node (lf 8633859947400709554314) (lf 1144024266716020760) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206509461699) (lf 1053968768722321460) (lf 129206509461699) (lf 129206509461699)) (node (lf 17248952529) (lf 111060070252556) (lf 17248952529) (lf 17248952529))) (node (node (lf 30238247673875) (lf 1116991671687872523) (lf 828759099197227040) (lf 30238247673875)) (node (lf 8855301943827497320592) (lf 9150395794262824747036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62128917192721) (lf 1080969471202082880) (lf 62128917192721) (lf 62128917192721)) (node (lf 3514795) (lf 738665108095533064) (lf 3514795) (lf 3514795))) (node (node (lf 10738704538) (lf 1117004866834595916) (lf 7674755358550294872112) (lf 10738704538)) (node (lf 35738356211759) (lf 9150395803058917769260) (lf 35738356211759) (lf 35738356211759)) (node (lf 139652943790286) (lf 112156629188684) (lf 139652943790286) (lf 139652943790286)) (node (lf 3244337) (lf 8191147077034557440008) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 101165807435796) (lf 4630814725)) (node (lf 15369347237) (lf 1053928084912439320) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 8486367063997741006900) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177901) (lf 128658162090080) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 864785690750451723) (lf 882806692101259286) (lf 1695889)) (node (lf 130304007577741) (lf 1026940572009267224) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495237412451287052) (lf 1053952276181876790) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17114783927) (lf 93468823470106) (lf 17114783927) (lf 17114783927))) (node (node (lf 819742003734659206) (lf 1116992772206690358) (lf 828753601907441700) (lf 819742003734659206)) (node (lf 12349513906) (lf 1053952274437046300) (lf 12349513906) (lf 12349513906)) (node (lf 1728659) (lf 9150611986836148224064) (lf 1728659) (lf 1728659)) (node (lf 3326223) (lf 7674521149379438624776) (lf 3326223) (lf 3326223))) (node (node (lf 12819112095) (lf 14630518791) (lf 1071971072872398928) (lf 12819112095)) (node (lf 17114325167) (lf 1053947877464211500) (lf 17114325167) (lf 17114325167)) (node (lf 15369789603) (lf 1080976068271931468) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 7674737322161552801800) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 14630838283) (lf 107764488110100) (lf 1122313)) (node (lf 15503515811) (lf 7084360455804573614104) (lf 15503515811) (lf 15503515811)) (node (lf 48933703852103) (lf 918833286473154612) (lf 48933703852103) (lf 48933703852103)) (node (lf 140203907735759) (lf 1117021365750136932) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214731785) (lf 1116987274916986924) (lf 7674737329858134196246) (lf 2214731785)) (node (lf 12819243183) (lf 1144039659879039000) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 1035927976699232310) (lf 5436465223) (lf 5436465223)) (node (lf 2097388) (lf 12349472816) (lf 2097388) (lf 2097388))) (node (node (lf 119307280507017) (lf 128655746457664) (lf 891813892429758502) (lf 119307280507017)) (node (lf 9076653869361651925158) (lf 1026940572277702684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617996333166656798742) (lf 9150503904843137646664) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3277083) (lf 7231844327605877866504) (lf 3277083) (lf 3277083))) (node (node (lf 53328528744465) (lf 17047437323) (lf 53328528744465) (lf 53328528744465)) (node (lf 141300197695649) (lf 1053954474534076460) (lf 141300197695649) (lf 141300197695649)) (node (lf 1062975421309026468) (lf 14630518870) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490121) (lf 828744804203675660) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 548875) (lf 3408225) (lf 7305676342096147333132) (lf 548875)) (node (lf 2617548835) (lf 1080989262411497483) (lf 2617548835) (lf 2617548835)) (node (lf 15235375299) (lf 1080958476085887020) (lf 15235375299) (lf 15235375299)) (node (lf 16711999689) (lf 131957099724886) (lf 16711999689) (lf 16711999689))) (node (node (lf 1155085) (lf 1026904284635267083) (lf 6125039690877872898070) (lf 1155085)) (node (lf 828759099600830600) (lf 8412580072309605793816) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119311039013001) (lf 139652607934516) (lf 119311039013001) (lf 119311039013001)) (node (lf 202317723467824) (lf 12349145096) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12013723795) (lf 1026919677798285323) (lf 909828290133966874) (lf 12013723795)) (node (lf 16174686383) (lf 1144008873821437980) (lf 16174686383) (lf 16174686383)) (node (lf 44535523156041) (lf 918839882871832640) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248952513) (lf 6051162634893771505672) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698111123) (lf 1117002666804314119) (lf 7674737340853250474026) (lf 14698111123)) (node (lf 16711622809) (lf 139653681479708) (lf 16711622809) (lf 16711622809)) (node (lf 122060489244826) (lf 8855464086054305038408) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162411) (lf 8191102041038283653128) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1335443) (lf 3309935) (lf 8191246158425383026700) (lf 1335443)) (node (lf 55528894275589) (lf 17047568391) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369576645) (lf 819754094670823476) (lf 15369576645) (lf 15369576645)) (node (lf 129207851638955) (lf 139653279334500) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 1026906483658555403) (lf 7305658333195195957270) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 8412634115505134338072) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 1080992565509881908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9445818464107209818288) (lf 1507348) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832446984211) (lf 139650057461812) (lf 909828290536620064) (lf 47832446984211)) (node (lf 12148170899) (lf 8412535038512355262492) (lf 12148170899) (lf 12148170899)) (node (lf 114912858317001) (lf 1026940574693621824) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227913) (lf 882780298318872584) (lf 3227913) (lf 3227913))) (node (node (lf 2214846491) (lf 14630838358) (lf 936853188446388286) (lf 2214846491)) (node (lf 1432179870104141854) (lf 819749696624312364) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 139652943691934) (lf 1117004865827684428) (lf 139652943691934) (lf 139652943691934)) (node (lf 3473717) (lf 909828288926007304) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 999887084514967572) (lf 13221601413)) (node (lf 99517413499013) (lf 6715389545532692463640) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 1144019870548492340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8855504637150434525356) (lf 128658296324192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302663) (lf 94567060389932) (lf 999900282413105174) (lf 1302663)) (node (lf 1062946280693907596) (lf 1117012564556840984) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130305886871749) (lf 9150503894947532996662) (lf 130305886871749) (lf 130305886871749)) (node (lf 25233924184) (lf 96767761055776) (lf 25233924184) (lf 25233924184))) (node (node (lf 48929945346069) (lf 900825487650652224) (lf 8191120070829955956772) (lf 48929945346069)) (node (lf 34638307581975) (lf 8412634117704157593628) (lf 34638307581975) (lf 34638307581975)) (node (lf 14497235140) (lf 1144040762075037760) (lf 14497235140) (lf 14497235140)) (node (lf 3277077) (lf 5903651732698609958920) (lf 3277077) (lf 3277077))) (node (node (lf 14966579355) (lf 125358956404836) (lf 7674737355146901635140) (lf 14966579355)) (node (lf 1581121) (lf 900814489246040108) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 8855464088253328293964) (lf 15772442819) (lf 15772442819)) (node (lf 3522881) (lf 8191264170624869285896) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 17046757387) (lf 118759604551700) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 981883685014241304) (lf 11879637157) (lf 11879637157)) (node (lf 48933166948361) (lf 9150503893848021368884) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411994799) (lf 1144050660095754340) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5436088337) (lf 819754097556504628) (lf 7674755344256643710998) (lf 5436088337)) (node (lf 16040452267) (lf 1117021360649863192) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 8855464076158700388406) (lf 6375989323) (lf 6375989323)) (node (lf 141304358887615) (lf 13289062470) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 828750302635278472) (lf 1116998269764829248) (lf 7305766428382346068006) (lf 828750302635278472)) (node (lf 9076653868811560468630) (lf 139652607737884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348761) (lf 128656282927176) (lf 53332287348761) (lf 53332287348761)) (node (lf 3473693) (lf 7969714090555602108424) (lf 3473693) (lf 3473693))) (node (node (lf 87046200935750735069642768) (lf 125351037239307) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1153027620231119008) (lf 119858310856748) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 196819964190758) (lf 131956025983062) (lf 196819964190758) (lf 196819964190758)) (node (lf 3293515) (lf 7674521151578461880332) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 8191120057635816423436) (lf 1106053)) (node (lf 12013838499) (lf 139653278367751) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 9150611975841031946284) (lf 55530505150531) (lf 55530505150531)) (node (lf 2040037) (lf 139654083772502) (lf 2040037) (lf 2040037))) (node (node (lf 81000833945388945089052676) (lf 1116976279800709144) (lf 7969714098252183502870) (lf 81000833945388945089052676)) (node (lf 1342097980609806346) (lf 1144019868669444120) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1663051) (lf 1080962874132398132) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 9395404812) (lf 16175194321) (lf 16175194321))) (node (node (lf 945853788618670227) (lf 128654941151284) (lf 7674737332057157451802) (lf 945853788618670227)) (node (lf 16174686381) (lf 7527082315773431414812) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395977) (lf 8855355995265201438784) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 828739306377019400) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 139651399606344) (lf 909828291610361904) (lf 18143888236557)) (node (lf 12819194011) (lf 6715425585324827770924) (lf 12819194011) (lf 12819194011)) (node (lf 1826911) (lf 1144040762611908680) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7231889363602151653384) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3457393) (lf 747680004065902612) (lf 872488965)) (node (lf 11611185315) (lf 1117024658312331376) (lf 11611185315) (lf 11611185315)) (node (lf 125907840311429) (lf 8855256909476329340980) (lf 125907840311429) (lf 125907840311429)) (node (lf 1062978719843958954) (lf 139653413552230) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 139275) (lf 128653329661963) (lf 8781397859094644441110) (lf 139275)) (node (lf 1351104630041640972) (lf 1144026465739309080) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1679437) (lf 1144046258827952180) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 90170020102166) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 100064618528822) (lf 1071957877122252832) (lf 84023517546408279781031942)) (node (lf 1466531) (lf 8412580074508629049372) (lf 1466531) (lf 1466531)) (node (lf 1080978823360118984) (lf 1117012567241195584) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3195149) (lf 999873890375335944) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 126452897726550) (lf 936856486981271620) (lf 2080595991)) (node (lf 12953575583) (lf 9150404810258172526636) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 1035947774753685580) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424567) (lf 1071957875511640072) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 83571943604235) (lf 101166210138132) (lf 73735)) (node (lf 8412526040113556504708) (lf 981879286967664664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 900818887963639860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503521126143398363182) (lf 131957099724896) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695903) (lf 119858311290924) (lf 8781505945485701529622) (lf 1695903)) (node (lf 3288719399) (lf 128653061783576) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 119858982027318) (lf 130305886822541) (lf 130305886822541)) (node (lf 17249018103) (lf 118757993938976) (lf 17249018103) (lf 17249018103))) (node (node (lf 18143619751945) (lf 119859653435456) (lf 936849888569327652) (lf 18143619751945)) (node (lf 170427993604118) (lf 1144026466007744540) (lf 170427993604118) (lf 170427993604118)) (node (lf 1769668) (lf 9150666030031676768320) (lf 1769668) (lf 1769668)) (node (lf 3227927) (lf 7969687068957837836296) (lf 3227927) (lf 3227927))) (node (node (lf 1318945) (lf 15705260043) (lf 7969930297422576746566) (lf 1318945)) (node (lf 1441187619047604256) (lf 1053952275510788140) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 23891583044) (lf 9150621000632472748108) (lf 23891583044) (lf 23891583044)) (node (lf 3227973) (lf 8191327221019652587528) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490004101) (lf 810731505138958360) (lf 891820483057057812) (lf 13490004101)) (node (lf 11879637129) (lf 1053941279052169240) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614661) (lf 1026919677798563892) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773452463) (lf 9150666050922397696102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11879456909) (lf 918833289090400308) (lf 8781587010278994346006) (lf 11879456909)) (node (lf 1450033) (lf 1144050654995480600) (lf 1450033) (lf 1450033)) (node (lf 7449862223) (lf 8855473083357955145782) (lf 7449862223) (lf 7449862223)) (node (lf 140204310257855) (lf 14899675230) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7969822190145161576584) (lf 918844284206678088) (lf 7969876236634862157862) (lf 7969822190145161576584)) (node (lf 106115288719513) (lf 139648446496796) (lf 106115288719513) (lf 106115288719513)) (node (lf 66526963769417) (lf 119860189986888) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178785) (lf 6493992579054663139336) (lf 3178785) (lf 3178785))) (node (node (lf 106113677910169) (lf 131950455947360) (lf 106113677910169) (lf 106113677910169)) (node (lf 4765294659) (lf 1080958476085805100) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 15704260694) (lf 16577847527) (lf 16577847527)) (node (lf 3457357) (lf 7305604284502109274124) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 891813890684928012) (lf 1597573)) (node (lf 15235080355) (lf 1117019160485757030) (lf 15235080355) (lf 15235080355)) (node (lf 11953832472922519257092) (lf 1117021361992040492) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2040009) (lf 15705260128) (lf 2040009) (lf 2040009))) (node (node (lf 95118293082253) (lf 774704900767711243) (lf 828752501456273430) (lf 95118293082253)) (node (lf 129204227498147) (lf 8412616101106624823320) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410282221763) (lf 1053967669210677300) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507191877809) (lf 93467883945996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 29139004465157) (lf 1080962875676033076) (lf 828753601639006240) (lf 29139004465157)) (node (lf 12953460881) (lf 8412526031313100505116) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418129) (lf 105559559422016) (lf 62127843418129) (lf 62127843418129)) (node (lf 3326211) (lf 7969624018563054534664) (lf 3326211) (lf 3326211))) (node (node (lf 1279039888305635340) (lf 1026932874287022156) (lf 7674728336952530599984) (lf 1279039888305635340)) (node (lf 12752076954) (lf 810742497369554988) (lf 12752076954) (lf 12752076954)) (node (lf 1576312652513787934) (lf 9150666034429723279432) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3506477) (lf 7231916385199915925512) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 972859988789870612) (lf 1409392645)) (node (lf 125905692565667) (lf 139654620708875) (lf 125905692565667) (lf 125905692565667)) (node (lf 47833655337027) (lf 864790090273521716) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906726093) (lf 1117024663613931632) (lf 15906726093) (lf 15906726093))) (node (node (lf 1187979) (lf 1116978477548142603) (lf 7305703369191469744150) (lf 1187979)) (node (lf 95119232770189) (lf 128653061701656) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 8412580088802280210486) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114800375) (lf 107762206408726) (lf 17114800375) (lf 17114800375))) (node (node (lf 6715326495144419672198) (lf 1035927978913873974) (lf 7969885240535582031904) (lf 6715326495144419672198)) (node (lf 20669964308) (lf 900805693153017884) (lf 20669964308) (lf 20669964308)) (node (lf 1080978823360086160) (lf 1116998268757999680) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3211535) (lf 6493929528659879837704) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 136348502523990) (lf 999907981276201030) (lf 6375858207)) (node (lf 140200686117023) (lf 864785692227010604) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401054597152) (lf 139652608131148) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277119) (lf 8191210127429340741640) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1122439) (lf 105562176487435) (lf 882802288551657492) (lf 1122439)) (node (lf 10846928735012479320070) (lf 1053936881005592600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 9150485879449511854132) (lf 1646665) (lf 1646665)) (node (lf 140203907735787) (lf 139654083772512) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1140957193) (lf 1080958476085461003) (lf 7969876227838769135638) (lf 1140957193)) (node (lf 4228243499) (lf 8486529178191163850776) (lf 4228243499) (lf 4228243499)) (node (lf 1062962225558880396) (lf 1080983769551077430) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956054201) (lf 114360215797796) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330573015638421454856) (lf 1026926277217255488) (lf 8191246171619522560036) (lf 10330573015638421454856)) (node (lf 100617327796375) (lf 128653330137116) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 981896882375196744) (lf 52232641372183) (lf 52232641372183)) (node (lf 3490073) (lf 6272613635771236352008) (lf 3490073) (lf 3490073))) (node (node (lf 53330676293663) (lf 136354072559627) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 918828887755554860) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789637) (lf 139653681872972) (lf 15369789637) (lf 15369789637)) (node (lf 3293511) (lf 936825693675880460) (lf 3293511) (lf 3293511)))) (node (node (node (lf 106507) (lf 918817895927611416) (lf 972886377069330452) (lf 106507)) (node (lf 12416589989) (lf 819738701508034584) (lf 12416589989) (lf 12416589989)) (node (lf 14564270279) (lf 1116991671688151092) (lf 14564270279) (lf 14564270279)) (node (lf 9372026984762365821102) (lf 139654084771952) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 11879587985) (lf 119858847449095) (lf 7305631313796454940698) (lf 11879587985)) (node (lf 62126769446929) (lf 774704903586414620) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040730831) (lf 139653681692726) (lf 16040730831) (lf 16040730831)) (node (lf 1153061708849987774) (lf 108864805060676) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1270031589404983306) (lf 119860189790219) (lf 8191246172719034187814) (lf 1270031589404983306)) (node (lf 136901614297241) (lf 9150611967044938924060) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711885001) (lf 1117012567778066504) (lf 16711885001) (lf 16711885001)) (node (lf 3195173) (lf 6494001586253917896712) (lf 3195173) (lf 3195173))) (node (node (lf 106113677861009) (lf 17046757472) (lf 106113677861009) (lf 106113677861009)) (node (lf 13356277955) (lf 1026940573351444524) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 1035953265466703958) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342673) (lf 7305631306099873546252) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548869) (lf 3293535) (lf 6494019602851450667020) (lf 548869)) (node (lf 864779649745617040) (lf 128658162376804) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 14161600707) (lf 139652607868972) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 128658296324182) (lf 1892581) (lf 1892581))) (node (node (lf 1269899) (lf 83569326358539) (lf 1071971067906097172) (lf 1269899)) (node (lf 1515697) (lf 864774697110732824) (lf 1515697) (lf 1515697)) (node (lf 119310502109321) (lf 128657491656756) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317723713616) (lf 87970057289736) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1812111379) (lf 98962489376779) (lf 7674611231267590848538) (lf 1812111379)) (node (lf 106114751783085) (lf 1053936881274028060) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714439) (lf 1053952276852965440) (lf 16040714439) (lf 16040714439)) (node (lf 17249067201) (lf 5534653800828964536328) (lf 17249067201) (lf 17249067201))) (node (node (lf 14698127515) (lf 128656283328584) (lf 891813892698193962) (lf 14698127515)) (node (lf 12953526425) (lf 1144040759659118620) (lf 12953526425) (lf 12953526425)) (node (lf 122610245001371) (lf 1117002666804510792) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7453232278088559411208) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3162479) (lf 7453376395475658784780) (lf 1204363)) (node (lf 29140078338083) (lf 136355146424440) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758963909) (lf 7084369478396991160372) (lf 13758963909) (lf 13758963909)) (node (lf 130307900137643) (lf 128658163056740) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112711552835717) (lf 900805696441352220) (lf 6494001593950499291158) (lf 112711552835717)) (node (lf 1417261) (lf 918817892639277080) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 8855473082258443518004) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952497) (lf 114358605185036) (lf 17248952497) (lf 17248952497))) (node (node (lf 47830433718291) (lf 1116991672963498036) (lf 7674638256163890004000) (lf 47830433718291)) (node (lf 12282405043) (lf 1144013271868014620) (lf 12282405043) (lf 12282405043)) (node (lf 101553310987325458780586000) (lf 1116998268757917760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3547567) (lf 747672307484491784) (lf 3547567) (lf 3547567))) (node (node (lf 87971467575436) (lf 1117004865827602443) (lf 7969930285327948841008) (lf 87971467575436)) (node (lf 35738356211743) (lf 1144013272941756460) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610177917086) (lf 1026932871938097228) (lf 122610177917086) (lf 122610177917086)) (node (lf 3309873) (lf 855785093397463048) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3473785) (lf 891800691847462932) (lf 9463472261)) (node (lf 12148056197) (lf 9150287705672744402968) (lf 12148056197) (lf 12148056197)) (node (lf 56630687883331) (lf 1053947878001082420) (lf 56630687883331) (lf 56630687883331)) (node (lf 15906676941) (lf 1080989262411497568) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302667) (lf 900814492534374444) (lf 891813891356016662) (lf 1302667)) (node (lf 130303739076749) (lf 1035947771264024600) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061920055308) (lf 981896881167237174) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16577781943) (lf 12349292570) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 1116992771199516683) (lf 7305658340891777351716) (lf 1253401)) (node (lf 12148162724) (lf 9150485866255372320796) (lf 12148162724) (lf 12148162724)) (node (lf 14698569923) (lf 1144039662563393600) (lf 14698569923) (lf 14698569923)) (node (lf 3178773) (lf 7969669054559328321544) (lf 3178773) (lf 3178773))) (node (node (lf 14966595743) (lf 14630518795) (lf 999917876880851032) (lf 14966595743)) (node (lf 17114325151) (lf 8855301941074556616748) (lf 17114325151) (lf 17114325151)) (node (lf 15772475619) (lf 1117004865827766348) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 7969885227341442498568) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 9060483083) (lf 108863999754260) (lf 40133852274697)) (node (lf 12282355879) (lf 7379508360984463310872) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 8412634130898297126964) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735727) (lf 139653682069604) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473609) (lf 139649519812615) (lf 7969885235038023893014) (lf 3288473609)) (node (lf 16040468655) (lf 8855473066865280729112) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 128655075049526) (lf 6376005711) (lf 6376005711)) (node (lf 141304358953199) (lf 108863462883376) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 119309428007063) (lf 128655745875979) (lf 936849888703545382) (lf 119309428007063)) (node (lf 9076653869361651925142) (lf 128657491460124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 1144026468960534600) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 7305631303900850290696) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293657) (lf 17047437451) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 8855355984270085161004) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 125358956118102) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 7231799293808627335180) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 286739) (lf 3440993) (lf 7453250294686092181516) (lf 286739)) (node (lf 2885984291) (lf 1117018060974129252) (lf 2885984291) (lf 2885984291)) (node (lf 8338874188302428700867) (lf 1116987273641721900) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 136355146301526) (lf 2040039) (lf 2040039))) (node (node (lf 42333143965709) (lf 1035911486239457304) (lf 828750302432985110) (lf 42333143965709)) (node (lf 1400875) (lf 1053947876122034200) (lf 1400875) (lf 1400875)) (node (lf 14027399305) (lf 1026919677798645812) (lf 14027399305) (lf 14027399305)) (node (lf 16175194349) (lf 108860778528776) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 1026919680415924276) (lf 936849887898239002) (lf 14161207443)) (node (lf 132504104607919) (lf 6715425576528734748700) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412361) (lf 981896881838325824) (lf 53331750412361) (lf 53331750412361)) (node (lf 1157564758855909568) (lf 6124949611188743929864) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 8043492070650799079562) (lf 1117002667811340360) (lf 7674755355251759988778) (lf 8043492070650799079562)) (node (lf 9150449853405433594008) (lf 9150666010240467468316) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122060489179290) (lf 9150611991234194735176) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195179) (lf 8781397851398063046664) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597587) (lf 3342703) (lf 7969930265536739541004) (lf 1597587)) (node (lf 10773132750418740527108) (lf 17047568395) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495621) (lf 8412535051706494795828) (lf 13490495621) (lf 13490495621)) (node (lf 1071986469458690250) (lf 128658297274470) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7527046280383705464964) (lf 1026906486276390940) (lf 7674593214670058078230) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 1053954473191899160) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 1117021362528911412) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023651) (lf 13288128532) (lf 2023651) (lf 2023651))) (node (node (lf 47832447049751) (lf 864791193073483830) (lf 936849888300892192) (lf 47832447049751)) (node (lf 1499315) (lf 1053942378832248860) (lf 1499315) (lf 1499315)) (node (lf 132505178595533) (lf 1035947773948379200) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260681) (lf 891787497707831304) (lf 3260681) (lf 3260681))) (node (node (lf 2214846487) (lf 9060483158) (lf 972881985465417790) (lf 2214846487)) (node (lf 1432179319744348190) (lf 8412535047308448284716) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 53332690018385) (lf 139651667640396) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506485) (lf 936849886690279432) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 101166075904020) (lf 13221798021)) (node (lf 125906229502117) (lf 7084324427007554584600) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 7527172400960118521908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 1080990361923141728) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 119858310512647) (lf 7305766419586253045782) (lf 1433735)) (node (lf 1062944631225090188) (lf 139652607705112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 119858981945398) (lf 112713566560397) (lf 112713566560397)) (node (lf 3080313) (lf 12349341728) (lf 3080313) (lf 3080313))) (node (node (lf 18143619768329) (lf 918839886160166976) (lf 7305703376888051138596) (lf 18143619768329)) (node (lf 1396149973036613654) (lf 1053954473460334620) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 1769682) (lf 1080992566315188288) (lf 1769682) (lf 1769682)) (node (lf 3293461) (lf 6125012661583527231496) (lf 3293461) (lf 3293461))) (node (node (lf 12819095703) (lf 125358956118027) (lf 7969885260326791331908) (lf 12819095703)) (node (lf 35738356162593) (lf 981894681472860204) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442787) (lf 9150611993433217990732) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 7969930263337716285448) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 702645113813434392) (lf 130854232637460) (lf 9740205143286557491204)) (node (lf 11208532105) (lf 810731502253277208) (lf 11208532105) (lf 11208532105)) (node (lf 48933703852041) (lf 1144026467618357300) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203773485263) (lf 1080992568865325158) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 5436219409) (lf 864790088797028363) (lf 8781559988681230073878) (lf 5436219409)) (node (lf 12819226791) (lf 139653681446936) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 9150611981338590085174) (lf 7449731147) (lf 7449731147)) (node (lf 141304358756543) (lf 13557497930) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 972865490711134344) (lf 1116998268757737483) (lf 8191210143922015158310) (lf 972865490711134344)) (node (lf 12416639157) (lf 1026906483659112476) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882121) (lf 1080973869248593992) (lf 66526426882121) (lf 66526426882121)) (node (lf 3490077) (lf 8191075019440519381000) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972919787536) (lf 126452897726560) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1153027620231053472) (lf 94564443144236) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 196819494158374) (lf 136354072559702) (lf 196819494158374) (lf 196819494158374)) (node (lf 3342667) (lf 7969669056758351577100) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 828759097855049740) (lf 1138821)) (node (lf 15235063971) (lf 139653278654564) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 1144039661221216300) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876169) (lf 139654620708950) (lf 1876169) (lf 1876169))) (node (node (lf 81000834017446539126980612) (lf 139648178380824) (lf 8191075027137100775446) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 7527172385566955733016) (lf 11745468587) (lf 11745468587)) (node (lf 12175202411205714526218) (lf 1116991671688233012) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194289) (lf 84671790792716) (lf 16175194289) (lf 16175194289))) (node (node (lf 29139004465171) (lf 128654940471307) (lf 8191246166121964421146) (lf 29139004465171)) (node (lf 106114751766673) (lf 810733700605444124) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 9150503900445091135552) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260675) (lf 7231754255613330292744) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 139651399639112) (lf 936849889374634032) (lf 15944730714125)) (node (lf 12013887643) (lf 7379508371979579588652) (lf 12013887643) (lf 12013887643)) (node (lf 53332690001999) (lf 1080992566852059208) (lf 53332690001999) (lf 53332690001999)) (node (lf 3391789) (lf 7674611221371986198536) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 101165136265236) (lf 1409359877)) (node (lf 12148056227) (lf 139654083772427) (lf 12148056227) (lf 12148056227)) (node (lf 15369543813) (lf 9150404814656219037748) (lf 15369543813) (lf 15369543813)) (node (lf 1071985919098699946) (lf 131957100593264) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385055) (lf 128653330571292) (lf 6494019608349008805910) (lf 385055)) (node (lf 1351106279510409228) (lf 119856968679448) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535388921925) (lf 1144050656874528820) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 91269531746326) (lf 1859763) (lf 1859763))) (node (node (lf 87421443301523) (lf 119858982346806) (lf 7305793446681575456800) (lf 87421443301523)) (node (lf 1466515) (lf 1053947876390469660) (lf 1466515) (lf 1466515)) (node (lf 941365585509941392) (lf 139652608032832) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3244301) (lf 5903633718300100444168) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 126453166162006) (lf 1071964475802632260) (lf 4228112411)) (node (lf 17114341567) (lf 1144014372453400620) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315872) (lf 128657491853388) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522871) (lf 7231979435594699227144) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 85770966892555) (lf 882796790993436692) (lf 188423)) (node (lf 1368103) (lf 774702705234247704) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 8412616116499787612212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13503521126143398363182) (lf 136355146301536) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1695919) (lf 94564442800139) (lf 7305793441184017317910) (lf 1695919)) (node (lf 4228259887) (lf 1080947480969609240) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697860) (lf 1026940574022533174) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712130777) (lf 91270471270436) (lf 16712130777) (lf 16712130777))) (node (node (lf 48929945329673) (lf 119859652853771) (lf 7305766427282834440228) (lf 48929945329673)) (node (lf 105015777091735) (lf 119857237114908) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721031) (lf 1144046259633258560) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277079) (lf 8191047997842755108872) (lf 3277079) (lf 3277079))) (node (node (lf 35736342749213) (lf 131956025982987) (lf 8191327255104513048646) (lf 35736342749213)) (node (lf 175926222913568) (lf 8855337969871575646252) (lf 175926222913568) (lf 175926222913568)) (node (lf 23891583012) (lf 1144040762880344140) (lf 23891583012) (lf 23891583012)) (node (lf 3162439) (lf 8781623031379431981064) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13490135177) (lf 819738704125280280) (lf 936856480001851412) (lf 13490135177)) (node (lf 1450151) (lf 8855247886883911794712) (lf 1450151) (lf 1450151)) (node (lf 119310502125765) (lf 1035926877187522612) (lf 119310502125765) (lf 119310502125765)) (node (lf 9372026984762366017742) (lf 1144046262183395430) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14026940557) (lf 918833285130780683) (lf 8191327228716233981974) (lf 14026940557)) (node (lf 62126769446959) (lf 6641602571436743295004) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448523) (lf 1144040761403949110) (lf 14027448523) (lf 14027448523)) (node (lf 140203773386943) (lf 15973417070) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 972878685320454280) (lf 109960223178824) (lf 7453376409769309945894) (lf 972878685320454280)) (node (lf 136902151184567) (lf 8486529180390187106332) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287234073) (lf 1026940575230492744) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211553) (lf 828752500516749320) (lf 3211553) (lf 3211553))) (node (node (lf 88521223381137) (lf 136348502524000) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033730115) (lf 1116987273641639980) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 131948912312406) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 7453178237092054122508) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 909828289194442764) (lf 1138823)) (node (lf 12013887651) (lf 1117019160754192486) (lf 12013887651) (lf 12013887651)) (node (lf 13490495683) (lf 139653681610796) (lf 13490495683) (lf 13490495683)) (node (lf 1117024664420122824) (lf 131956025983072) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 112710479126669) (lf 810733703893778460) (lf 7305649325995941199894) (lf 112710479126669)) (node (lf 15772000427) (lf 1053952274168610840) (lf 15772000427) (lf 15772000427)) (node (lf 129206375243971) (lf 8855464075059188760628) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175177937) (lf 96766418878476) (lf 16175177937) (lf 16175177937))) (node (node (lf 10182728842672787832836) (lf 1080962874132037643) (lf 7674593220167616217120) (lf 10182728842672787832836)) (node (lf 16174817457) (lf 8486313007608072929308) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 1026926274868330560) (lf 62128917192777) (lf 62128917192777)) (node (lf 3350935) (lf 8190984947447971807240) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 1026932871938015243) (lf 7674737344151785357360) (lf 1279038238836817932)) (node (lf 11946770586) (lf 8412526040109193527340) (lf 11946770586) (lf 11946770586)) (node (lf 1576312102153994270) (lf 1144046260170129480) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3522861) (lf 7305703361494888349704) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3375481) (lf 999881586956746772) (lf 2483134469)) (node (lf 125906229436579) (lf 6641530511643681980440) (lf 125906229436579) (lf 125906229436579)) (node (lf 56629748359235) (lf 981890283963154484) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726061) (lf 139654084640880) (lf 15906726061) (lf 15906726061))) (node (node (lf 1187975) (lf 139648446816284) (lf 7674638250666331865110) (lf 1187975)) (node (lf 130303739125925) (lf 1116976278525362200) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495239061920104516) (lf 8486367065097252634678) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16712130791) (lf 114359276273686) (lf 16712130791) (lf 16712130791))) (node (node (lf 711652314142883974) (lf 128655075369014) (lf 8191246169420499304480) (lf 711652314142883974)) (node (lf 169328347742228) (lf 981894680399118364) (lf 169328347742228) (lf 169328347742228)) (node (lf 1080978823225868432) (lf 139650862415936) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3244303) (lf 828744803935240200) (lf 3244303) (lf 3244303))) (node (node (lf 86441664369572614550798358) (lf 136348770959446) (lf 1071965575314260038) (lf 86441664369572614550798358)) (node (lf 12819292335) (lf 981890283426283564) (lf 12819292335) (lf 12819292335)) (node (lf 15504023779) (lf 1026932871938179148) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 7674728314962298044424) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1237127) (lf 109960223064075) (lf 891809487940616212) (lf 1237127)) (node (lf 10847144907794593103878) (lf 8855211858086892765208) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1144024268595068980) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090831) (lf 139654620708960) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 2214731789) (lf 1080958477897957420) (lf 8191237156723686408214) (lf 2214731789)) (node (lf 4228243495) (lf 1053967667331629080) (lf 4228243495) (lf 4228243495)) (node (lf 1062963875027648652) (lf 1117012566570106934) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16711884985) (lf 12349390886) (lf 16711884985) (lf 16711884985))) (node (node (lf 10330573015638421438472) (lf 1026926274868150283) (lf 7969930278730879074340) (lf 10330573015638421438472)) (node (lf 105015642742935) (lf 1116978477548617756) (lf 105015642742935) (lf 105015642742935)) (node (lf 1540282755513507910) (lf 918844281589432392) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3522841) (lf 6493974564656153624584) (lf 3522841) (lf 3522841))) (node (node (lf 35736342732825) (lf 136354072715384) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744817) (lf 981896880496148524) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676933) (lf 9150666036628746534988) (lf 15906676933) (lf 15906676933)) (node (lf 3342663) (lf 6051207673089068548108) (lf 3342663) (lf 3342663)))) (node (node (node (lf 221195) (lf 83571944112152) (lf 999907975236206612) (lf 221195)) (node (lf 11879620745) (lf 8412535036313332006936) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013061) (lf 139650057027636) (lf 119311039013061) (lf 119311039013061)) (node (lf 9372026984762097385646) (lf 139654621642872) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14027071633) (lf 119858848129076) (lf 6272631660065350516762) (lf 14027071633)) (node (lf 11215908654132681342992) (lf 981879287236100124) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 13893198023) (lf 1144046258962169910) (lf 13893198023) (lf 13893198023)) (node (lf 1153061708313116862) (lf 114362497499206) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 87421711769747) (lf 119860190339144) (lf 7674755353052736733222) (lf 87421711769747)) (node (lf 12953526453) (lf 1144039660147474460) (lf 12953526453) (lf 12953526453)) (node (lf 14564270233) (lf 139652608098376) (lf 14564270233) (lf 14564270233)) (node (lf 3227941) (lf 828753600028393480) (lf 3227941) (lf 3227941))) (node (node (lf 7084274890716363292816) (lf 17046437899) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 13624713411) (lf 1035947772606201900) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 128658162090070) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 7674566187574735667212) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 828755799320117260) (lf 155659)) (node (lf 864779649611399312) (lf 128658162089995) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 15235342531) (lf 1026915279752134700) (lf 15235342531) (lf 15235342531)) (node (lf 16712081639) (lf 1080990361923141718) (lf 16712081639) (lf 16712081639))) (node (node (lf 1400971) (lf 83572212629528) (lf 7305604289999667413014) (lf 1400971)) (node (lf 1450121) (lf 981890282084106264) (lf 1450121) (lf 1450121)) (node (lf 13490495625) (lf 1080983769416859700) (lf 13490495625) (lf 13490495625)) (node (lf 202317723713584) (lf 90169080578056) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812127763) (lf 98965375418420) (lf 7305703371390492999706) (lf 1812127763)) (node (lf 132503030849709) (lf 8855211860285916020764) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040845519) (lf 9150485886046581620800) (lf 16040845519) (lf 16040845519)) (node (lf 17249018097) (lf 5682227753418909384712) (lf 17249018097) (lf 17249018097))) (node (node (lf 10671579283) (lf 128656282812427) (lf 936849888971980842) (lf 10671579283)) (node (lf 16711688377) (lf 1080992563899269148) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 139651399286856) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 7674593206973476683784) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3211631) (lf 7674737324360576057356) (lf 1335435)) (node (lf 55528894275619) (lf 136355146301451) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907840344261) (lf 819754093999734836) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407411962027) (lf 1080989269525135460) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 85770967367708) (lf 828753600967917590) (lf 112711552966797)) (node (lf 26941055131685) (lf 981896879153971224) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 9150620987438333214772) (lf 129207314768067) (lf 129207314768067)) (node (lf 16174948529) (lf 118756651761676) (lf 16174948529) (lf 16174948529))) (node (node (lf 30238650343447) (lf 139650057429044) (lf 855785095008075808) (lf 30238650343447)) (node (lf 1482931) (lf 981884784794320924) (lf 1482931) (lf 1482931)) (node (lf 101553901283135817486237712) (lf 139650862334016) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3178761) (lf 792708304429285384) (lf 3178761) (lf 3178761))) (node (node (lf 10537353356) (lf 1117004867103031372) (lf 891817192172601406) (lf 10537353356)) (node (lf 11732417495893667069982) (lf 7379517379178834346028) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 139652943790238) (lf 128656551362636) (lf 139652943790238) (lf 139652943790238)) (node (lf 3391797) (lf 882806691161735176) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 936836688792256532) (lf 13221568645)) (node (lf 15369412773) (lf 1144000077459849240) (lf 15369412773) (lf 15369412773)) (node (lf 56630687948871) (lf 8855301945472603127860) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676909) (lf 1117018059967332448) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 918828887084204043) (lf 936849887629803542) (lf 1433739)) (node (lf 792728653582860428) (lf 128657491427352) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 8412634131997808754742) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144050661371723958) (lf 111061009776666) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 18143619768341) (lf 139650190983175) (lf 7305676355290286866468) (lf 18143619768341)) (node (lf 12349513892) (lf 1144024266984456220) (lf 12349513892) (lf 12349513892)) (node (lf 14698569875) (lf 1053968769527627840) (lf 14698569875) (lf 14698569875)) (node (lf 3195157) (lf 8191029983444245594120) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 14630871136) (lf 7453376422963449479230) (lf 10671579287)) (node (lf 140200551833775) (lf 9150449846254446313516) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007363) (lf 139651667722316) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 8191246156226359771144) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9739988966106397196292) (lf 131950455947275) (lf 111063023042580) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 7527082313574408159256) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964745) (lf 1053954475070947380) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485287) (lf 9150666049822886068324) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 5435957257) (lf 139649519812619) (lf 8191246163922941165590) (lf 5435957257)) (node (lf 11745452199) (lf 1144040759390683160) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 139650191327286) (lf 7449747535) (lf 7449747535)) (node (lf 141304358953183) (lf 114361021104176) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 119307817394313) (lf 128655746490432) (lf 972878685722574886) (lf 119307817394313)) (node (lf 9076626847213796245654) (lf 1080983767806246940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 119860189904968) (lf 53332287348809) (lf 53332287348809)) (node (lf 3391773) (lf 7453205256490795139080) (lf 3391773) (lf 3391773))) (node (node (lf 53330676293649) (lf 125351037239303) (lf 53330676293649) (lf 53330676293649)) (node (lf 869299194036617376) (lf 9150503889449974857772) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808136231) (lf 126458467762262) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 7305586270103599759372) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3473761) (lf 7674611223571009454092) (lf 548883)) (node (lf 2886000675) (lf 1117018059967332363) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 139649520238636) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 17047568470) (lf 1892553) (lf 1892553))) (node (node (lf 42334217805837) (lf 1080947482513244184) (lf 7305631311597431685142) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 8855301930079440338968) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14564270217) (lf 1035926877187604532) (lf 14564270217) (lf 14564270217)) (node (lf 132507192107185) (lf 114358336749576) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 1035926879402246196) (lf 7305793443383040573466) (lf 12013756563)) (node (lf 12953460909) (lf 7084360458003596869660) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 8412634137495366893632) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162371) (lf 6272523563778688778248) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 1117002666804314123) (lf 882806693846089776) (lf 1286173)) (node (lf 12819259563) (lf 1144046257217339420) (lf 12819259563) (lf 12819259563)) (node (lf 120410617757850) (lf 1144039663100264520) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244331) (lf 6494019600652427411464) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597603) (lf 3408241) (lf 8191291194421656813580) (lf 1597603)) (node (lf 10773348923200854310916) (lf 1117024658043895920) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369609413) (lf 8486322028001467220020) (lf 15369609413) (lf 15369609413)) (node (lf 1071986469458690218) (lf 1080990369036763238) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7527046286980976582794) (lf 1035913685262712860) (lf 7969741119849947774998) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 8855355973274968883224) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8634058123378647646346) (lf 139653681676340) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023635) (lf 13959299092) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 900819990092513334) (lf 972878685319921696) (lf 84022336846697872777953286)) (node (lf 12282388643) (lf 864776896133988380) (lf 12282388643) (lf 12282388643)) (node (lf 114912724066449) (lf 128657491755072) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293449) (lf 936823494652624904) (lf 3293449) (lf 3293449))) (node (node (lf 4228128799) (lf 125353386082390) (lf 891820490707484740) (lf 4228128799)) (node (lf 12953575607) (lf 1053942379905990700) (lf 12953575607) (lf 12953575607)) (node (lf 53332690018337) (lf 119860458422348) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522869) (lf 972878683709308936) (lf 3522869) (lf 3522869)))) (node (node (node (lf 882795696314450053) (lf 3416479) (lf 891802890870751252) (lf 882795696314450053)) (node (lf 125905692565637) (lf 7379472332187444281368) (lf 125905692565637) (lf 125905692565637)) (node (lf 113812943986883) (lf 900818887292551220) (lf 113812943986883) (lf 113812943986883)) (node (lf 62129856897103) (lf 1117019159478976608) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695879) (lf 119858311258156) (lf 7969849206241004863510) (lf 1695879)) (node (lf 1062946280693858444) (lf 1026904284635856920) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306155323589) (lf 1035927976699150390) (lf 130306155323589) (lf 130306155323589)) (node (lf 25233924184) (lf 108862389141536) (lf 25233924184) (lf 25233924184))) (node (node (lf 48930482233367) (lf 105562176667712) (lf 7674638258362913259556) (lf 48930482233367)) (node (lf 170428463505446) (lf 8855355975473992138780) (lf 170428463505446) (lf 170428463505446)) (node (lf 14497235140) (lf 1117021363334217792) (lf 14497235140) (lf 14497235140)) (node (lf 3162391) (lf 7231817306008113594376) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 125358956437604) (lf 8191246189211708604484) (lf 14966579351)) (node (lf 175926223028272) (lf 900814489917128748) (lf 175926223028272) (lf 175926223028272)) (node (lf 8634112179769926238370) (lf 1144039663368699980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3457347) (lf 8191291192222633558024) (lf 3457347) (lf 3457347)))) (node (node (node (lf 9740205143287027277830) (lf 774702707851493400) (lf 891817184522125332) (lf 9740205143287027277830)) (node (lf 1368229) (lf 8412526029114077249560) (lf 1368229) (lf 1368229)) (node (lf 12101460473106039095364) (lf 119858847727668) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 140203773485231) (lf 1117021365884354662) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9731940489) (lf 900818890580885556) (lf 7969930271034297679894) (lf 9731940489)) (node (lf 16040452263) (lf 9150666008041444212760) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1144039661892304950) (lf 6375989319) (lf 6375989319)) (node (lf 140204310388959) (lf 13960151120) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 972878685320454294) (lf 139650862735424) (lf 7305793449980110340134) (lf 972878685320454294)) (node (lf 136901614297269) (lf 128653330219036) (lf 136901614297269) (lf 136901614297269)) (node (lf 48934106505241) (lf 1117002666804428872) (lf 48934106505241) (lf 48934106505241)) (node (lf 3522845) (lf 8781370829800298774536) (lf 3522845) (lf 3522845))) (node (node (lf 88521357631641) (lf 15704260619) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027619828400288) (lf 1026915279752052780) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16040911075) (lf 17047437398) (lf 16040911075) (lf 16040911075)) (node (lf 3391821) (lf 6272586616372495335436) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 7305703363693911605260) (lf 1204357)) (node (lf 11476983971) (lf 139653278367755) (lf 11476983971) (lf 11476983971)) (node (lf 55530236715013) (lf 9150620983040286703660) (lf 55530236715013) (lf 55530236715013)) (node (lf 2040049) (lf 125358956118112) (lf 2040049) (lf 2040049))) (node (node (lf 95117487743109) (lf 139648177471499) (lf 6272631657866327261206) (lf 95117487743109)) (node (lf 129204361732267) (lf 900803494129762328) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416455883) (lf 139650057109556) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303419363537) (lf 87970325725196) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 15944596496389) (lf 128654941184052) (lf 828752502127362080) (lf 15944596496389)) (node (lf 132504104607917) (lf 981883685282676764) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 1144026468423663680) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 7453115184498247565320) (lf 3293443) (lf 3293443))) (node (node (lf 18143888187405) (lf 112159246434380) (lf 999900284157935664) (lf 18143888187405)) (node (lf 12752142506) (lf 7527082324569524437036) (lf 12752142506) (lf 12752142506)) (node (lf 53332690001951) (lf 1117021363871088712) (lf 53332690001951) (lf 53332690001951)) (node (lf 3440941) (lf 8191120055436793167880) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2483101701) (lf 3506545) (lf 891795194289242132) (lf 2483101701)) (node (lf 15369281699) (lf 139654083993712) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 1144014372990271540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177963) (lf 136355147104376) (lf 16175177963) (lf 16175177963))) (node (node (lf 647215) (lf 1080949681536499740) (lf 828755799991205910) (lf 647215)) (node (lf 97318390292621) (lf 83569326866456) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 981890284097372214) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 12349259798) (lf 1728691) (lf 1728691))) (node (node (lf 100615582834835) (lf 100064618610742) (lf 7674728328156437577760) (lf 100615582834835)) (node (lf 1482805) (lf 9150449837458353291292) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 1026926274868412480) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3293453) (lf 6051207670890045292552) (lf 3293453) (lf 3293453))) (node (node (lf 4228112407) (lf 15704580182) (lf 936857586492899398) (lf 4228112407)) (node (lf 140200686117047) (lf 7379562415175108132908) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457250336) (lf 1080983771027472460) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162431) (lf 7674701293364533772296) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 98965106622475) (lf 891803990382395412) (lf 319495)) (node (lf 30239724199971) (lf 8412490000317058220056) (lf 30239724199971) (lf 30239724199971)) (node (lf 1035941177416278150) (lf 1053952276047659060) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1648378493358686254) (lf 17047568480) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 7600842271574581133446) (lf 1026915279751708683) (lf 7453367393773962166294) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 1116976278525444120) (lf 7449485359) (lf 7449485359)) (node (lf 936861435992506508) (lf 1035947773277290550) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249018073) (lf 108862657576996) (lf 17249018073) (lf 17249018073))) (node (node (lf 48930482233353) (lf 119859653468224) (lf 7674737337554715590692) (lf 48930482233353)) (node (lf 135802505339063) (lf 85768350122012) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232775720983) (lf 1144050657679835200) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293463) (lf 6051252706886319079432) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749209) (lf 131956026204272) (lf 8191327260602071187536) (lf 35736342749209)) (node (lf 106115691389089) (lf 9150485875051465343020) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848296484) (lf 1080992567120494668) (lf 195719848296484) (lf 195719848296484)) (node (lf 3227975) (lf 8781650052977196253192) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7379382255801213173892) (lf 864774700399067160) (lf 909835981346619412) (lf 7379382255801213173892)) (node (lf 1515687) (lf 9150395792063801491480) (lf 1515687) (lf 1515687)) (node (lf 13490512069) (lf 128654940749876) (lf 13490512069) (lf 13490512069)) (node (lf 9372026984762366017710) (lf 1144050660229972070) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10805715081) (lf 98965106901044) (lf 8781623039076013375510) (lf 10805715081)) (node (lf 62126769446957) (lf 7379472334386467536924) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448519) (lf 1080992565644099638) (lf 14027448519) (lf 14027448519)) (node (lf 1153061708850118878) (lf 114361960628286) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1269787) (lf 119860189790215) (lf 7674737338654227218470) (lf 1269787)) (node (lf 12416639129) (lf 1053967667600064540) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 128657491820616) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244321) (lf 7969732104954111623176) (lf 3244321) (lf 3244321))) (node (node (lf 106113677893785) (lf 136347495694347) (lf 106113677893785) (lf 106113677893785)) (node (lf 5033746499) (lf 139649520156716) (lf 5033746499) (lf 5033746499)) (node (lf 16577781927) (lf 136347495694422) (lf 16577781927) (lf 16577781927)) (node (lf 3539277) (lf 6272613637970259607564) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 936849886958714892) (lf 1204359)) (node (lf 15235113123) (lf 139653412872294) (lf 15235113123) (lf 15235113123)) (node (lf 13758931139) (lf 9150666019036560490540) (lf 13758931139) (lf 13758931139)) (node (lf 131407546245347) (lf 136354072559712) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112711552868493) (lf 810733698323546123) (lf 7674584207470803320854) (lf 112711552868493)) (node (lf 15772016811) (lf 8855337958876459368472) (lf 15772016811) (lf 15772016811)) (node (lf 129207314784459) (lf 9150611980239078457396) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177905) (lf 12349177868) (lf 16175177905) (lf 16175177905))) (node (node (lf 10182836929063844724740) (lf 1080962875944468532) (lf 7969741125347505913888) (lf 10182836929063844724740)) (node (lf 16174686353) (lf 1053941279320604700) (lf 16174686353) (lf 16174686353)) (node (lf 53331750363153) (lf 1035933474257289280) (lf 53331750363153) (lf 53331750363153)) (node (lf 3449251) (lf 675614712372822024) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305586188) (lf 128656551280651) (lf 7969885249331675054128) (lf 1279039888305586188)) (node (lf 104465551409306) (lf 1053941280394346540) (lf 104465551409306) (lf 104465551409306)) (node (lf 140202699612367) (lf 1144050658216706120) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178801) (lf 7674638242969750470664) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 891797393312530452) (lf 2483200005)) (node (lf 12148121765) (lf 7379400274593406222360) (lf 12148121765) (lf 12148121765)) (node (lf 47834058006599) (lf 864790090944610356) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177957) (lf 139654621511800) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 139648445939723) (lf 7969786155846221561878) (lf 1302673)) (node (lf 130303739125901) (lf 139648177979416) (lf 130303739125901) (lf 130303739125901)) (node (lf 12248998395249496195084) (lf 1053947878135300150) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16712130743) (lf 118757322850326) (lf 16712130743) (lf 16712130743))) (node (node (lf 819738705199775878) (lf 128655075401782) (lf 7674755349754201849888) (lf 819738705199775878)) (node (lf 169328347742228) (lf 900805693824106524) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794259) (lf 1053967670015983680) (lf 1794259) (lf 1794259)) (node (lf 3260687) (lf 7231799291609604079624) (lf 3260687) (lf 3260687))) (node (node (lf 10805829787) (lf 17046757462) (lf 936859785516154954) (lf 10805829787)) (node (lf 12819292319) (lf 864785692898099244) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 1035940071327137868) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 7969876220142187741192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1368199) (lf 112159246352395) (lf 936845484885409812) (lf 1368199)) (node (lf 10847144912192639614982) (lf 9150359763266782461976) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 918833285802065972) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 9150621013826612281444) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3288473613) (lf 1116987274648551468) (lf 8781532967083465801750) (lf 3288473613)) (node (lf 7449468967) (lf 8855464059666025971736) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 139652607950902) (lf 1695823) (lf 1695823)) (node (lf 1153058410315055288) (lf 108862791794726) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 88520954929289) (lf 1026926277485690944) (lf 7305703377987562766374) (lf 88520954929289)) (node (lf 135801968320663) (lf 139648446414876) (lf 135801968320663) (lf 135801968320663)) (node (lf 1540282755513507862) (lf 1053954476413124680) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3162395) (lf 828750301493461000) (lf 3162395) (lf 3162395))) (node (node (lf 53328528777241) (lf 17047437319) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197744801) (lf 918828888426643500) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676901) (lf 1144046260438564940) (lf 15906676901) (lf 15906676901)) (node (lf 3408201) (lf 6272568601973985820684) (lf 3408201) (lf 3408201)))) (node (node (node (lf 352267) (lf 119856969080856) (lf 1071965570347876372) (lf 352267)) (node (lf 1450149) (lf 1144014371111223320) (lf 1450149) (lf 1450149)) (node (lf 14027399365) (lf 119858847809588) (lf 14027399365) (lf 14027399365)) (node (lf 9372022478413690945710) (lf 1144050660901060720) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14027202705) (lf 119858847449099) (lf 7305649328194964455450) (lf 14027202705)) (node (lf 11216124826914795126800) (lf 774704904257503260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966972619) (lf 900825484362317888) (lf 14966972619) (lf 14966972619)) (node (lf 1148553160883421374) (lf 130855172161606) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671595675) (lf 109960223260744) (lf 7969930279830390702118) (lf 10671595675)) (node (lf 106115288703129) (lf 1053968767111708700) (lf 106115288703129) (lf 106115288703129)) (node (lf 16711884953) (lf 1026930672914923592) (lf 16711884953) (lf 16711884953)) (node (lf 3309861) (lf 7010510420318724866056) (lf 3309861) (lf 3309861))) (node (node (lf 725166411895472272) (lf 17046790240) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14161584323) (lf 128657491591212) (lf 14161584323) (lf 14161584323)) (node (lf 16175128805) (lf 1080989262411497558) (lf 16175128805) (lf 16175128805)) (node (lf 3424599) (lf 7674584201973245181964) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p33701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210c3ff47b390861eca40cc84310311fbe42787ee8f2b213c3ca4767909e1d9a389c83b0e251df641d877c8e9320ec3a4481390964a32387c84b0e1d1f9642588248f9b212c3f247cb8f9a1f2a3d7c7cd0f5d1e763e6879c8edf1f343b7475d8f9a1d720dec8130379204640988109003204c40047f590261fd23f1c8130fc51db6409876c87f320d41fc4809906a208a3f9c8350fe51f8641a87e0900f20d440d47fb90a220823dfc7bf10591f3e3df88088eff1efc3fd477b900e20aa3bcc8070efd1dc641487788e232134388471b909a1dea1fcc7cf07f106f63b881bc80231c6c00847178e2e004238ac71500211c4e38980108e231c44008470f8e1e0042912c087244948860439220a58b03f48fc44a9811212a2058c083016102b604180ac8957022425544af811212ba134c05f04d10a8e04382a288a70184229413b80ba04ea0a1c05d028501de02d80768157020c05540a9810602a2057c083015d04f602e813ca3cb02148f2418d810a063222ac06108a9115e0308456a407100c9014485808e12128efc05f23bd4b0e32286e2a583170420652bf8b9600c209fc05d027d4af63d58799906a1e62937c0e524dd4aee0e0814180ba050295cc64905911ce632484d4817302e427285b10e72212c3b987f903da0bdc294528ba5160eb295bc1c503fd11660308458a56b116c959c6dd0b014ac60e285aaa55f48242d552ad8cb64aae38186fc8f7b201c3de47858f0a20ec3dc47ed8f7e1fb23afc84b0ebd4a0612d878780224a043c352a98206051c09752a7826e044a240c04709014a96175867ea5470ab406f924484bb015c12e40b981da139405c473f8e7e02e2950c0ff253f13e406b529380224a4c39a526ba4d6025294ec30901ad0c2e18580d68e9720a43a547d58faa1c9a94dc8390f9a1f2c1ea529986ee0d8a3f3c84d0fcd12b604484ac86330c6406b529781f607fa92fc0b924be04c2258c0890961000e1a58002a52b00cc04a478f8e561e3a293c7f90a4d1d0e3a180b8a52720ec389529181721ce4425872700d54a3e029814d02614a3639c80b8a48f491c12e528ba51602e239bc7370f0d499e029926680df014c0375267806e019a929c14d01c60b4c001c05324ce201c3c3825b001a000c929526780a61cbc3ab9266a5171cfc3ddc8290f75496600880b924b21c423c9c8070f254a2606a853a8fa720ec3e947dd8f7e1f72935d26b01711cee39d80b8a50f4a0c1ea52858e561cd2147c07f051d49b63a987768e6f201c39b42c1810603cc160926ca50721043e25281900e1c5a93fc53d0b69210642188408e831d0405c527d850a0fb293dc27706d51d1e3a3884d0e511e3627d80d686ab01740e6835502750a4614880b924b21e323c5c84b0f1549e641d8784a4ef1ddc395c83b0e5549be02b926e8267015405c925f026549d607e8204a4e70ce491fd23f0d9949c614082c8a4df00d40334733909a1cca921d24305fd49b602480a8a4d301fc02b820f24d20a443c1884d0f1949ae39c884b0e612c7606f82ad05fd2c0e5818b1d04522dd238ec7dd01721c743a1473d8e7a02e23ebc83b0fad49a6107825ca4cf019c000812ea4cb024417e92638e6621343d05261811213d406b47a58f4a02e23a9c83b0ea5497e3a9883b0e791e9639f8755025d1c6638c87a48e9f212c3a7525d80aa00dc071814d249f019c419c0b910661c9a3b1c8290ec51e069278780a4b7212c3c04761909a1d823eac84b0fa94966426873aa4af1dcc0f5525581d207a405c88330ee5494e097806724a31d3c927c84b0e4d49364268746a49703a4922520181124802924c7190f0d491e3c380b90e321d02922c2fd248702e43cf883390961ce2390c72110651ed62b9851d24311c96212854a84371c943da42198432086c35c524183be16d291fc83f0f4f213c3d3471f90821c7c3e283cea47b0bcc1e7523b88861572192c32506851c8e40887230f920f4291cc1e507a11f061e883510f821ec642887b0a46f07841e8523583ea068a3d4c7a907a21c7c3e25233870248c61938342a45f04a41a8522d8d761be23adc7230eb51ff642887fca4570e641cd83330545489e91386b8a4531da4190c8430f510c36190830d01ad1a3634686e2a44f00ac01685cea44b087c17582a2a44715ac094855ea4430b9c151521f8c8a10bc26a47d1883600443e8884b0e1d487631d921b893e135290cc6cb242f16cc29ec84110862032299c533018614f2109c21304220e7290ac399073a021c10882e90545484e1da8398a423022427e840309610d061be8340a41f02fc906c0c30b491ede42587b6a4171c1437152098186034c0ff445180c211423aac8290ea9481e1938340a40b03240678030842b084c10a86b8a407018427e8450a40313fc25851ff8a0e035a8fec1c50b49121607b805b02ce121403b48039096200a103c0bd0196080a100c207017e08028fdc6bb0dbd47e627c853aa3ef034410151f581f60c8a8f9c6bb0d8218728f8c2e50cf9169e04483fd23e1168e2d380d30b45120602d80f9090201da8f8c4c709ea12a2128c251047a00c28f7c6cd23db17548f5c83f102f213c40b51e98c921b8a8f3c5710d9d4796088818ca3c715042a18030a3c30bdc34551df842e0b9c13451dd8ace144c8ec42af85ee0aba8edc5150a3a37128ecc44308dd) (ReplayFast.packedGroup 6 0x6bc1d3543d85a620d23e0c1b3036a1f02a1dc6b30d6e0882a1cc32d073150de5ac856916d950d6105943385be0972a18c04501de01da3e9c01b004600a401791e30a9d106e27084b5092a106c3e987e8a85f141422952f78e064bdaa16c0d301860584102542b899a50a61fe84a8a84f03ec1ed82028fd71b0c37c477b892a194c3bd87eaa84b01fc03e8f9528470e4c7a8542183760b841d6482181e20684054478988161ae217cc081041e20d412e88210f120be43df8652a83f079499b541da6d620fa330c66128371b0437b54198af61c929e9c6c3076e4f4aa0bc4150ba550560e193a4a827127c26d54118ba612f4a07c7f5103950361958344a817192405382caa813012c05852df8112021c96f51b5a36a3ecc23091bca80f206441854058baa4dc69b8881e867b1e9c19e540386420ce2a00c083010e191c12682cca7ff08fc1a353fd8e1215fc36f53fb8b2616da9fcc3a10df14fde30c8538a7eb0224042858c9fcb4fd47f584b51fc94fd625b84b921b11a4e349853a8d3b1a7429d53f38b26193437e52f18c6e4bc29f8c63f0dc54fbe31986350c6e19f29f6c5a50df94fae19d87af27d3212436553e7900e17529f2c5d527c7201c3d553e1907e1b329e8c083010e0c5c9e853df82320cea9eec6550ef61d029edc22923dd4f66044808527a94f5e041808503494f5629f858ea7a71c1437d45ef8bde1ae29e8c64305954bc6044808725e14f3e1a886cb043621229e6c53b09b14f2e0fb83eaa7930bcc34453c78cb61aaa8f6d1ed0d95087e02580ac843b087410f86b8a78b1ae410f839ca78701fc1688740a78303fc29c53bf80ae082c387444b8bce112a275c08109d6204a9dec2dd03761cf29ddc0df01d23c22116c20b04594ee607d81c501ad4ede2828456a76b0f841eb9198a49349243e251eb8bb247ac36653b3a74a035c042839ca7631a1c9d7c72110891f563ea8448a75b18d431d84a8a75705240aa90bea75311b423490daa74f06cc0838178a61f494c39a46a981b600cc9878535031e1aa29d2c08705d2035a9d1c63b0c5d4e863888728a4bf015492f539f841e0a3a2e3c5c70d8a1ae29cec3150c92027c165539b8d060c029ccc1c70212050a9bac4fd26e94e5e1d0828d072d4e5616180f301594e4e19087c4a7230ebc1968396a71f029c0d4538d83a616d29c5c8170ba94e2618783eea70f0e0c1a1538586fe0d0a9c1c7090dc54e0629f8724a6ff0ba41e4537d8a7e152a9bdc6370dc54de607a8538a6ef1c241c486dea6eb100c22953738e0e1b8a9b8c7af06714dbe29f854ca6db0c9c1ce536b902e174a9b4c53f0aa14d9e03d807f26614d961268344a6c70c9c1a2536186fe0d1a9afc0a726bb06140d3535b8fde202a9acc42b0aa54d5e21785e2a6ab0a741ce53538b26162a9a8c8410d994d3e2df862ca69b127c2c4453d8a7a1b2a9a5c8470d954d26385831d07dd4d1e38586e2a68b07942dd5343881e174a9a0c5c30b8200c299fc5690d954cf629f858886331abc2c44307860e0c6299dc1850b154ce633280d6a66f1b2c99ad28307a14cce2b686cea6630bdc158532f8aca1b2a996c7f70f3a0aca995c29d0c5d4ca614e8396a64f08441515325810201ec98f5323861e0fa2990d2490ed14c7e28b84c0a63b0bcc0e983eca6371bcc1cc531980fa01ec98bc1e10335492642086ca8fb71fcc3b547d780ae1f6c3eb924900131cf4004825ca62b02042768812a627020c07880d688eb0fec23a8450a623012c055530f81fa080a94fc1c501fa4a7a1d3c2d5079a0e9a986c5c50c591f563ea8068a617011405553098c92136a983c58323c94c160db834b025d4b6631c92d8a6071c9c0355301839a04f295fc5cd257d4bfe27c85aaa5fb173c35c4407880e101435c52fb87ca1b8a97cc4f708a5122e27c848b0a754bde33186f68f03082c933878104b54bd631d8632a5e718dc978c65b0c611aa625980928d431aa435086e2a5df036c0198066a5db1c1437c52eb8c821b8a974c1b502f14b9e1e492e5865a0e72971c3b301ad47fe0e891fea5c319f433d92df8b8a18ca96ec65d01ad1dd60f580930e661dd2965c507259547fe17891fea5b7140c22b52d98b7e18ca3a4c7490e694b5e31b8632a4ef49dc0f552cb8dea4b2a967c4f7259d4b5619c87a70f860f3a969d2d101e214ea968c6a30d3a1b8a967c3fb08a14b360178436a4db16bc2ab81eb24da04c292bc81324ad149e4098526a5970bc433e52c98dda1b8a963c11d0e961c52954c2a501591e3e3c7828ea54707340a05295842a094a947c72b00d54a3628283fb08a549ae31e82c8a4d31bd42d552658c761b8a92ec6f505e20f22929c72b00cd491e31e82ca87ff10041ff86b8a3f7012416284d30159214617886eb0791213e38091fa909b0b4c425c0df007a0ab4425436981fa14d21b0c3610d620da205cc0ed0171212e03d9264908701ec951483b80f649aa41ac057248d20b60d6925c905706b49544829835a4a3a412c1ad24a5208e03d929490430b64934406b80a601aa033c05300cd01b6029806c80d3014c034425b80ae096a04ac07b012905e603e817882f701f40bd409180f60242224c0590891113602c844c88970164225425f80ae097a098c055026104be02a812e892b020424a409380f6024a40dc51709790a4e03f82928fff)) (q (ReplayFast.packedGroup 6 0x219c22e84650a1a147c22d80cb017a017c02d948503b2217c7c48fbf085e187414282810bca3e847bb82d3041620d40db81ad1f723dac799c3d70409217e225858083b3017c02e805b1e723cfc0ad842f03b2187414282810bca3cec79b87ed841650f217cc45d08ca118c28685130a3e147422d844b019e032c02e805b00a251dc38587030d221a9417c8f550fda16ac7e98fb11f823d1c7d185810a9205140b485891e663db408181ad10be49fc7eb82d70f4949fe06680cb06920f24a2e485f80b601ec42f84cd1e391fb606580bd00be017402d80511f123df47c58f391f1a3dec2c282d71f0a02041fb84950fda1d0c0d68f591f9705a41024f97a4fe1b427aac45b0a3a147c286846308ca1174a3b87030d221a9417c80cf0196016c2d58fd31f8215242c542f9819e032c02f805d00b601442d48fd31f623e2c7e08f471fae3e8c16f85e705f23d5403e81b327b90be602d805f019e032c2d48f8b1fae179c16f805d1e8e112c028801f031a16040a2816903523ccc7b6942b020606b47e5808105f21e947cb839328b951de22e8465019e032c02d9477291f3f049b485a4a267033c0119132a2bb0fdc24a46558bce19527eac05f00b63e240288fd522ba0b7c9ee547788b651daa46c8df124208a4506547b907e51163d383389d03016c7404f079e0e3c240ca8f4a9e0f065c0c88f06911f1174232851308b6016c7d38549223e223ca22870b28ef1b8ca37c023002619042ee8436a88b119402d805d1e7a3ca42b2851d089628bc368884710225114a4281470b69511602e805b271a05aa447c05b00ba3cf479481031f62017c7be85650a1a144c28f851d08b6112c0289453288a28bc38e888f0da205ac42481d30f960f440db834b05ba1e92a22d44528a7032c05e8145040a51c2a22c05b00ba3cf47948103019e032c2c085ab0b4a05ac3818207031e5114789803b0e93024c3a4811ca88b033c01181a10dc6163c899c6410c6e12aa88fc05b00f6020442f8f13099a3eaa303c86124bd112e06580bd111a447ca3786dd0896116c2bf8205226651c4a428607288944ce2bf86dd288e51ea893d1af1f51446ea3b89368e3b256428e89688897447c225861b0afe21e2225d11f0daa1b7402f805d08960cb41b3444b8c36032ca3780bd028a081488f86dd111a018402f805d00b6014442e9453125e44a488d8f5f211a44c4271834b01ce049c094912724ba44cc16f871d08952886320863b144151bea37911f111a15fca3d548b862e0fbaa44c46921a951ee30d8617290a21e2839c05b1f4d3cae0308f2b08ca11a48394f2b80c2016c796845d1e5551c602e805b28e151be88f86dd28de1f6444680cf019615ec2d5899328b6016c2328fb0a8df447c36e888d28de51ec232806100ba521e862814920c951ee88f857b0dba1c24446897f125e25d4094861313021b8c918947b12e6145c30b8988a8f723bc02e94590c92426c11488c4a8df447c2bd946f125e51ec4ba546fa23e1b74446806100b651bc28e948128f62504303893b08863ea2a3dc12928f5520630b89b8a8f7447c36e805d00b63cf2a37c93728de26b2a3bc51d128151be02e805b02523cf28d7c46508d246baa2ac6470dc5447ea40947b111a51bc8ea9477070e0de488f51d580c2016c7e9846523a9447e06580bd040a017402d860d0c2e521488f94871e8a3daca2a812906963ee492e915d1365521e030805d08ca43940a6913aa90b220c28e888ea8df186ca40947b019602f402e887928de0e1c1bc820528a624bc849812912e95206a3d838b28ee4712a3fd2670e4e0964409547ba8f6017402d838b02e151ee30d9480a887018402f805b08c611b47c1488da8f60e2c446515d80c2016c7ea85e71f892236a21947f28f6033c06580bd00c2017c02e805b040a186c14282810c1a185c29d94811f9a43bc8bf91d322ba45048d2814d28a60b4c429888d088220b2a41c0cf019616aa88fc05f00ba016c7c490af029a447aa40d481290626b42ba8974a90715ac2b7897ea903220c43c856710f951fe1c3947a9f8f018402e805b1fa63d1c2ac8fc6a8fb186ca1f547ba886016ca3b8fb1288651dc02e8061238a46ec86584670ab251e630d8974a8ef033c06594770e0216aaa3bc0cf019651daa37c0cf019602f402e814528de51ec0a88157219651e4846547ba8de051406780cb017a01748e290c9029a44bca3cc2050e1251de36f86bb0b5551be0a280cf019602f402d946f040a1c2436f86bb0b563ec2a37d46f00ba016ca3acfaf029e3cf2a38d46d28e23ca402e805b28e7051c79e547180ba51b4a37c05b1ebd51b6a36814d02a640d2a36d04328d7052484654698d3a1b8aa33c149218d51961bc892e8d3b033c05e869ca8c702f40679461a5a214eaa2fc05d00b63d1c7b681471e65517602e805b1e8e0d2c7dd545b80c246eaa21c6dd2885516600980210c8a19241295457830a068aa2ac93703ca24b2a20d3bf2882204aa29c97f10f207944a55451829a054c81c4321864220323a3c11d0e8e019aa27c3b507d951362d286faa897017c02e83c128930cb41b554438c36510aa23c06100ba016c8628fa9029a44a2a22c88d10f2110c43e54438c2e033c05e853b1ddd51061d1834ea87f033c05e86928fb3017c02e83b706c1001639687d908ca11240028068874f) (ReplayFast.packedGroup 6 0x10dc25985290d0218742f2828104ba082c82742318ba2178482780370416499c118882d04b6051419b904506920d2c1c683d720dd02e6030805b1e5a4c54272805d206e116c011801327ba411405c84370bc22194416904e817301842c984b301723f64266933c8173018402e903700b63cb40a6931503721394073805100f600cc41d80b920b94f7636e845b02d2160298ac05f00c2415c169905d850a417283bc0cf00c201ec0408fd9285641da987d05108b61dec2c992c7019e02f429a84c7222a15242c4930f0a12103c2b2904713b14c3e36d86e2a58f4974030805b24ff3ca4832846520d14146828925d88b6518a430c4ef00a206e42ad886101ca0b4c409925f0e4e0004033525388b6033c05e853b135a1a042b9948113754146030905124a641ec2369078a4a7119c2329080a0a3018402d90511e594756353853aa0ff018483f917ba2f6119c8d0c465238145ee8dc915b88da46da8acc5b1226f156c4d6513584520cfc9f185d89f473e8c29b5115819e02f4267946f0a6d421651782f712d5420e072806100be45148008037055a4c3c411507f80c2016c7d48faf08c63eb283ec6430dc53de693c825c85a3017c02d82d305a23de283ad23f067541c633386f8a0db0614a1c50638d86512a82fd12d08ca44a2829d13508ca44da823c46f0fc23f6e42286ca9faf018402f9179288645da740d15908da455a3bdc77b1d02018402d8f2d1fae41e4832846d20f61b744fa90fb13593f5e3bd845b019e02f422589f50a7618244f68fd70ada26b27ebc44b13ea1b2c41e87fd247626b2740ce8108ca1dec22d94632106119c23280cb017a017c02e903920d241648408fd711060534823820507ae0dc4838834b126d3f5e7ed8385050a3f5c82f4f2780b6017c79282d3050a3c9a828cf3108c63cba81fc40f0bb6174c4f44ead8da222423bdc0cf017a116c3bd9461020e3ab27fdc2851f3d3ab602d8e8e93434d1c10247a3a68e3f2a3bdc77b00c23ab23bdc77b020e116c011801308c2119ca319075134210dc3d18fdb850241423d1cfc100be416401b90812106017422582d31fae1e8c90c837d29191e8e1e580e5054a192417e86e30f460f8c395904728a2019a7ebc05f20b20b4c072820b00ba40e40658fcb208e51440d6882524ce000c1a4872720e2496c92e825d0bce42127e5c0cb017a3f2a4d0c05f20b2112c06580bd0ba210bc2f09051006e082c4d082a5045e1df438d87a30e520a1482f80e505a60bf403383cb03ca05141029046934302f400980ad1fb626841568fc1850a417a4d0d21911bd22de019924e8ef7041c22d80cf017a018402f906920ca414c29d853508c21a042599063098e50fc833906d09d20fdc16f85e70ef51fa6a31871da36e064e23091b2820f01840ec810720ca041c03081d900b63ea402e90c500be458c289851f0a3a032c0a480350206064c39387290e5e1d3c399924d0e324c148d3871d20361fa47eb816b0ee2509a3f4c05d00c24314081805b1f5200d40a4805f22c602f4009919105a60bfc15280a90ee3063c08e471d80b601847d480350196024c411818f032e065489491090726509c8c282a92321064e02d80611f5200d402e90c50292019a083c1d90a1a144c28f80cf0196018402e88671fae0514083903721ce00d42d2871d001e041484385850fd24382083c45b0a3a147c28981d910ce3f5c7e08169028a143428480cf0196018445b8f2b20fa41142d285ab03261dc40078001020e40fc2c290770fd3125492987e88ee30184822877124ce0a048274771835a017c030905701960144393872d0e9e1d7c3b89305025e05e40f4906f069240fc1e5925d0b0a41fc83b82df2629064e030818f03c23fec7ec8193207e16144d08a2109b13fee05e80130156134c9058f7712d122de28f851303b2219c7eb8fc102d2051423480cb017a018400f8013006a040c38e913d239e15243a4902b116e063c0c880ab222a13342c4818c916f017c030917b006a04743a5872d24ce49bc8ad827b23411d260cb87488e3b219c22d844b0a3a147c28981d91fae3f040b4814508da142406780cb0b4a16ac29f8551134247545108ffb0dc6022c26687030e0a163c51788b70e3a05dc36881e1107e1d9c0cd51d5806a1d1e0c787469343008c00989a1086e1c0c7aa50fb8da220f43fe855c9ff7018426c8585093e22c47f9cff321f606547fd4ff3832e06447f94fc188da033c0658fc09faf219c236845b0896033c06585811f8347547dfd36f0b493e8e30884369eef1c0c3714f558dc6191431f89a09d1b177437149b98dc6288421b488f893e18b2433c1d910bf016c0308e8c85f3192405384dc83b31194231805b03b2223c7d741d98a26147417c89a1089628bc23186d110921f2c22e84650a1a147c02e805b03b2217c0b489b91eaa10bc1c2828506ee1c744a088671e764f3c1e68f3490cf0be428e844b06ee25041c2871d087628bc23186d110921f2c41f87a708ca017c02d88671eb20d2c1e84f55819e032c02d948e90cf051428e886700a228241c2838106ee1c7448d894103c204ac19d8339007e089c963485f90ce017c02e805b00a23d147c48fbf085e28241c28381050a0a041bb871d12363e847bb894104520b4c1a59243035a0f420ecc44b0a3a0be451784630da2211c3ad85131342))) (q (q (ReplayFast.packedGroup 6 0x179427580cb017a004c217811d031e02a415282fd05fe0f2c34081fd07161872275c0bd00261dc405544e1845a0524072803508b601842708fd724de1c9c394874f0e661c6c1408e8109d6409c236902889d7082c011801309d60ab4259822f0ba210da270c0cf017a008c0098fa3098e12cc0a480e5006a019c39387290e9e1ccc140908305a613ac27092d1258913ae0308093012a065429482a91e4a43fc1c9914689c30184028902b204a06e4275422d81ca00d4030845b00ba4394236815521c6019c394872f0e661c640328fe7045a12cc04a82ad05024272116c05d00c2017c85582d3019e02f401180130a6e10dc34085e105fe0ab484e4065819e4b4a006c45b05b2002c42f8003050a018402e81690b321b74140800d0292019487190bb213a1e3c866822d1fce21ec27081a1020a421a116c05d00c2017c0a490ab02d200d405e805100f60ab4287818f02324adc11690e70efa13949de450f855a082c169884b01220f2c39a877d24f208b412d833706920e32270c05d00c2017c85582d308b616648718169017a0144009887b03421e2c84387650ec601f40da87190e7e143c27082ff21c20a9426680ac90f7032c05e81fe8f170174030818f03424ba4843450b89a610da048c2ad0121003642f800b00060a1403082d90dba05a42b2803500ba1e2c07380670e4e1d3c285800d2176040c98293b51f95142e0308281050a00d402f915f00ba018402f90ab01ce05a4429805100ce1c9c3c7916b05aa06dc409850b09c221ec84184cd22e91e3e1eb8fca801b039c44881d305a649bc393872f0e9e496c38c8281001a0d243658845109220243e5878f1e4a082c12e8f270bd20f449cd4f27a4b60b4c105825d10a601442f4939b09ce0e944094f2580c2017484e915502064c123c7c3d726c60e32006c06100ba21d43c0825b06e242740068877260a4cda3c5c00305b21b740b488910aca103c82342d990be018400580030f160b640b4878f029220ce2a8853f10fd20b614083448f470bdc1ea478f80c20174a4490e28f17116c2a98599819e02f434e87a30a750b6616c846d08d6472a16cd1cd08d2474a001c00300c23b3a0eac7010dc5000e005885f006a018402f805d02a649740018f2503aa02d40d681af218a42ac87190bb08da3c7c93790e50e4e1ca436e925b249a0474006825b279e27d20eac85f0016054c01a806100be017416c917721c6467408181d524dd0b6642f800b02a6038c01a8f1f0b310b060818153006a0756394924d0239000e92e885f0016054c07180bd00c2017c02e8013031e065c0c881d522ee438c8139113035a02a4152800305820adc8ab918b24ce082c16c878e8007017403090e300be45dc8ce8f2b24de000c39391c90f160e4c9cf918a83ab002c0cb818f10be054c0718061017a017c02e8051002611a4419882d218a42ac7f390d5015602a426682a5050a438485d8f2b0102138493787270e5e204c38c81d505f920b60c7800b10be11a4419819700c202f402f80131e4e458c800916f015602a414284cd09a6457c8ba808109c23cb477d8393228a45ac16a882c9e5b0a149384f278016063c42f84691066065c0308ea110be002c7938f25850a3c92793cf2d1e5602f400980ab0196007c0c6846900c213342c291cf0b6213944328f269e5b3cac05e8013015602a432481ad02a6038c03086e31e5a3c9c28684e709c2143c8e8869113e53cb603f808123120e4c00191c69e57018416982dd05b246641c991829e4f06b40a980e3006a014492748338322063c0a980e300c202f402f805d00a2004c7f991012212421c88780ab035a1334888828501021384883926f05a620ca400c80126953c9692e885f0016054c030805d00b646dc0b58f239e3e220a790d28524dd3c7e2d881069e2b0b649cf4eaf832e3aba77dc0bd00260aec0544ee980fe083c3884ebb80763abe06e8092944326ac4dcc56526dd1dd60cb877490c300ec3a4c0dd0e911dee35985508173159c2b6844b13e9002e06780bd08b6518400580b90ef520d6030805b1ec63da422e8f64900711747c347f99e32117478a47e99f3611747cf444d85a611323ebc05d00b63cfc22e8f428ef7016c7958f2e889b0b647c740b9a4ba113423480b900c241e22ccd27700cd14a61568094889b002c05c80611df502e605c814508ca002c828845b2566116c03087e8817311840058ee90ef6002c23080b900be4154142886120b508c6142919a8173017475d400ba0a2116c00580b9258e1dec06780bd00ba016c118814502d214d42268f1f1e424564797444d80be0174232903920b221847e04231a0a24ad4963415d80be016c7c380eb1eb1002e005845b28c63aba005c42f01721194963805b1e4e414436e877b00ba3c7c2ad81b900be3c9425984ef08b608c40ae86810a4218742f282810fae3c8c226820b001620d20aec05b0dba017478f81b902ba3c8407585290ff2200c2cc415d8aca074c0b4887d137605743ae93e88463414496380b900b611943bd80cb017a16c428e8a211e4205a410283e30dc502e6963845b20a21dec06580bd00c2008c009930f20f202e42d8851d0a2641140b4820507c63d544dc40b980c2016c79693150dba017481b81b909ca039c02f905708b601440118013017241dc39e87430e561df493c877f0462) (ReplayFast.packedGroup 6 0x3f3434e81b9025a219c4d6469d801a000c032805b1f9a002c08181d909c6132c32980cb017a080c268820509c201443d281b910ce0ddc49b44e180be016c7c482d309c1194e02d80ed09c30a147d044d180f601f478d81a11ea5132e02f805b1f1201441f083d71f423ee416980ed069606dc3d2885306e62162032c45b019e02f429d80650e1651a2032c05b019602f40ec820308b6033c29a80651e36063c259853b0d3a14240e984cb1fa63ddc2d544cb801600ec08180030ab60b644d6894f0ea21ccc04980df089b0f542dd88110f91019622d806483b3154c02d800b028e3dac0a2805f1f12003422d80cb017a07647e6820507c60f5c7dc834b0dc6116c02f805d28de153488d86af0d6e0daa0ecd115019e032c05e84d0801b002c0069471028a016c001845b00ba076479e84650ca6519a0ecc00b001a05240ec805b001a51c40a2800308b641cc22e86531f590766006945300be016c006800b02923df422d814528e2194c7d6844d1eea082c27080230026132c21b85dd03b1132e006800b029212cc88f810328e2051400180cb017a016c02881ff031e076426984cb1e263eac070809307ee4a4a329c0cf019602f434e84d1934214ea226c00d28a6004c22d8023001a002c0a485e1086e12cc02d84d11e26038400184e300be3df4066802107960764324863b09960a8c7d5827f1f2211341fb83011f320aa43d082fc83b34d1c02f805b001a002c0a48f7d28e2017437183df03b1134602f805b001a002c0a48f7d28e2051422d80cb017a017426844e180be016c006800b02923df4a38814508b6032c05e805d0076010401f8f131f4e3dd4268c1fd23f61b8c7d6820507be1c2c0ecc3611f4a0d2c88d400d8006002c02e805b001a3cf4081925d1f5a138c0ec81b90ab6194c7cc84d100b60034005805d1e7a040c92e8fad0006138c0ec81b90ab6194c7cc869f0ea24934270805b00ba3cf4081805f1efa032c05e811d031e080c1ed83611f4a0d2c499465380b6017479e805f1efa0b4c076860683b3003402d800324ba3eb422e8fa720fe159402f8f7d00c201747d881d90ca624dc1b089fb0dea1bcc7d983670bce1ad42fe89ec8ca7112c4fa805b1f62017479e805f1efa01841a586531f491a7e006805b000649747d6845d1f4e41fc2b2800b00ba3cf4081805f1efa01849828fa505b23ec40ec844b13ea194e4fd86f50de63ecc2f389ed0bfa40fc287c8071fb51386006805b24ba3eb402e816b1e463d7a268c03f04fe3dd2180c7e709290bfe01d807b020606b475780dd0e6a1cc43a987131026095c09741fd819e02f42688534801b003407180e501b6000c232845b03fa465480a8065224507f622d80cf017a47540fe869f0d4a1b8a0fec45b00c2000c232871d001a036c80f800b00ba431c08180e320be017c8b28035019a02f413f91530416047c26992fb0646029c103411f817a008c0098437015a13ac2e882a50e9a1de4117400d801600d403387270e9e1ca400184650016017c02e800d03fa4974863916502064c148d5811f0016000c232805d218e040c22d924d0e6600d40118013060210dc2ee82ff02390c0625984cb099a407c04982ff831e081c116c3df0dc5047e005800308ca0174863810300be4594394924d0e4e00d422d80510046004c8df808107ee4efc7749153230e178421b811d023e063c19b8efb28b213620fec22d00b6002c02e816b10a61c9c3a787290006119401a805f00a244b48639165105606b40818131087610fc0fe8710845b016c005805d02d6116c39487330006119401a8467019e02f429a88830966134417f822d0b26223490b8eac85ff42347578fe2845b016c005805d02d6214c393874f0006040c116913105b306e42ad8130845b002c08187270e9e1ca401a800300be0144414882b035a10ec2ad843f0e2245a40fec25710250036001846100be458423291b30e4e1f9422d80cf017a018402d853b287e1a0435391b5231e13c42f382d70ca5000e42f800d00c2116c0058035000601748628149045a46dc073810300be458c02881fd237606e427282d905fe4644169926f0e4e204c03f807d230a0e4c88442ff801a217c005805d00c243140a4810308b600d4001822d236e039c0fe91bb0372139416c80cb017a0f6c3a3820285b3017403090c500be458c0288361234e0b741a588590f4907f6006806108b6217c005803500060174862814903fa08b48db856500be458c2c9844b020e27d416c82ff07420d2c1b0893685ff01848c881d3234e0f6c4ac924907a50b6642f800b00ba018400690c50292116c01a800303fa08b48db8593020e112c4fa80e70aca040c02f916303a6033c06582d324de1c9c397874f0e324c148d385ab266e1bd49cd91bc845b018406780cb017a019429d943f20361a0435391bd01b6019c8c882d70e521cbc399871906020f2c35441fd90be0184006845b28c645ea006c00310be002c22d80cf017a018402e802300260a1416c800d03fa4eac8cf846d233a3e8c0308065202e036c01a84b3045a1ca4033422d81b6018402e90bb00be457c01a8733012602541408195229a441c1558f2b23061e041c9834b233107f6006845b05b2000c005885f006a0184072822d0292040c27080651fae0b4c93787270e521cbc92d924d0e320a04740820b04ba)) (q (ReplayFast.packedGroup 6 0x51408180511332487c4f484cb01ba02dc3f691ea81bb016c1698e88816f03ac0d684e305821e940f6834b079d02d622d8169028a016c0118013016a10dc25980b701ba05e47e48f69036603a47fd41b38206016c7fd81ad07ee13a40408051046105e622d814502d202d40118013016e037421b84b30206016c02881fd1e2e097478440dd80be016c7c381fd1e1902de009845b004610dc259810300be016c01d80b70e923d6205bc03b0116004c22d8023086e12cc08180cf019602f402d8051016e3da47b3853b09d20fdc34080dd050a3d749dd81e9037206cc0db8f6d1e963d842d583010dea209c32a8f6e81bb0b4c16f8f5d0d363dba05ac169028a040c02f805b00a205e403d803b016a3f247c38f6909d20fdc0d6819701ba047432987450e9e1c3c12b882a816b116c21780b4874f1f3424a430180b6014477483931eb507a602880b70076022c03d810300b61e940f4834b0e663ba47b080931eb60e4c78340b7807601ec08181ad01ba02dc757417982d20514081845b00be016c028817903fa02d478b8f091e1a12cc12ec08109d20fdc0d682851e2203a4118c2d3060207a20bcc16900b63da478c8ffb035a016c7e484e90102017c7c381450206014407482d304621e942ad834b1f9e3edc06780cb017a004c2d586ed085e5154056410780820024032800d02d2051400581030006116c06780bd00be016c0118013074e097421b84a9020e3e1c7b481ad09963e7c0bc82d301d23c6405581a30b0a3f3c277855b0c0d041e001869d1332265c2ad81068d3b144c28a82d9935a27cc22185ff13d905e601d81031ed206b40cb811d0e8a1d3c3af82d902f23f3c2c28f5084bb132c12e40b78e6a1ccc3a981e9026202dc21d82fe84bb0104266845b00ca0e9c004800d02d2016c12e807b1e323c2478f886484bb010426684b308b601941d38009001a05a4001800b0196016c00f869d1ed23d7478484e301da09740dc81b31eda3d2c2c281a90319097601d805b00be3d64169805110760ab412e469d80821334259845b00ca0e9c004800d02d2051400581030006032c02f805b00a2007c0d6843f1e323c3478884e301d63c7c16982310582156c0f58f1d031e3c1c275c585031910fe0d68009028a002c081800300be016c028803b032e037475d87750e663c7c0f48f8705a63e7a1d3c4c7016909761408f56846306b4074925e80834974020420f87260fb20f4c75104ba1cea020c003001208c402d84cb0fd20b4c032800d02d220d407481ad028a002c0818051041e010478f81ed05820e1442d404184620b4c0b4883501d205140818041260a0d2c3ab87bd074d010602d8fbd00820fcc0b48835046205147db8385035a040c02d805110b60b040f4869f087e3e54774873a841f016c00484cb00061fa4032800d02d220d41e6820f09c610fc7db428f8c421b8a107c05b0012132c00187e900ca00340b48835079a13ac3fc823105a603a40d68145001602f402880130d3a117478f8fb50d4a07ac0c7819101523d3c15283931f26083c147879327851a960d6810300b60144160807f00fa3e4c1c98f4e8d3b05a441a83cd04620b4c07481ad028a040c02d80511f7a3edc1f980410d3a1cec7748f950ca61a7e02d819128451a7602d94248ca7040c27044eb80060024118805b09961fa41698065001a05a441a80e9035a0514005810300a201ec01d8197058207ac0f48f1f079a3edc21f84e190261d1408e443f80b6033c06584f109de3f449348fce85831ddc3b987531026097621f81308463017c02d88031f01047e06680bd070a0c8a05ac0cf017a14d2004d25d0006002c01a8065001a05a40a280b501c6047c004806708ca118402f9171006a040c39387290e9e1f34926882909d610ec21f84b3099a12548be400981c61184232803500a200241408067046201440048465006a040c39387290e9e493441484eb0876133414291a3229e02049df4009835a038c081926f05a61c9c395874f24b620a4221843f0011047e1408103023e038c23280cf0196017c8018fff24ce1c9c3a7925b05b220a4982902f0886408c2d594350dea40c208fc0e3006a019c0cb82c0816b116c2308465006a040c030805f00a2414c88e811f1ffa01ec06d82812232082c05a926708764e8208fc11f0502446208fc05f223a00d4028820b023e1334142913f224a02041fb93a124dd02d6105807b01b6499c393874f24b64efc098843d016a09720ecc8f70886243a032c00b00ca0524001800d09c2194c2ad81d88ca7000c270865300ca119c005814908ca040c006805f00ba016c225889102da074c2dc88150f9649748bf838512d60a148d2926f0e4e1d3c98283d08ca727d489b844a89c3116c06780bd28c2000c032846508ce033c06584e10ab63efc8eb44e1801601940a4800308ca119c02e805b135a21f4368816d108e074c268c8110b7507664dd838b10f9019603280030ab22882032c00300ba016c0ec806502da134421f887c89a3076402d805d00ca05b44298f6b001a116c268805b00ba05b47b58f231f9913460d6805b019e02f41428fa101d214eca1f86811fa9132e142800c80cb0034001806509c2002c08181d900b63f3427184cb019e032c05e80510406063c26886530d3a1cfc92f87630ab63f1c9d391fd030a3d4a34ec05b00ca) (q (ReplayFast.packedGroup 6 0x189431b820f0c72282c265807f0c7a236c114807d0cea27542c290fd04261d4602482528ceb020403d859900fe236c159879b0fea13043b684b30cea1d443a389d48ea301f403d807f117202c40cd80490b62452a229c6090c32114a3a7c4ad095614fc1fe85508e9306142c64747830a1cfe2c586b707391cde06080c3054600bc2554655841e132c2cc808100f601fc51186550c7e281c11482b30f361fd426189d30e6b103c9b447318a0e1c6e17580d68d3f48a419d46559446190c46c420f89961954107869f0fe6203c2c9871b13a51c760e994568e37166429f854d0aca19d4352c5170b65083e265871b09961954398863d0d4a166425986e1010201ec03f8585030a3b8475180af01e203cc107471b8c7218f403d807f11a22734114932d0d3f1a7c2cc46a58b321a9438d871d0c7a19d499287f70ede1e7498c936711351c7638e871b8e3618f403e807b00fe274c0c28ec3057e3a5238dc6a50b321cd446c871b26cd1cd6352873526ce1cc40c288d08e6b18e43cb88190e62061446889cd04521752398c07d010201fc76386251d851a962cc89650c7a18e4352871b8f361fd434fd3250ce91956265869f0e361952352c07b00fe230c34e895c8cab1c7431c863d0d02166425986e100f601fc33a8517264a1fc43fb88410f3a1a9439886550ded1c762cc88b312ca19d499287db26311c6e2cc84b30dc21c6c0c2858b0b1a1abc35b8545073a189425585010dee28b238dc6750d02166425986e10a2e4c943f887f710821e744e9863d0e361c7437b87318c46020403d807f0c4219b48c6937920191c7603d807f13a618f431c86558caa0ac415982f70452257234fc4cb0cea166499287f30fee1e743fa8837101e145c34f871b0c7a28b238dc6a50c7228b234fc6e1076a1a7c37d81d30d5e16ec354c5650a991a9e35883968d4b01ec03f88e70d3a285a34fc3b50dc21bf41f6864d27911a7611482b28cef19dc46b863911b11a6e11491ec8cef191c31e8a068ceb1664040807b00fe27bc31e863911aa27ac11482b30f361fd4261840f0aa214fc4e246558d761b344704653830a08c22ccc5990c7219144cf45998b32267431d8a068b33181c2cc863d0c92267a303c07f00f608a415985ffa8061e5a2ccc8c70c762362285c32d06c5132e28584cb11e2166448e8607121610542ff46078c7224522ffc08100f6145426087f11032174a265c4cb0a17181c47a44cb8996166448e850b010201ec26087f10fe6210440789150c7a230417b88ed120a17fc30d89230ad223e22ffc50b05e61b842dd81d307de0e1c2ff44cb8b32247430384cb11e9181e31d89148bff1b2c491450b8a1624742ccc6371229142e48a807b00fe18f446082b10c7623d43ce88390d16132e28b8904892b0ed437c443f876e1faa1d3d3ad0c5d0d5634593af0da10c0635b836685b30c9c1cc42d181ea02ba160c50105d618a433c425d8606094a12dc20b05ba096a12bc0ef261508c629f858a83fb1ae41ff85c9006107b638586aa83d717d4a1741e9842e48820bcc10906a9057631d85cb093a18b2098c67501aa19da083c29d059102e60fb870507d502de15b8091809602a2020c047090e01da006d36b1015002ea0e86cc8013179ca194003819e02f402f805d08b6002c001800d001201040488467006a118423290af21b643bc0fe82851fda42fc06d8535287e12cc87b85e70502428429487372869024602e805b1e8a118c7a192530aaa02e2020c05d00b60024006800308b6032c05e805f0046004c04881071e723cd40b4859900823f2c0ff80b707960f840c78f3b05023cdc371884d0bba142c782410780ba116c06780bd0046004c23281070a6a02dc848843700823a32083c45b019e02f4a308465020e017405b909109a60104371410788b6033c05e946108ca017406580bd00be42b48488feb02d20a047e581ff050a427c1e5818f109a42f2048c05d00120034001800b08b6017c083803508ca054c04884b30262518c8568feb050a3abc79090bc8263024422d80cf017a5184259815308ca017402f80b7215a133414290eb217a13a41fb926f074e1c9a048c45b02a6038c232803500ba033c05e805f0046004c29a80b7215a10dc2e885e1050a427c85e820b24ce1ca4399871b012208bc9548fea820f016c004805d1d0502460cb809081bb13a48ae40b780ba1f5c230846521b102d60d080aa80cb1344423400988b6002403292b3001901061f18fca8013002c0018065001a00240838041016a02dc03d8509050a037421f8178816f000c005800d00ca00240208107016a138c284816900be016c05b815d1eb23e147868f1f010204c41428f7a8263016c02f81691eb206b40a2810303d204c492f875305aa0b443bb8f7f03d606441c98f4c83d3016c02f81691eb2051406780cb0ab63e2c0f482d505ae3dfc9348f8c83d306b408180cd019602f402f805b00a2004c16087a503da07ac1a483cb079a063c7bf80ab0792134c96441b38e3e1b4205bc0b702f3019400681690012016c74240dd88b6008c00984b30a26145416c8436816f002c001800d00ca00240208107016a116c01180131e3e26b4221855b13da02dc2598515086e17fc4f940b78006002c00680650012010408380b50aca3c7c22589f50d9621243e5886501d606b42718509081e) (ReplayFast.packedGroup 6 0xe640e585a501aa141c7c990578dc21be282ac5430d6e1abc1e08ffb072e072c0f4836b0a1604f40b2855289970e5c26586b8a0a30e5c1759050a0a71c141da86fa90571adc3598f1f07821b844158396a0a31adc35786fb072e1b847c9504f8c7e3dda822ce39207f14fc81cd3d90ca606142c784ff200616aa81bc42f07fa12aa818c3330b861ae2817c5690ae635c2815c5170a2635e26cac5170a263652812c57d0aa5408e0fc83ec9eb31b147ac50179092479a80ac3af065a0dac28583730279400e06881d124553f3e1468fcea0031e5c3e283cf07aa0e840e9839703520a3404582b09fff15fc2a947a98f520ce27fdc32d07820e627f9c32d07820e5a1aac2f706a9214e17b88529fdb193434344c18a2e023c2604fe785ee1a1a7edc6c103f93e1e0478e989eaf1c047ab478b8f161c147c34a5b844649ca44dc22923d50fe644d83f9095e0ff4204855091370fe4642861107f2185c52d870320fa3f6c71b8e1b1c4a226c7a7c6cb107e1e9c7a18bfe94b70fe471c489b8aca15a42b987251ad5216e0f085b48ed34f7c52d4737a7be2b720ccc1df03310fe630b853f0b1606247f383f9268e1cdc657853f0b1606249a387370ca62e2c29f858b03124d1c39b93470c7e190c29f84931bb63074732808f045215442078f4e87f314fc1fc8cad0c22326c250cfbd00150fe63298fe707f21c0c308907d0a7e162c0bb84a11cc637645c48d4f1caa306c1148fc11f8e1da2250c4a110b62ddc9ed8b0490b714fc9b7874f0aa21594280840f2556226c7f644a19c864f6c60443f99fce184473e853f0b16194c4dc8b8b1cae35440bb853f0926078442d811926de1d3c2a880c3094213d43ba840f1bb63994576857d086e36641fc8fb50a26089c88c4fe78c823ddc7f34fed801634fa7f3cfd50a7e194c4c2877109363c8c0448e5726d210c40188caf0412103c29f858b02ee124c1fc4a2b8ad215cc6b543f99aa239f45c58a2d145636640f085730da220fc422884710921d9c40887cb0f4a4c5c2da85bb246e0f5408a811b01c206ec27282d50e761c44707843b07f13f6e357854125ee12c27ecc1e51f2d3f5e21884dc85d30e741cc82e905453f5632093469fa7144c2d94fd18c2238aa7e7c3a107353f360f0884a9f931ad41cb4fc790323ef42eb419d82321a7c0ce4737876a1cda7e0c08f262d3efe221812921893ef620785509f730cb41de83969f6f15f42a64fb58a7e3ece02685509f570cb435f86b89f273e4c151471f8e3e1b327d1c3c9072d3e7e196839e863f0bcc18f4f9b9c4a38dc9ed8bfe85ff015c17f4f9583ee06a27c9c5c310553cd61338f349f232ed45fb812914c13e360c6802b05453e2e15183968e6f190489986430dc2022437e86a70a02199439b80d69f0f0ed43534f858d7e0dd41b14f7d888615b47be4f7f83120f142c586af0df53df67be86ca8ff71fec41e4f7d908a20242f44f7b8c32315a7b7c3a124793d9e18e83e89ec7161c35c4f618c3231727aec31d03d90c7e0e983d486170c7c1854f5b83c207745364f5984ce4a627abc6bb0ded3d5611494049ea708a47a8d3710bad3d3e2618f4da81e175a7a5c04901613d0e11483388f1310243c44f3f811e130a79bc32d075e0e6279ac6c50a153cbe357858a9e5b01240554f2b86260b22793d41d0d953c9611183389e47151c0c5858a9e431ac49094f1f87823c7636186fa9e33090c16447e787fa1f9a353c6a70df53c5e19683bf072d3c361cb81c903193c26001897e9e0f4c5c3b387c29e0b02941654efb89ea14ea774c1e103ba2b3a75dce1b0ad237a2757d1e30a990cf619e86ca9d5b14748964ea3896213d426e4e9b8c3216023edc7db16653a5674a8d7f0af22b3a74ac5730aee2a6a744c0d30791290e0f08a429d0310c42a84a3d86e20d82510c1e113ab14742dd49c58ae615b46f949a18e021e024cfc00313252666001898c932f000c4a54985884a15424acc3a1069d14be29780d692474a1c365490586260b3a0f7c1ef01ad23e61e086c30dfd23d636085fc91b70d9445cc1c70212063244dc3a10ff12236111840f0bc521ee07e853a90cf088c42fd47b0da1216e99087a48f170ed43c548598dba3d7a19ec33d107d214e19d939307a9213634f819e90970f5441dd2830d9920e618a82ce8f171c143c5483781a2081241ac53d0b7520ae10885e2904f0c3c16741218242157a411c04d09b9200e21484dc8ff3078499b47f788661fb612785e28fd306fc06b47e78486178a3f2c00311dd0d5628e83548fb7077c54547d7a4520cfa3d2c1e103311e860f28a3c8f1f01d40b6478b8dfa1bec36082c08f031aec37d477d83c2354a3bbc5db0d711dd60df82028ee70c44167467b85d619ea3b8c00313091dbe2bb941e883706c4936400581ce00121fac3f508351d9602b93bc820f18f40834529807a14a23afc15328d513ae0e584ea816f03cc05b475780763aba3a9c70b29151d461c493fc8ceb036c411443f8e0a10fa330c327072d195631c934e8c4b1c0c330459983964c1a265c6272449084e380922c841f020403d82131d46084c32a8637041e18e450584cb0b32020403f863d11b608a4259807d0c4a440c8a48049016206144ea46258426195431b820f0c72282c26580810c7a236c11482a10ea23b62109c65500f601fc3128e9b0caa))))) (q (q (q (ReplayFast.packedGroup 6 0x1f9a6adc51d2056356a92ec63d053a029c12182cca4a71bc435c524d8b7e18f414e862f0c66022492687e7053a16fc31e86330c5e140491e80a728163f54166920b23e2180c2f0853b09b91f9e14e85bf0c7a18cc31785010fce12a2927c3b125c5493691e81850e7e0e6c905948323fd49260bf839aa47b026c18a82caa46b2fac5e6856f14a548b66cc856d1c1d2aee2bc8abaa45732fc54681291a4148a61c68ef0a44b143ca0b52218006231290bc1850b1d485660b8229194d4836111828aa3f70fec22a43c985c60f228ebc4430ac14756207800a9fdb0bdc1148f4325aa1eac1d087211fd91e763ce82b4a3970f140bf8398a0b30f0c82c8396843b2b3c2b88df0828708740a18e250a7e472a8e8c5690aee2ae27a7c56918e520b60e9808b0351087641686b70d5220b48ea821d1e9e1adc8e5c1852676163c27f91ca843b087473e821d1c6e20b435b91d0a3ab20b41938caf105a0c9c35b8c8523a3061499d858f0b3e472a8e7c1291d6d473640b9416a39715440d384cd0e9d47262b88ad8a38f164c37e51a3883e1542801c3711ecf1c2c7b3482da38e20b48018bff1d76468a8e3c21d200638da81cc1e502524232801c185073214fc32990390de6400a122c40f204908d611a8245006146f61c29348a36b190426e51a38d3632128cec5930c9a1bfa8cdc2230ba9466638192eaa31b10540054383a046035a10ec21d0286390c10e838319223d546044383843a0e0c70d511b903e205c3e5882f079e446c34347818e021e048ba85a4a317028c0d447e38fc620728c4c6171c7945ee17b90fca2ef1f0c3d1515785ee4b5281fc64126e5087610e8e39043a40fa801d3c505d11e763ce881e843b400c30d91570e021b8c320814322f645dc10e8e351c4a2ffc1148d770a3a461e8f09185a71620ba8bbd1771a5d45ee8bb917b1909460e0f2844ca2ff0bdc8bed29b0d1545ee1939386a28f0bdc8f09147079d3fb67f68212a2ef455c10ec6bb030a14fc32993d90b1e3a042c9849b0896138410e47598f4e1d621c1c327030a0e0a8bac7010426141c3c0444f889e10328b8c42520490876174839d0a7e08728b5c4ff0b4914be2808789096114ae295852ea2c706149ea5161a6b612f28abc14322ad45762898d02a2b3061442051578e02185c32586e2a00708bc0c29002870748541c19206a2ab145425e514f901e453639091e0a2971c046575149a10e163a8a3c7210f8d20b64168342a28b034c29a513fa78203fc06a8322a26f03541759122a24b141c2d251238e0a4fb288fc10d027d44760698538a23719341d08212a233000c4c45115a1c2444e02581a6a2230e749bf8398a21f030c2d551098a2e4862117c3b5045d441e27f84aaa20714242c985b2a203164c37d50ff870a05d287ec1e507a943860d181a701e202b286dc2f70e3d108621085e2a1b3191400d80a308663a8a86ac4f9092e1352848c083011202ec06493cca06f000c43c401d810a00748424d6989c20e5a11ec5c3046e178a0a1d091086a10ac2118143064e137c1a2823d0ee235a20a1d091028614fc32981850b1e13fc81b50bda46a087c0d3509f8ad2313a801c6bb076a414c10985070b4a0314801509d89fe14047ab5091a1220c9c1238344a1234da40a1c1431909421e27f85aaa0b7416c532856b189d416e2ba856714d13a367468a6d0ae231c2822c3eb04f60fb2746c5770ad229a2420cfff07321d360e181a2828741140a1874d0a7e194c0c2859f206e163a3a6c143208a3a3482d874d028610bc822842b0b022104697508587320e6c04384e0a107297c2b58bf4a0ff0214043839a90830ed4382854d0d5e414c37c884120bb141c8fe505b8e9a41140a1842f1a5e1c141da81f703520fb4079821e8e9b050c822874d1d1b1c047464a978aee15a42b98a96a00316047784f938176031410293d69ad31384018818105d1237e46f85710af235a246fca990ada2ada420c1a90346087c0bf920c9057074c7cb474d89be41140a18423085610d470d877109c21d345158e368e9b413c71b86cb10822ffc71a82f72001138619983350061137e0428083034d050e9b4861302861542117c39b0732021c358905a828741fc1179045105641742a18f930742074437683b50b4a050c37180c309be34bc19b820f066e154c2b288df09c20e3410281a9015a2b1c02281e50e99138646f818f028a38dc66c86cf279e4cdc41f883d1092015408181e703b61e9c3d887cb06720d3c1e7803f05a6138283fc22f208a4b0c3768f930aa108be11785509e433c848295077876a0faa46fd3eb1c6d1de684288de8ebf14748f0422f8c2608ba3a6c75f1ebd08be71b904510561d34357905320ba34bc3bc83a1209e063c11790518ad215dc55d4fff8346069c0788204845f336499b81e5045d1de635b86af20a11d36822904f0d5e414c415818f028a3ffc2a985651c6e3364697822f8d9620f43d8883f0f4e1acc35785d127d60ce4111803f0bc61b8437d83a1279e1c7c1a78103041604743a68779045e0bdc71a4ea39d46136a839c4f50961415626d80f50a7520ae19683c10d863fec1cb817f20e60a8c10e9055105541ce1e0832d072e035417585a511f141be17b83cea007072c8015051a0a21bfa82ed3691c35416e38283b524560e6c82cc2eb0df13e4e35b86af072e) (ReplayFast.packedGroup 6 0x165c0da856900720f2c02e805b0d9620f442387b10ffa20442b0844300860d4c9e782591d064fac1d580350f721cac036806b02a6039c2dd40438ad21b2c41e87fd0ac220fc3d383cb135a01742f389a300ba3ae419c83a90f0a096a01cc8f710ca00e449381b50fca15a4365883f108a20f439087b11002010c361835311d1010e3fe85690ac21ec440b845b0b2a1b0c47486c1121e215c2f386150c32242448d85d30baa1a1c342804301da1d92400c6c311d201842ad812910e207661c28eea807306d443288f70ad243ec49386c103b223bc47b81b510ca15a449386c311d21b2c41e87fd244621c401c80cf0196017c2be91810b4a4df42b1c40f126d00e636188e90d82243c47b856910ae017402d856303b2111c47786cb107a20044f98f4721ea18642448483123643c486e852300724a3a4f9c12910e20e1477948018ffa1b0448785e70d8623a437786f30abe0d2c77c45638d8623a44f986f313ea20042b149f580c204a41a58871070a469a4f9c06100ba439ca2d8129070a21c20dac1b512421aec49349ad80be017475a49a38de23b02434c6bb051f186c4cf41b5800606d435d861b132506d6001898d0c3226ec4d6837112860e14448812910ca15ac001898d10d20f2c35780cf0196017c02e8051145e27cc3608a1b051e3c244fa85a50de640cc81d8447134643dc85982591e921614244861505020a1484490f3141a428c86081b50a4608a492249a380be01742f390af144a1224241921d215a145c4d1503b80c2017487290e909120a14871868321753d2602e805b0bce43dc7a490ed0912120c87990df00720fd2819c06100be017486990a90bce4332784c7050b2627ee1da86fc851f1b0438286af019e033433c86ef13b20a3c2c449f580ba43d424490f10a2e26144d149f3800626344f4c60f0d8d26b6001898d0c3228e4001898d13761abc02e86c30e0a250c4d687250afa2244371812928b21924322948d213526b636189430d82286c5178865019e02f4030805f00ba268c29c8517236e4594863834b0bce46ac37891c292ff0c3c14549378856002c4844173870a05ca432c86513591fde2be87f691071ad4356836690cb219449b906313f521964328f0913ea04a4441800312fe18544f48245848a002a432c00312fe40ec2be886493db00dc9df93029207039c075815a90cb433c4f690b1088e40cc2f389031e1227d481d85650d962114390883f102e20f4001897f10ca186430a89f313d2175400586870d0a010c076928f8f62000c3b2c3510ffa017402d855f0eca4a3c74150cf8006183c4bf4903926e3c2481d888313ea1594365883f0f4e032c05e805d00b642941b683711206081419d8e8302a63ac2858cf0913ea40ec2b286cb214f20f43fe8560a0773c244fa806100ba40ec8728571214e220a81dd03b214f3c24001897f13ea40949ac840f001627a281dd0a520663c244fa805d00b6220c2b88f3100ba016c7a2800310ca033c06580bd040a0f5c1f090cf217e039481d803500d64dbc39585a521ea13bc3b250a580ba3ada819c05f00ba429c819805d00c2017c8558f0913ea033c0658377126e0d4c10d88490d9615942aa936f0b4a42c2819c05d00be3c244fa80cf0196220c2b890af0b02429c81990b10b4a14fc845c4830aa140ce02e806100be42ac2778f0913ea220c2b890af0b02116c02d8f3910ca0144819803502a6422c7e583d707c242a485281bb01ca0b54948503380be01748194f098c363c22995c7030fd54c26323877b0bc541de414829d1f9120a631e932a8fef10ac9be478784161e1c12d47d58e0a41da3e0c0a726111d5632487f68a5319149ab40df81be14a20d5c63b2825003e02b947e800b06ac3e04001829a001423287551052003c00087d4860b0c5418280d6a6971d0c3df8656a6731b0433986f8a66b4d44418532d8c9a1a1298ac0fd0f19416637c82eb20b20e6c087818ca61f4cd4366530b82324faa983c66326714c1624b8588a6030fa497bc2e527714ba61dd83b901ad41ae8358faf0292432241cc09b10714b9e041808909b54b8e04280890b1d4b4e9ba92f909a903be09b8366803b021404380c5018e4b9c00e40ad81de02b2964c6b50d5a0d92963c26104414b1606285aaa4ef13848f19277006120de0608836a56f00c40c09084a223070c888435986b21ae2841d08318194ad6a368f5f28e63ca2959c4230a821542955c085010e0e72824c08920914aa60e883988e7f4bfc2c6418383061cfa94dc5ab0b19451605f9144838f071c09e5293838e042409d504987fa00c2798d29320923cc40a6903aa5330c5c1675293a5263d140a99092a527051c0a48f6a88131024254528786ce4c041b1417d82fa068c0e08112a507126c26a505fa0be3d7a93cd1070b1d49de75781810226068c0b08840a4e3144c2624a978d8a457c35c48df952e237a85cd0a121720a9c85f432b86ce043435c432986520cac018515f865e0cc4018453589f214d2852d15f0ab642927cecf9d0ab63cea926c1e524dd465e9268ffea2d345a47d8919721962094898526f8a2616ea936d40d068a0ca40185269814e136292fc51523b1497606180d3040907be0fa81eea49b07140d147e78136069239fc5470b151bd62df863d053a18bc92687e7030a1cfc1cd82f10dea074497347e7a4ba)) (q (ReplayFast.packedGroup 6 0x7e49389bf00de0144002801f067a111c1bb8948888f014403789bf000a007c19e856510ca1b2c42487cb00be01744a4889506e225bc91c83a128910cf6028806f137e000c4c9833d0afa225219ec865019e032c2d5833c803f219400180cf019616ac00f89930afa225419ec12913c214fc2d6401f8aca0cf4065805f003e40544a4433d8d9620fc3d3805f00ba016c4b783390446514c44a816b03a60cf4491425b8b8a20a20f3c00328f106f602e945f037a412c0a6903c837b05240a9909480df014451c857b133d01469b789e08087155c2aa85af211d00ee8e28559237500e634f87a4800b001435786a8801f1ac4357818526364cea002c005001e26ec35d89be801f00e4002800f10ca032c05e805d10d228e4361894300762244102838d207100ee43486af000a3edc4cc402380c201748dc855b2191003e4b586bb12dd001601c8005001e21dc364896f0d860252007c039000a254c0368996800b00ec00288650046000c0de887f13c21b0402186cb10921f2c4238811107a1ec441f87a700721abc030805d00b601444d5893513a225e443185970b2a0ce411184470aba05b42ce85b103ce003c1e683a310261c9c037825a8b3b218c001805b00a20f441ea85bb074603b4409872700de3a122aecfcb0a99111e02f805d00b605ac0e986f2837b00ec02186c90072051404ac38d28a5010e36189e08077219400285930d5e010c0f08095000a1abc2c9804310ca07940f0803b267621b201dc865000a165401186af0b26010c0d881e503ce07840de93eb0d9620fc3d38339007e16c40e98767007620f43d8800300c2017402d805102d605b42ae88bd114a1b044578447001f018402d834f279e003c2ad84891f85157635785932675111e1e683a310261c9c035825b850a3e720dec6af0b26243c35786c30b39010e00280230072010a04ad33b114d010e43286cb10921f2c1e883d505aa06ec3578593107e1d9c01d88471022000c02d80510b76139407688130e4e217c9f5803f00d63a147458fcb1d2100ee98c8854804700142c988650d5e014442b80430fca23a422d86cf107e211c424876710221f2c49388f70b2e165447e81bd07420e8c99d889d03c216ec49180ed0e761ccc7978177262e1e9401d8589004612cc29387a30129008e067802311e612ac28b92ad123506f699d92371139010e3618926800b010c01c80cf0196001436185ab12de0d2436588490f96017c02e805b037a0f441e781d305e645a41ab916d1f76209486841bd80be01741d0812586ee0d82002c0050d82000c3078992800b219436588471022096c42d8125107a1ff43d8883f0f4e000c02181450eca1f94497898310ba0ce49f5855d000a111c42487cb108e20440f385b901da0f52002c1db025a0e9400281bc8abb040c2af4447807e014408e87450aba111c22294408ecb010c3578fb68de70f5419ec2f30515096e02180390d5e3edc4cb4125900a010e3648039008604941c6945310f9049636189be808700e405e80cb040a2194067806100be017402d80430d8a1b0c50f896f0b56249c435889503ca000c84a9121227a3db44918125088a052407289ed0679010e12d804285730794898425b90ca00e43658847102202f406582050d62096c43b885b22b221b212dc6c9036b0e34a3840438072032c43286c9019e169402186c3071a3bca021c96f1fb2225201cc03913c200e443281b5008615a44df4043819e032c01c85ab008621940da86af137e096c44a91e7108e2044920859c84b701b44cf411f8906160201cc7050dc621940da80430eca096c37986c30d96211c408893d007224ec49840398e0a096c3798865036a00e43b286cb108e204402180cb019e169449985b503a60fb41f5883d0ffa1abc15c863d0c6e047c3c287b90abd0ae643286b1019a00841cb82a305724e341f6493d8d620334010863b0c923e2a49dc5b30a2e250431b893c926f192432189310d4a2502499c6b10d5e485c2c292129213033c066863d0c8619e23b2c8650ad2242212dc7050d82032c00f8f21076a1a9c37e8933031a033c06686e30c4619e40ecd07d0285010e01c8865036a010c12d8765100a156c0ec876492671c1435785890dc644cc3c54855a6762152487d33b1145076603081d8900b1abc00189750afa20142a74909800625d435780cf017a018402d85650e4a20149fb8490900b000c4ba840f0856002c4d748018ad215dc43e47658d861abc3b287850f7221d439588a28f7304a400188790aa2103c215800b11111e1643e872b114d1d9636185930eca24d42c98765135604a443f47658d5e4cea12dc25b137d1cae2bb930a84b706d443285690006264c4f0859300721abc99d88bd27d6046403688948087164c01c8865036a1abc02189e104b642942d68385112916b62b486cb108e1d6c2d681190b3916b60ac81df0b3b4cec45e43a9823240d212dc043137d01b62be936e808721940da86af0086000c4ba806d0aca15dc2d6872510fa033c05e805d070a186429c90c680db1b0c49986c113661c142c983cb0d964f3c422883d074220243d886fd06a6193403685e881cf18544d7406d84b206ec277859d07561ef440240438d861b0401c8865036a15a42cb804312761b2c9e7883f107a1e9c3d8835307960b7419c83ab04163de43dc404390ca) (ReplayFast.packedGroup 6 0xe0e182838292670cac5684931853a4e42496c27507d105be0b6828902dd249e53b822915c1246e0fb90fe921f03cc0d448fd8d8a0daa479c1bf252d23a60e281bf1e4122f61da91751342084c38288bc89970e542cc84ca917b4c043ea450f8b8a0db6333862e86572b4c33385e50c0a2b3c3048ad50656183456b836d04b629521b6c881110a4f6c536836d06fa29ec54482f70d9a211442487210f961e8c8f08687079e06bc07584e707464d2a1b3c2f722350cae195860d15ad0cae1958a6d0a1e2b4c33385c50c5e182456a836724162a221b3c28d0d9a20fc3ca829d240e295411182ae86572b4c33385c50a1e18bc3028acf27b60a7452a41cd86c60d9c0e6832b027922be38283b72645229e1da83e8913b0bdc34383cf0c9a4fe2287c50f0c762b4a287c50f0a7e2b02443c2990739143e3028acf110e21942a8860d15ae143c20e842d113a29b41948fdb281a1534111856523d92276207889b1139143e3068ad70aa2103c4538a6d11be1814567850f0452227644e8a548a1f1814567850f0bb1229e3028acf0c1a2b5c2a8840f114e088c2ec8807108a4cbc2a648a79552182456a8a990a2a183456b8551081e1b042a685650d96411c1a28347108a10e435a82770e424cb42fe48a580324b32451c4e10d71227631e8ad2912b03949334891844647ba43ec0f703fd21e628a868a90ef10bc2a548758a0e4bda3a4c49f0e9121c60e592a8843f1b8c2698647043d21b6029805500b23d02010c02f004e008400c8d6890bb14fc196818b254d02b629f85b8808b011405644eb9ec60e72087c63d053a0e6c1cb86b5021e13ac319419190da21740c846598cb24c32437c08705d64c52436c19703211d0e0d780eb0e8521ae09886790a0e1bea434c4f708ad218e38292e90df506467fc81911fe121760ca90f890af4cd4345414da8ea055c0a690c890ab21540ab814d217d215679d814f1f4120ce2008436904b17842d6447388e64b3a034c03300d1204e2498588900b023c52f4093802e024a3ecc1cf02811ee60268031084616b23d9c07f00fa3fba049c02d086d00f601e80928f0b3ffc0e081a2838f04240e3476581ee081222cc141027e02fc00b8076880713f420184588e8b1d1469e8a9303be2ce23a2c74516e6077456c474583ca0784523472f89e6139c2d940518c720142392c05500ae0d4a379d431051519ee32182c88c430e147b345b9893e163a2d7c1f7237916b602682528b3b164c2c4440b8d66162c2c7840b220d157627f84a88ab318ec9c145578a2a10542aac685280e174a264c30f020d0b4e253858883cf0dcc0fb83e6837b013482441b589924de2066c29f052a050a04ac053252101be27a84c905a202ac00d8049020e12aa035c6290cf501462df862e8087196c317403b85e6483201bc57f109d008e0e983db220216d2004c005003e002401189bb006e155400f87050012008c4dd886510fa15dc37188f71376000c4ba8615135e1a6c465863d136d00de432887d0aee000c4ba80cf0196017402d906b28a6120c2a8853f0b4a414a011c1e70013007c002886500c20174028806f0012112c380884f0b261bec37b80230086008c225800310ca06f42d880370252186c43c403780ba51f48774023819602f4799400980a201bc1a48003003e0014432805d006e00244cc887923ce04a441e90c9279e1ff41c683a10e0a06d2004c865006e0024035886500a204a401b806f0692033c06580bd00c208141c68877225e008c01d81e10b4a515c436406b90ca014401b800902520254037801f000a017c38283b50df201ac8b3834b235901ae44880cf019a0a0430786150c320a1433c8889020e1a6c43740378ad215ac448400980de01441a48003003e033c066806100be017402d90e51e8a42bc864838d07961c14140860f0c320a1485090bf006e082c16980e500d61c9c397925b0e32002417e90f7217219e431186e2812b01bc0288349003e0014432805d0fca21c42b581292192186c490838d23ce20f43fe809480df014400f806f0aae04a438080050896164c37d83a110ca000c1a887b30f8a15ec82992391295155e001857b10f101be2c0806f090620ca223c3a1036b1bec2c9855e80df014400f806f036a248443291e7107a1ff40028095812a414a19ec3a1220106d600f805100de1c142c081b50dc60cf430a948d0c7a289219ec615280a283215cc5930b6906d6028801f00de1c140948565000a21948f393cf107a0e843fe86fb012b164c911406f86920252028c0cb017a01442c9844b0572081403781b520c6007a15cc0510b26112c06580cf0b4a000c00f88650e0a111c19e892f10ea250c2b591e7108e204429f87250571111e00f8447067a21d2223c0cb019e01442d28593089614fc2b2801f0e0a0014432833d12860ed437191e70df2211c4089241126e228c0a18621242d0cf61b887d8857324c449d86e280a3007c0029053003e01bc432805103ca418c496405180a202f40658205003e01bc15c8003067a156ca2384470aab418c1c644478af6519219ec0bd0196081402e8eb08573001482988650ad6032c05e805d00b6081479841bd80c20174849855b227501be037801e80a3007c028806fa0c621d2028c01f000a0144829844b10ca032c05e838d125a081415c4051819602f49e982050379))) (q (q (ReplayFast.packedGroup 6 0x21143908c9101b2311478291e10b762e7c0e9938e9e0b3244284851d18ae10948b04ca399221ffc656856901b231140f085bb0a2e14746428c6718ae14fc4c24c3185e6142434549178ffe32b464885690d96211c40885170b663214415c5930ca51f8e3f191dc8fff452c4158c670ffe324406c8c450c2e32ac28b861b18ae14cc6428f010afe29cc0f28ed10402245c0a186e30c8e326a48bc415214a124c8b1482b905624568f481429227453c2dd482b81b220ac1008b1f1226245462b857b22361b7a48ac617195603646228c91163e07843ff851d0b76203c39091e922a1244e36e80d9188a32443ff9040905715fc657838b109d1ffe63b8caf192215ac539838b228503666578c771922244c48b8705105632b435d8915117a414c1ba83890b2630c453980d92446319c3ff880d0dc649047c78b1e81b320ac65680d90ea229ca06ccc9101b232ac28b89150b66203c390880d0ffe31dc84c864d087e488c6184915905632b435d8c77192215942b5937714e520ae642882b0b071adc35790530b06484a415c91518ee32442b480d919561b2c42288470e4220442d98593265a20aa4fdc78b0b11245606c8cab1922145c633851d130a315a488c371218120ae38289fa83b30c6c0fc83ee833719241ca8f0509c103667bd8caf0c2e32b463b8c9103b22c7c3858911122a244c48b882b27a618946188ca30d9620fc4228847101220448b385950b2e32148b285bb01b241f45cf40d98ece1c2c34083b51e421bf40bb81890c9a4c1c0cd8f7d0bd6036404782590a4d459664881d9163e074c0ef9164a2cf324430b8cad0d96211c40881d9163e16d492081d322cb46f4539482b8c2e32b46488913122e164c3858c850b42167c1da830d10560fb20ecc70b03b1458617c8142a2a347845cf5143992215942b4884f195944f62bd9380a2671b748965131838a4aba890c6dd218d446e35d8caea2031b0c7fd832d0782236a87fd3b10d9916f62de8528a1f315a463b4f7b98ee185c656856d1ef53c66323830f1e31412e385904a916f01ec02980db116d43de24f90f58dc218cc31886b30dd21622879c5a10b1a16240e486af0dfd43c62c685890d5e1acc37f83930c6943b60c290e0a12f18cc31682eb0cf90a4603f8290854f425c1538fdea1d303ec102436f82520dba873c2a10441438e14582ed85da09a286fc20125691d4635d8750808b01140b550dd876a430686090529f3f07ec7cf4f478c723d1a453c705114d1a0e326868327f61bfa86bc2292889434e7dd86b30b7143466cf8d870ad235c2867d2bf25ad43368a191510696426a7cfc31b07dd1a6624485328003138c000468f8d321a3c37142bb8b7e3eec3228f470356084402482bb1f3d430638283eb07d221d437c50b59fca435a84bc08b054e425c15690b4a17f03c405750bb86e64f2a85cc6c10df542ce02481a6a16302ec06282028eb318f49c1436f823205643ac833a864b0dbc19250af880e115240cc7f11032505a6adcd5b205636da49dc93b18e142b631982cd0a0250aa854cbcd1aea1a6c62850a58a264584937488f8c76223a851c5cd1f751e763ce85d4a14318f414e82cca133145c34249058c86090448250958cb61be2847c65f25b942260ee9336a10f1924167506b84964d8a831c6e107d140d6863906902923eb20aac1cb22d505468358151206a055479e415182a2052c79450618d5e1adc1b2504b862e0fa27c2c5c50b7e1872496c709125a3e12820c1e11da520ce31b8655106618b281ec32d1ffd40ee2128552a073191c2f150338c9a014280ac5810a993ffe99d921710e2421a7f0c1d10b553f7631e829d0c653f660d5841f1f9700c42e682a11f753f0e7da93629f77127c97a4f9f8152030407a921d05453e7601891e323453e3e31d864902853e2e37084d509b63de607a80a89ee7192493443638d6a1ab41b14f7182060d2c3c34f6d826219f428086329ec7126431d930c825f04bc92892669e9b17d49db4f4987260f9a7a3c5bf0bc51e3607f878c9e771bdc356862c86b30cc408683588f1b0b943c647fb803601da33fc47910d112ae17585010c5219fc16084ab0e0600bc83e82a28bdf17cc2f742ab813606a2154c6cd0ff617b2153c2a905560a9c7f042a99fba0aa484c4135826a044a799c39d03920e5a798c3131e23088c0834f0b8b523a4406b4f09811e213277cc089010e4b5a760c5170b750e7e0448087010a0e7c35b858e9d73191421792e69d6b0f5c83f4e9181920314044808525353a1604180870dc20b32741c08f0989313e9708630967305248304a2f83ba04648204a1f819203149ec85a494371914848842725cd27d6043808525c926fe4df89f51e160a9c78849f585520aac7b949f3810e02141e08f9e93db03240638089010e4fba4f0c0c925892746043808526d926fe7878f71055a3e3a4ddc64326e526de217877b0a510b8e84986dd21190ade15b82e3073a072406b49b3a83210942a08ea2935f26b414c8d68935b00c40c59084935716fc016829d066a20a496c839d0a02062c25449a3810e022496c47ed8c8e10d43f6499f853a041c16680f30155260e2e1823b0a5125be1ca86b8929708fc1644949822a0cea4a0c2f10c5d24f656b8517156119d69428674927731e428e8c4e8417082c19c49379e9a131249ac1851e6d) (ReplayFast.packedGroup 6 0x4a4758403b807600244a9936289db1adc2a8416f820e289205ec63d0dc500ee01d800302de02f41c5898c817b00ec0b784ed017a05bc308800313024f6c46283130ee214de788927289db0e043f240bd800605bc05e86c90c3a264c91c8770817b00ec140800302de26244a68145019e02f402d86cd0c1620fc422884705ea1fbc3908811136e25cc29b897926de14fc2b2855110ca25d4207851710361a9484c84c509da165c45b8e8e8c17000c4db897310ae145c43242078ad23e5a0b7c03b050205bc02e805b0afa05b20b7c20700760e2c0b787790c1624848128b9f081e2834a468f508c17182c3bcc3450d6e3eda305c16f00da007c4ec80cb019e01b42d2860b1eae1c0448486e282df05bc4a6805d00b615f40b681d3109505be4a6816f0c3201b45cf89630ef2256c17b88ce92c71b244b1416f8c3200ec1c0816f12c700ec1c5806d13b105be179894f129a017430a86cd108a211c390881112c615944ad816f048a074c4cd930f10ca001400f83a10d0642624b1c6cd108e204430a894f00ba256c122899b0afa05bc0e98ec110c9256e1228a0892a70a0401d494f814e421a458c223020e22c2497c3a1255900ee01d9231001100ee01d857d23590d9e07180e512450a3e2a886b7068500ee4a6828f1332017c02e803b06c20e841b381d3261d0d9e02e805b125d00ee1478999129a017402d83670aca00ec0e9892f82d64ad481b403b807648c43f2403b8d9620fc3d3805f00b60ce401d892286cf000c4ba892f00ba016c1b3812902e240da1b3c28f1332017491190c8851f0a3c42783670afe00221b3c617129a186c88c80030c26260490382230baa207c3d783390fca08fc1b39220929b25a44a789970c3625ac36688471022258c2b289530a7e219435289851299253e4cb895b132e186c4b5896300c2016c4a7495b8c2a256a4a7c00b081e12442848865129e15a490c4963932e258c30d896aa473018402f85c50cce23d24b1c86512c61b3441f87ef2471494644786b3269948e62c989530a7e4cf49a68493129a3ef440d52238ad221924b4c9690c32265a3f3c1f90fcd45ae0c2920d26aa45ac90b520d8d6e151c900c2a10739479e31e829d26aa0e6c35a832d03a21b8c4288828a38b14fc8f251bd876a41fc86e497f86fe0e1402d805f235a15942be857f00061f944cc898110be1a6c111897f118946ee2cf82309f3f0e147cf51ad80b601740b851aba70a469e35b854c86ff0dfc9185181811e24da022d399008945d629685311e1543ae3ec92a3134142d61e08caa8fd302143f44ff580f602047fa4fe9a3c615422a3c5470a8a00c27f2cfe5216a3fa425d90eaa2db3f742808828a2d7129c27046e7818602fc37385aaa2d318f42e6829b0c5d2ce659c8fa4a2cf0a7492351658316151c0894731810e1cc28b0c0bf01a614ea881d21d22064d328a8c3b5072d2f2e1fc933c974f0d741764b959796293c5d38b9506de2bda8a7c5cb094e18d28a5c0c9094a16342c791ff0d6618d243ac6f910ea1bea8a1c0ff0a752a8646f8d850ad62a8289bc07f00f6402a893c705289d1f5e3eb819ea2370a7402842358d6e15042a18235068943e646f8abd1ade15d46fb50c189b2024426a50a9814e192475150a585361734963509590ee1acc294505986624a9a19ec57d27010a463d3833c841b083414850418a2e1a2a06fc0df24c62c727bfc66726190cf640587c303ca48e419e85b4884f109c7a34f7b8a0212a2782c233048200c2430cc8d16360784620477d8206218232cc28b23be0b1a281ca431a722dbc0ee8ad288a339643be8b8c887305dc9a9438f9ab63bba0f5c6b70a9a01842be84510192480c281933d08aa07ac2bf85650d6210e4782838f0dfe35f471f8e390d6e196471e8551081e411c44dc51d0a2a36ba1c7c57d03d6480c35a889b071e18d244dc0610afa480c22880c90a063c1499e8e390afa480c2288503267a11540f586b708720184312941b0dc215447bd840f086a226a7bdc0c909c1226e2bf857d086e01340258565064e0e3c166889b1c6e356c82390a89137385c70f8c7f11362fe2782c6b71d02138248ad265122901be07a806e8e37034438d4cad8e1641f2655c703212922be1c093fe8cf70dc4457406981b601a218bc3170cf506d627a81b480d7140403540438c6e010a00ec0290039328e32192988cb318dc32c47b380f61eca64dc3c320b10bfe0a382fe8e370ee489b401d802a0072282c5a11efd0fee1fd84050aa1101e31686330a0a1c6a1afc0f1262102d607880b482ab16140aa435b805a04fc1ad835f080d324602583fd099a10da1eec3dd0dc531de2c292008837053c20d43018d5e0c02633d127236d290e52181df03ca2cd2521ca431519315e3688c45907e205c7de85d2963f15dc539c53d24811ffe2b98fd30633473440540d9995e324406c8c450ffe32b45398c770ad23e5c2c9891719561c0c64283f9261e0e8418c86fa94e7328c64d8b1f122e32ac3ff8cad195e1c0c5398c570d9620fc8e692eb18cd29ce06c8c4519220794539806d1909328e48b861119552e7e2be9358963f32443ff90f91959194617a86510d0d11360f0844c922f31dc3ff8cad192215a436588471022328c58f8b9f122e319a5cfc7ff195a32442b486cb108e20446518b1f0ffe32b436588471022)) (q (ReplayFast.packedGroup 6 0x1874148872283d701a4391803d0a7e1b042e286670d7207ac47a860904ee09d41c48d8a82cf00f408dc53f0aa2103c08d936e8243148c35c411b8aca3c9a034c03d26de15fc2b2812100d21b3c6c24069824200f49b785650d96000c065803d27b24dbc2bf8723256614fc2a884350b7e138435c878d10021b048fd800f085e0514683898f131635bc6c88b4518b63bac75581e1088a046c08a8ecd02c2059c1af91651d163a7c018806904124e82090c03d26de15fc2768345024235ba276c0cb024233fa1a2c003007a4f649b78723256614fc2a884350b7e138435c878d1002003c21786390aca13b459f8c531aba217c111899f28120d145e744ed800621243e58847102200f429f87230b7e4f642a884352566138435c800f085e4dbc2b281211676356491b81e110b60e847608593255a35b2090c003107a1ff401e93d90a7e154421a92b309c21c8c9b7856509da0a840188f2322ca164c09044ed800600f49ec936f0e464acc29f8551086a16fc27086b90d86200431c862f0dde3cbc9cc84ed1d6d200600184e10b7e05948b28031054208dc13b82208f1b000c9ec853f0aa210d495984e126de48c49b1816522ca0942391c03d0a7e4dbc2bf85650aa2032c6828d971ad6360499f88470bb620442ae842f001e357c5a181e10b76413c6ca455da7b214fc2ae45db9b1200f42ecc53f1889158e207941c8abb000c41f88170aa2103c2e98d89256610d42ed88a280bb032c6828a9d1b02017406c452380064afa288ca431b0113b6779933d0ab6480c77544ab8a7e4cec0c29196892314fc35c444b8cce096a1c4c2f71dc50d1e28b8554807b35dc01e8d79052318dc7bb405f99564ab435886ad07320554316403d8196340401e870100be35dc17b80bd1799017e01e8d730196340402f821307420f3c34087c70e421a2c6ad803d0e0249946bb403d8d02017c6b980cb1a0235dc4bd89771af60a44366883f108a21243ca87210f963e144148bcd05ee47843d183cf2056356c2888523035e0784170863b0e7618bc399828d055e00f4158405f8006032c6808d7712fa1934337865b0cda35e41a38d7b07120e841e280d71aee017c5e6863d053a0c4416486131296088c6ba940518a10d1e1a38d7687130e246bb865b1af219bc3268d73019634043c080bf038a072c1cd829d08962f3419191cb05ee3b2c0f08b3c889735dc14e8bcd1fce20bc1938c5121ae184c6ba43899aee196c6bc864d13420a446bd43478c9a196c1488d78868b023c74f430d878619bc37c43018b961572148c6cd108a1c840658d011aee43fc7f382f3179a18f414e81071296088c9398c50825f026c8b340cb825e05346bd8d771ae6032c2c982910d621ab437792131ace05542b4862d243218ec31b8d5a852304bc0a68d7b1aee032c1da87050df232ac32685071af243fc17991fd07d9053600183b520fe0e1c45e412f8196167c0978291070e0532148c003076a41fc8de88a70faa1ac49dc829f22a105361da907f0196167c2d0812f029a1c1490586390c3a47cc8384173954243e20b7c28d206505360018705061a196c31b8cab07da07b4356888f06d104be06585a10b2636040a68d9714563e5c0e9812f0fa905360018d6b076a41fc45e8389153a15ac1ba8a9d1ad6330c0a081290dba3afa097cd6b070e0dc41c28cc30b0205045508a9d02523afa073d0530d5e27ea072c5331e01032e38283b521721bf435386e30c4635dc99e878b0c8212aa05cc667283501861db80b880bf0bdc1e787c70e423f9a02ec2910675016e39185ba8077000c3a3933b0532151a011c41f0a95007e072812e8013000c31e9167053a3f7431886b51e661e32001c03b00060e1c91880090076000c2258593068a007c1da89a0800b1a2c114918480070014004800300760df413f8346800b219402f80030076017402d828504fe01843658847102205ac9b080050046007a030c00300760c3c432805f0aca15cc2b491ab11ee232c4ba93db01cd017e1a2805f0602266202fc00304fe0a14903805d00060a1402f803b00b605cc1ed8361128609fc1878999219a1854a4640238e0a008a009c7a727bd000e4628003001225fc01d400380760df4001946308fe0a3a001c01302de000c01d806100be016c43280cb0922103c1be86150c320a2c11184252356200402e805b0d9620fc42388171022176450488891336053476040cb8006120c01d801306fa0a3a009c16f0006004c180806100b6158c248401382de000c27686150026032a43fc2232889004e02d80610922103c366883f102e21fc00985d300762854905863d1409004e009800b21da272a43fc05b00c2109424844ed8602000a065c6cd107e1e9c06586150d9a20fc3d388a91e86226445891ee81974f7c180936f10fe0c0402e805b02e2007c00280ca860315f4004416f8602231450684ed044605bca4648c58c2a000a276c301280a2482180c03b06fa229c51c416d86021542001c03b00060e141be80088007266400185810012469c1a1400380be017402d81710aca000c1458345044605b21a2c03b26c2091c4bf416d90be23ba067c4ed0689032e01d8705019e032c02e805b02da4dbc1eb944c8b633d7c7d885b11f5922de09381bb279d146628c925890974dec0a147e58c7a18ba3bcc08f05691dc614093628c17) (q (ReplayFast.packedGroup 6 0x6f24a5c0031f390ade00182b68707000c1c14943800626ba490c003152d244e00189ac9223000c9a0490980063c2a47bc0032539218e00188628f73000c3dc486f800621ba47ac0031ad10c16001830491df000c95b41ef800607ba467c00324ed232e0019048918b000c92748b180063aba194c003065122a6001926c9147000c8af452b800614aa270c00309c1226600190849113000c7ed41fd800607f2432c0032829210e00193b89067000c9d2480180064eca183c003060d1e3600193128eef000c94f475d800647fa391c0032541035e00180d68063000c01846bd8006478a180c65b053a0c02311c65b0e0620a414e86b50d5a4bcc1ce81550ded182e13f86aa86030c0437b45db9ff6157e0e383648abb088c8f545118a4620a2277d2030bf913b6324920a89d31b0c274436d8c760db2274c003076e2442255c649014e0b32180d2f30602010a0f5c6c10cce415c7bf403983d6184401c444587b2100620f83f188620e2201cc03903d635f46cc86370a7e363c9b7856518ae4dcc6cf43d9800616e40c4934d093e18dc90e853122ea423c14f86308703000c2dc818b269a127c31b8393219e18c48ff8531068b026426c42d3853a3f247ee41eb800600e46be8d9903d614fc1698325132a0d141c084a70b0a42121c0c0030a7e16fc192837f021e4b6432a858f05420a7c2658507031600c433e85fb084610321bfc003030a458c2539084868b00e46be853f05a6366419281eb132a3c8c02e833305420e5a192c4350aa10b4e01c8d7d0a7e07ac6cc89951b1e0b4c24f934d0b72458c0c5810f17b20d141928e810a450d9e0018fd9086206aa169c0391afa36746cc8d651b0e14cc28b82d306ce06148b184a52562068a1b3c0391aca35f429f81eb1b32043c5a38bd9011e3a941a3d4090aa10b4e0f58533007235946ce8d870a2e3bdc6c78d7d0a7e264479185890ca608c4781849326de2d1c0c481bb0aca0b4c6cf91ed0d9620fc42288470fde1c84408931f21321a2c76084f305c207844214345807235f44dc80391b3e47b4111822926c63172058c0b1281201247a343258b72127c97a888f053e25bc28386bd0cf90bfe1c0920683d700e46cc8d7d05fe14fc0f5830d861a0e4c2dc41eb807235f417f81d11b0e07ac6ce8d650a66145c9b780391b0e36646be857f0b562a8c2529163168e4abc0ef8ed0861b18ec24f8fbb0c62171496542ff8072361c0f58d9d1b3235f40658d650a66145c7818231267a3c8c0c4936f05a700e42bf8d71240604f477e855b1d7908260f0891281974d3435980ca83d700e486880391b3e0e846ce8d991b0e07ac62e820905a62d1c17f8d8f0c7216fc3fc8d09045a1b8c1ee83d910be3b3411193eb032e3d1c294810728123a7a17fc0391afa14fc62b8d9e85a700e46be8d870b2614fc6cc81850b7244246b24209807207ac62e8d871b3e36746cc8d7d0a7e194c99e934d168e3594299930b0a2e2a8c7808f031ae2480c77e855b1d7a059477741eb8072361c6cf8d991afa2654104859305a62d1c0f58d8f0c721b8c386837f14e62a8a169c0031f8614fc0c2916b0b7243b2128c5070b55082600180391b3235f44ca933d1e46129c104863904a21b8c90383d90e19082601c8d7d1f8614fc6cc8995071215420f5c0391b3e059e8f6822326c5056e045828d2661045e9c5880a8197127c7dd83930b1901a60f0851700b50176001854705a600c201ec6230df900e601e853f00d200e400b81170e02141409e805d07823eac1bc92c880bb00f408b87010a0a14fc2a88039086a0174025935d019601a41008017027a3ed4850804708623f0c9b78565068e056c36e92b482b72a0451f8a6502ce2a6a08bc03d00d216049b74039800600f429f855127b200e402e92b309c2045c6cb86bb0eed045e0348a9d019634144c3803d26de15949f486cb0eba086c41e855d0ffa1b0c0078cc31ad62d0c094922f074a07740ac855f0ac2056c1d1811709de0d9c04a405d80d22a7401e936f0aca032c6c481eb01b2082438086bb00ba04642558b42841300f49b785651b2e176c36541eb80d22a7401e853f0aa2103c9b7856501960c9c9b182230bae201c42286cb1b2e1c04192850522b214446b58cc3028208043054039800601a401e853f26de4f6401c85bf2566138435c86bb0b0100e601e853f27b215441048069081e4dbc2b280cb03d60e2401783f1083e0ff41fd840121da50242c781c702ee08042c087010d763eac186896f07fe09a49798635064e14cc32685ad05fe0d1c22284e9068a08a408c8d03007235fa1a2c34518a913a6532822915351116588822916810d1e5db8a4f172a077457b42ff9d523a6476c8ed71daa3b6c7648eb309d212dc17f434598a631341a38c5882cf08a45178e99011e2a52034c03d0a7e15449ec872300d2059c1a28389800610dc2dc818b1f950d1601e853f27b215443918167041201a49b7857f083e0ff430e865b1065082600186c10b8a199c35c8333066a1384824914f072a163a0f5c63d053a1b8c87a90f707fa10da0b3c0690e4600f49b7857f0a7e15447e184311f6a012c85081671ac6316c6c68bd704523a640478b45030a42f20b3c03d0a7e1544034840f26de159406581671e4e340a0b3c03d0a7e154402587231f6a428400d806926de15fc0b38bd103d6) (ReplayFast.packedGroup 6 0x88c01f831f047e120c24493690aa215042578e251e4e3bbc1fa8eec847f154c20784870016054456e41679eb61e82082c11d0c2a08fc08e845b0d9621243e5816716ee34fc56e8c11140e280c0ee87a3020a390a39bc00b064f103c1934167847e1cdc0b380d88e97103c396d37d158d08fe11f86c9071a08042818ecc864f4da4697412b8d7a0a64a1d411d823a330c3a5811d025635cc19386cb108a1c843f08cbf19a2036444a872d175e24143088cf6920b478428e8ce48e5b1cb4308840f085e33dc92f8cc8912b24fc365883f102e1b246b28ce9282e332430e89050626253c11182330bae1af47de474b823a0c9c678472d84864c22095c12b1ae5047608e81431ae504ae364812a823b00e4193811d0d9620f43fe8d468de71c0c83e411d9ae60c9c365883f0f4e1b2408e8643062604ac1c680d90672088c16482cf23be1bca095c235202904766b9818f064e1b2c42487cb108a1c843f0883f0f4e08fc06c83390676088c01f831f1aea35e422190a7025204ac08e8aad15d21d2c28a872d0d162254238417d827e0504085817c9af3383c4c98de89aeb38b44c98e709ae71b242c082010a063b4a6a3cd211a8e48ac8eb4a41908a1f8492f803893671b2430e47db94823ba43ed8d36880b1154202854a913344f44d94025804a226209ac335026928be1df8a2e8003038c000428f89be0a3a6b7c07d1fe935b62a091a2925b42b4317437586ea24b26b5c0571ee11e1e02b8786856f020c15b4c9b81a2326a1b3d3d906cd244e1cf8912933f18f44cf421f81e2087a4a1d07f128523d683f88f49acb33a49ed8bae986310442e94a41966629040f28b6c864f183c19347a18f422c6255dc51523c11da663487a3172d1cde368883f0f4e1da49ed873716ed1da63b48b04864f1b242c083270d9248a24b1c7a7067203623b9c649013e1dca193c327047f08fc9b1437d9e663e8a193c605064d0d06051804e865710942c04327a4660cac30786c911be16040a1832706fa0d041118d6486fb1d141008ed286571b04195837d13a2258a195c60f0655290e2b68aba865748cc6b581430d9216041008ed3148630c41954d6ba466237a6b4d34326d1227642487cb108a1c8444e4d678ae615e41954801878a0f0c4004d65a3da3992680c3b51411098e1318d008077515c9ae81d3014216d42c9803a843b474410e4d078dc20b22681c141254607041f54d018532088267fc705076a42e262ec1df0b75316e0f08ec098ab15a463c4c4d849610b420e823f115121460e488508cc300c420e897485b30b64330817f019a035a482c0a1120931160c48c450b1a1adc4384c458312163a44cc02d002e23d444c8295030e035a618cb6f03ba34e21a1c33522c90a3e1478343085a107419443df8afa4df2089c18111de069c1ce81a30226026c1ef942d10c914c6792894e8a3f14c41644045870a07dc0d48045034514362b986cf10921f2c4238811246e07841d183a5124616ec28f850d2485204e2c98bca826b061c09a466580a24b6433684a8878f0f1c332932a8ec3150c124823700611cee2c98812827304e41df83608b57078493745319e5a0b2a296d0d50b55149e298852d01ad067e06180d3040504162bb86cb10921f2c4238811107e1d9c0f292410b76248c1e884e501da06ec16a92430a4e1cec0478fc10ec2067c082817a97af0c4c0834bd1976e43025e7c3af200511f62a6847d0aa12ede05f910e972b012c0d44b4185320b2259fc3bd077e035a214c4af08522cf60528ea296771534588c6bd0862154a57bc5ab0396163a04cc4d90b1202642a3455f865a157c1cc4aa1954237e42bb8abe954315a48e44a818a7e2a0246dc32d075e236c79b406186e6018254dc42d0aa103be19880ee952f0f04836491b80ea15f448d46738ce619c406b4a819f6a4a5247ec1c711f9176e1e085da94e70ebc1b88f34949f1adc7404a3f8446132245bc8b7249508d626f82349473164c0bb82308cd719a433580d689df13bc9864a2f865a072c1cc436b91720daa265c3b50d864f4c265843e80bf196c31b805e8997132c9c845358a6a253479d4a25a0fa212a180c70306011dbe1d0876e86df077c2b5836e942b0e149914a0d8f1a0b1a504c86b0df12816360897293f707743d149d982263a04018424b8aa2033c2a18541049608e401849cb86060c4406b452f8d7214bc2a484d4935f03048fb49ad8d82199c37f499b80964e524ccc1f10a9a1abc4bd499782fe0c1243ac1f903e247f43988185073512e61da82c3057e449c0d0839a896f1c141ed8874896b12e44cb84b7096a40624cbd1b10976407225cd01f237e12e48d949958df6417437c494b814e069c0c084df20d64d8c11c894a9327061432991632376479c3a74991893e458a4c6c1e32489262e61882f893130ce44c3c223063d05860b09060863f4e3c18f894e93030bcc4a74785838e1e124bfd2930f091d360e4874c92fb0e1c45e497b876a1c1482991250df125e61c2897291ef0c6c47b497786fa48c2057c0f3015d000e001920c92eb000c7f4473180061cc23f4c0030fd1151e001854692e7000c8de4235800608d243ac00310e925ae0018f0492d3000c8a544078006101a45ec0031179258e00190dc8337000c0cd430b80060c2a4adc003219d254e001908e929b000c93041bd8006)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22264448958930f118c7a0498393062b5428a8aa8912b480c9db865482e722540b949838a261474557489591be22524bfc70b26f5259e7c1845f1f0125860c9803892b346e48d08fae92973db431745f5a40617d432a40e38c5e18c4044852281b7036c0718ff8916b22d47c44933a322463c2308f98920b4edc20648b5a2e611848bc4035818203440ff4033806a00cc749445da1c60fa20c9cc6708ba064c7d64895912a15d42b38abc912b2b5c2b78df6911322247d684631f512226233915a90b310bc2994813a5b64edc7ab47a5957a37dc0ef8b5c8e6f144c6ee472d9c9a37d42218d8288bb46bc22e8fa68a7303f429c42bd857a1b8a38ed20910f515e62bf8ef08a9f21647b545319b2639d460c8abb1ba9146621a9368815326dc75c842f0c8a4acc751804912ea260c05480c301ea12c490f450d8af215b455c43d38a7e1cb41fe858e86574dbc195936885ff1b0c17f410592662b6201dc3d3020a00ec217936919b104161e9803b199232fc1238b2d19ca041466881e10ad24cfc423881124de2e7c66143d3807633a46728cd10ad2336429f8c56848f00ec668803b07a6332428682470285143601d8ce50ad21b2c42487cb07a63324286894b0285143601d8cbf01b235944c3885e87a700ec1e98cf719ca334428b85690d9633644238811095f1c742dd43d38076050c3798cfa8653088c15942ef85de1be2123c42f0f820be4959936920e5033e17d9258807700ec067824702090c9e28b91e080771b3441f87a701b2041401d80cf108e204419c822302861fbc193832907a6386c5b28fcd05ee184471a43d381b200ec06786cd107e1e9c19c8223136e0414423881102861fbc1938329108a1f843b3936925662e7c207872d007205dc1e984af0a1a370411a8e528a1b3f341569316895f184406743d3916a2d32194cc09160a26dc5f18b9f12b10c9e5e18d39166a26dc688808f1a5e4da45cf840f24e23412067c0cf24660412067c1050076033c06c86cd10921f2c193814306522ddc6088e4303c21e8c7308dfd1c4a204c10343298d9a20f43d88725108e20449ed88d918122c140f0917117a628ac4ea850c864f00ec067810502861462067cd3f019e22449b140cf80762f0c9ed80d88077225406780d900760ca42b283d310bd00ee01d80cf020a0c9c8b8853101b21b344238811107e205c01c89c5095e390c71281e10e6e16ec28e8e60895f49cc11191e91d0a35b4366883d0f6220fc40b86490ba6315c207853f167a12ba298c6cd107e205c29843279a7e45c46828d210ada0c9a067c895020a033c06c927304461b3448286470a9e211c408803b11122d346e08d5f0f4a078442d85bb0b2636d428e8bcb1bad222608280cf01b249cc11186cd120a191c2a7803b108e204442287e1116a00e44e2895913e237cc70d8e570a7e4da495986f3081e10d43968e5309c2062c52088891c9525660f089588a9f15f421585e30d66153a4acca2b127f49bc01c48b5916a2d6c5b78b8b16ca14fc9b492b3173e103c21a872d09c22d0c0c5888923ba2dfa482c03b019e041428cc6cd107e205c28c8dc90ba6165620793691b691466366883f01b2211c40888170a6214649b4936f081e15942be85d3007216ac72145198d9a20fc3d38949067649cc01f883d0f621c9442487cb108e204440b8de91c3638944e98569025a078491b885b0ba6089c2dd83a30b2a104c28c4737a6d2103c2e986f31cc914c65bb8d6916c9033e29880cf0076036469c8b3520ea14c468881051a4215a43668847102220fc3f78d391aa234bc9b486f3173e103c6a68d951d82065c26245318e6e34fa193c6cb107e205c19385d2807714c4366883f10921e9c3e5803b1312252c06c482d8c2a00e201dc10500761b344238811107e1fbc0678b9f01b249cc1119309081e20b46ed89931b6920b6364861128aa1c344828a2b105a00e2482c9931c3520b66ca926f105a131201dc03b1b8237246d3856918ae14fc6da403b820a1b3441f8817007624fc2e99417120924fe4c98e24920b103c81280388077137c01d8565115f4dbc71c403b8d9a211c4088e390076395a454c51721323b04352868b0e5e0b5c0d892548a63348469c88a91a9a25944b0818f020a05142b486cb108a211c3908811115e14c468848cb936e10bc4c1824f12e914c64548d4d0d9620fc3d3810522e2252c68280d90a3a215c1798530915f3b0428b86a5213206c4345859505ae4952454c6f31aa10aae0438083059907d60fa82aa85ff1c0c37d4247848e0bfa44ac8af02091e963d285730ada368a3d2cd590ad2357221cc85b08721e92096c3a5025a0d42185c30b0d551e862b48da486533ae44c18b1110ed08e611c88a8849b10bc9b440cfa80209340679365256610d4194474b805e0c4c4b5864316811cb629f9279046104163d086cd107e205c082856514862a743a58add08561cb23a5c74b0ba51e8608285770ae237ca257c6bd0d6e04ac14c825512b20e5a1e9c223136d075e1d281d707a5122681888ce890f0be44658f7287eb262c4a74235811e08d211fc51d17bd08d628a84c4823b475411a4105823a185411f8105023a050c4b3922b0d9231344bf838d1d6d08fe082823f028508d611a8550847f041408e845b0d9621243e5883f0f4e1b244bf84df189a0e3406c83390676) (ReplayFast.packedGroup 6 0x19941b2920f039e1cc2156cf470c222d1c215840f0d96211439082ad092619543268e3d0d0a2d5c6be42ad8d9621143f0883f1c7a0ab46b24b4780063d1c211843507b928ae0e7823087bb0ebc9c882a112250f4e5c28b8f168e2d7c5a985150886411a123c35f07dd040632386e31d0a4c24211843502260a6416483dd11e9000e08080031456091c1e98b7e9aeb3654729411389c222c435e811300612dfe323920b1c710f4e00181011456061420583d3207128ae08086f50007000c0a18100800704044d18f471456000c5bf8cbf086a108c6b9c2a1119d2dfe0018f470b7e268c0808519084613845bf4d698e1a1b8a515c6392416000e00181010c223d1c2df89a30c72181451580d512960a846a5c435084600c40c09114800704047a389a3030a2c4488984e100063ffa68bc77101b134266a58d171a12497c6934d678cb601426b0c0d918da35461da805e978b4dbc5fc41358c8e482a080c6c902022f14323882704ae0c3c3028f1923be0a2c1c286150ee204d40b980d924162e2c9858aec80cb01943684bc58c222f1430a8135189b26e46264d1398fe15cc6284c4d9c3615cc6bb4bc5826a2f1473d8bc5026a376c3688b8b107e38e43f78c1d1cae145c39a8e82978b1b445e28101026a38d43028615107a1ff401c8e6d1c16039c2c9923a978b2f1408081350c2a36d401c8dc10f6a2f562c980e6978b040430a86c90a6600e428a8f010b020e147774b4d81b22d349ef8aac855b1fbc1564b578a3a361c28a8dc6925b2dac6458e210e562b3209ac6111e8e1814364892d0d8e18e42df89a3084610d42708134846b08d42b9909e93e307cc0fd8d5093db0ed4382927d0fa924b631c920b0201206e630930b154d040601d881b020216fc4968959893e3f72496c03b0b7e3d1c31c810111370a7449646758cea4bba40dc03b1e8e0404396c99f0096428211acc710ada314a080c6050c22040401d8f471346108c21a84e08203040401d8f47081e16fc294842b0aca08d49b780390ada37aa11ac6cd107e1fbc01c856d0ae6368c5ab823517d912f624f888f212e187c27d90c08687110c77542ada2aa00e2080c03b0c723d1c2df86c90a5210d408086c7026b1ae424889ed14560a8406a894a820300ec31c85bf1e8e10ac4df852928121dc429986cb107e1e9c080813506862d3c5f28d611a26370c6348dd11b520ce47e68443055a40a21a1c6cb108e20442998343097a0a14144803913e231341568958826b1b2c42287e1007616fc7a3842b0a52103c09a803926de226a09ac0390a2a3c02080c03b1e8e15242df86cb107e1e9c294842b0a6618e44df9409086a108c3b88101026a12f45a78be51ac2344c6e18c691ba236a47e6833908860ab480d44bd8a6600e47758eef0a261cb21a1cb0718162f142d58bd4826b04d401c82ef9dd63bbc28e8dbf0886368a09ac2ef0071040636485810d9620fc3f785331e8e502420785bf13460a1413b828902ca05a48738101006204d41a18d510caa124c40d8db7097a40ac70e481b8d9621143f0881b1acb00e444dcdb31b42226c8ec481b8d9621143f0883f0fde206c01c8de324be38626b1cba1160e4f7c52e436b86d60e626afcd1703ba2aca6aec0bf223908561ff82149ab333948414d519346092a6a6c4fb09f21bf26a3c1550f1513be2e284ee98cf126406b4301853a319c1804d39853e035a10ac21525f9344685990e0849719bc33680d68473137c125842d083a08e40184d05a1324fcc3524cfb8a6647020f6c6370cb607b21dcc70507724ce267bc1e10a3a15cc2dd40b98e0a1b0431e86671efe02e437c84ff07761692032c1df00c917d630185f48dd3127c2dc858d0d661ba4447424d8d6618b2054c24d015133c65fa808f1b5533a638281d307ae471c2da4ce599ca15dc2b48a5099cb29542b88bec99b3391c5bd81e11a851aae05782d10d5524be42d81e10b2624bc1e84cd19be615c4569430b8c821c0c32d92f10a4e0c2a664c4432189330e05d8076997f19941fe92d885df145477742ed84d20bb41774c678d5a010a08fd369023e4dba372c6ad0dca18b24c9c42d26d11bee3ec86fa9307260c4c94c4d9dae00e476d84651d0d26264c4839897a32f4477c495b8062129c4ad4c1982e63bc2604c0f905152f8e01c856d1bdd2f4e207850924392f4635992e29787237c8004baf9ace2c1201ec03d072d2dfe007818500061ae2032c51700c91b3e367883f239a2d6e30c803895ab2b545ad81e516e12d6e5488ad5166d2d0e0f2805a868301cc1a049bfa6ea4a3431642a7854e05244df4b41814a00c255ecabd14891dc63b8923092b3256478d4b35808e01da071c5cd01c52cb697f8bd082633bec26d40e38a4604c404380e2962306142a284a70b1d2a7606a8e888c4f4974958461f8182030c33e41318262148c313861f018e2a72582c60f007127568ed89d495ab077c0ee8d3a93db1acc4f686bc957b2b5c0f08a90957742ac2338f38955f00ec73e4a9f81a202fc1914a9d8b96038c902867c9533127497a4a9589fe18c231ac5cb0c69162e8a4858a948718ec4a54a418c764244291495992b240b2515d429212d280e87793a91e8927c67d091a508ca467a4eacd9b1ac6145c6c249c5a5d610da4c9ca9f152a145c54c498b9e6e0ebc4c4c1c706c1256623684652051)) (q (ReplayFast.packedGroup 6 0x18641458039070a1b4441f87a7239a2d3432187050cb607b414b80f5228a14d24c4c65905921c143b880bd01b11b3e32c830f059226242f286cf160a2d249858105070a229a582cae91313196418782c90cf61c1403086c90d9e262458280ab861e0e1430e807508ba00640554b05a7d6041c569811916dd262636782c90cb219ec18783171946477c12b8619051600e41c286cb107e205c3d3833b282e2aa408c8b488d9f1964187877118c61b3c4c48c9295d348945824a998b3e129487846598cb20e141648a05153219641c280610d923bc42be861c953319641c28665059125fe1c28665863a229a32cc65923da08a4332930b0016103c496d36914a51996005840f26d22bf232cc2c90ee21964332881b8d9621144238721102224b45338b1310362f54920492d8e0a24b44bf8a7521321a941da93f292ff49040ef85931d82039c643492d96422c5c5ea86a48ccb3c9c39a8c7e8cb31dc4365941d0c3200e420a8d608a072b3c9ef8b6c859301841648e4916fa140c2b48e028a0701843b88ca11b9e39249858ae3070a1994734851715d111fe5678b6d26163232164c92d0592371c2b48dac859324b44bf856908fe14c470740ab861e0e14145865923be02ac16486e11f3d11fe54c892d12fe15a42b985030aca00e45a9851708fe2fdc5a38dee96ff08a47c3447f96162dac114937d08fe3b6a5a9cb8f184238f45a3c229011e4df4a048e98953324b44bf85690ee231f24bfc92d0aca1dc464b8a9916e6303c114808f1d3250249be8e208a0724b410b892d0a06237c2b98b5a91bf4f6c60745038ee2325c2b98f60842f159410b83850c32237a10bcca304ae0c5c18e904b0a060a2c3048217174e05c2496c97f125a14c46ed492d92fe24b4365883f283a4734207803907be2c962988e38953314c472b492d8ee21b44a0e840f26d224b24bfc97f15321a6c5f44a9992fe2a648f682291842303c5858517261629841c28ae99dde1a647784a99a3da08a430c922517b128369ed8bde92ff1dc464b8c6d164a25fc659853d03be29e464586cb107e50748e6840f07be00e229ec53d1d8125fe3b8897f195d27ee361897293e715c498545d98d9a176471c49d995d24f7c5c349bf8f4e435c6b1499f90ca28324cbcadf16f24f7c64e4989820e245a4b4d3db19151d2e5348a5127b62ae22e4c0270e95098e2e4826286db17141b646e58dc21b9243cc5cb1531008e2a080228a5f124429748758a0e21d2435cd6d13b1132e27f874e8853006c2144099817602621c0c771252900fe01f8d6a84c70ccc131430d89963cda02ed3f500b9032e1c0830d019520e60618968833702140cd4753952e40f215bc0f3056d1cc6a0b80388ccb1c2c9bd8e648a0b1c142c1818526761414398839a8b870a7408786a68ac318f408390a11072020c0508435118a45b435a852303024d52298c29d133e1cb400b801b26d212a435a8f0d26a912a67ee916d0951140e3a9904b241203c44324471a0a2334221ac29d05a60e6c83b8501132d102e31e829d10523ccc335894a87a70e84326907683734f6c5f4415f8e162892089c41500710186302800382be000c03081b928aa137c984843508463fcc14c8112876f483c39842ef8d8642d2030c00302be01840dc8647065a00743719309086a108c08985c305324b1a0dcc15f0286057c00189a31e8e108c21a88a30b7e1bd41b98d4a82bf0bbc0af86151899057e1db815f0c221b44177806100060f4c0dc8db487a70f0419686c30922102c0e3927b259106e60dc83d307bb10ac9b443b780c218440af86d105de000c36189f3076e36d41e9c84710222d9471a8e1b18b634ba1dbc32d10ba124428c891086bf0f043f58a0905d60e5a177c00302be1b0c4d18f470b7e10d421188a30d72124435e82a1197d06e601c82010a66140c76885151ae9057e0dc856502be0bbc215937d1c710bbe0af922d037306e4215815f26d238e20dcc15f1bb61dc4001815f0c220d24368883d0ffa211439087e1107e1e9c06c8e0f171639c46cc8e7b08862524985851508e2158487d885f0d1606e400f415f9e8e10ac1b280030b7e3d1c0308611085618e44df840f0ee2057c36688450fc2211c408835f07ba0edc299872107a614c401c837724be0bba1eecddf1b3a39d48ee8e5a87a71b3442287210fc20edc29883d310921f2c1ee866510f221ac01c487997d2357c3d1486ba4be4c2c55f4665974a27ec53c43dd99664c2c57843b79a1235521b9c26121cd0d7e6d68df91a4e35c42d58b5e839f15b45f6415f8e5a3d1a080c1f707dd018630a800302020d7c0af806111bd057e001835f087e1b0c1db8705039e0f740af435f86ca04020afc00306be040446f81cf02be000a1b2d02f06ca361a0afc37302bd0f76172831d0c0a21aa080c60502010ab619683af272207a44c441018202073c00183dd039e040415682f30d9621143908ddb007221e473d43dd8e0a0edc361843f05ca0c7443542ad863a04061ee810105590f7600182ad06bf191c16783af06e20f9c1af9308855b073c00182ad02bf0cb41d7939103d226240af828a855b0dc400141cf80063d1c21184351346228c156842b11be0f741b981cf17c5057e1b983e702be28f21b2c56d1bf10ab63028b4700063d1c21189a3086a228c1b882ad039f0edc361843f27a6) (ReplayFast.packedGroup 6 0x7842b4892f0a7a389a193c06100be00441ef83ef082620ec366884710222114390844903da41d408c936f0aca0c9c0f0892f0b5614f401c857d15bd0c9e030801107be11249b785650d861b2423f857d065a0f042488cab1f0907b63618b6d078207b46558b01064e2de2224c0610022017c1ef83ef09762df42248e2a897701840088dfd00c2004402f83df07de2d6441d8df1246e0e8470186c303c232ac6ff87a30a622fba209cc73191a21842b48f970a7a164c64e8ca101b2196c47c43ef9666347469b85690d96351441f88471a5634fc36187ef10220cb41e08cab265235045e086a50a7e1cec26043df8022018402f803b07be0fbc2098e1716c638ac0f08569267e1fe410388470742164c40892ad1d82389a224c01100c2392429881e10ad23054103932114723f02209c0610022017c01d83df08261b24366883f108e1fbc408936f26d2047c2b2857d081e00e42d58e490a62301ca04808f1d063a7c2848515050a391420cc7030119104e030801100be0f7c1f7803b0d922db4a1b8b7d267e211442387e10e4220442988b0126d2103c9b78b6d023e15f401c851323ba3f4c8f08b750b2618945bc43ef80c200441ef8c7300c200445ac8df10e562ae40f086cd108e3794408936f0aca15f449f43df80be0184008803b166634746208d3719760dbc99f8a8b107e34ac3f7853f0a6215349b48bc10afa103c8ae8e8283db0cb40dc408d8c6e4f1a008c771011a00442ca800a8023023400885310016103c9b481ec8023017c046801118722c4c63181e118da1b0c1e0883b01b214c46558768863b1b0c33382670c1e13ba0dcd3291ede041a046c771002206e4005840f011a41d49b4831d16ca04648808377158d0c76008800b081e06e4046936927b60f04361853119562bf418e8bf903c230045f583d38ad214f218ec05f1779023606c805f0372004400583c10d8614c4655831d0e6a30f463f8c8717320bdc046431d961e2c6457a8b2105ee0aa628b88568373059c005840f26d22c940bdc00b081e4da40b8d3db1809059e005840f26d2322a08ac5c5124102360f0851722f9004600881710ee2023402f93db00760454005840f02ce05ec7e682f326d2041c0f6417b969e2be408382f321fe0f4c38f4167a6d236ba08ac05f0016103c9b48d0c811b017c01d8c3918c631a458981e10d9a21243e583d50f460bcc0838b9680cb164c1d089ac8023017c0b887710076002c8f7840f08321054209803900221b3441e87b10e4a01949ed8227022a059c04693690a622bf2046c6cd10921f2c4238811108a1c8441f87a70ece25247e681e1263248dc38b87150e260e941d187190ec605ec98b808d163a12ec39e909909e616da0b3d3db26d214c45fc4115a6d214c45de406580be1b2436688490f9600ec032811502ce06e40f083d505e6041c1ef8c870f462e620dcc3df162d059e1ef8c7e822b08041c681671d9901966238c3d187e2c3c9be83df0aca0194531401182e2017c0058415007247bc2098419081e06e418e90750022140c08a81e10c1e33cc29e8569199d04563078ce28023089c9ed805f00761b3441f884510921d9c40487cb07de140c0f08115263248dc3c382a90bd60164278871700221ef43ee9421040e1122281d369164d0fbe2988baa863b1dc46198c2b161a078418e853c83734da465b417180be05c43b883ef27b6140c0dc8b5b00be1b3442487cb108e204401d8bd717be2be42b9892e8a07017c01d8bd717711346423857309a10fbe01d8c3918c62c4c3668847109220443e58c6d125e15a462f43b98c32044a18ec569184d06e602f803b0a6206e218bc9cb020d07b69ed8bdc82e318648c68038815715cc912405f8592017c1c289fb00c202ac02f82c9062e07b42b28385063a15cc01c807502e107b603082c900be0c5c05581ed070a1c143658845108e1c84408831d076a41fc45387d51f3e0bcc18481d303e6035c2da85930dfa193433686871cc10c765b68dbd180e023c45380af1d3d07b6164897f00bf018416480ab043a1dc402f847f076a1b2c422872127d21ebc4cb870510360c740f6853c863b2d2c9858aaa80bf1dc4382831d0d9620fc1da805f0f4e0fb406c850303a63e5c2c98bcb1c490c5e1c2830f114d07b698e904081570b2405586c112f207b210bcce527b63a320f6c1ed01562ebc16440ab8d920b240f68317061e085c03087050cf602ac2b28705076a041c1f688e9006a482433c936f22450c5e1648317070a27ec18b82c903da0ee42b9803900ea15940b8c38512e61ac4909939902e10ee60f682c9062e0ee41c289fb141a0ed44538973015e1ac490991512732477c1f7856517890fbe11490cd16fe2ca21dcc38513f61dc41c2856512e61ac49098235273201d40b8431780c207b43b883b90aca0c5c005840f26fa31fa1ddc4151ea50ee62bb85690ee21d2a18bc56527b62f120f6c659061e0b2438286cf03da0ee418b83850c1e3e7c50a83ef00720eec4cf86712836164c2cf87ff017236d218bc659061e1dc418b86d1107e1e9c29a431795d207b632c830f059219ec382877100c21b240f680ab0da220fc3d383170a6b041c5a643178d9e1b2403082c90e0a196433d81ed0156262418787a70e0a0ed408383ed13b2074c29e41ed8cb20c3c164867b0ee20c5c65191df04ae))) (q (q (ReplayFast.packedGroup 6 0x1acc2e58e8106fd01ae7c7822d20fe4bec0fc81f703e20404128823500d612741cb8a4f11e90276065804523164f5c04e81431ada0dfa04ec0cb082601142e883a1013a050c07a86cd107e059c5508c8b279e435c7c844358d7a048204ec0cb27ae01148b88f952316068c3a6809d086a050c7ea81811482094221ac413019601140d18393231645c40a18fd503020ec45208a428827011406583f18e0a24521b2c43522cd0d360ae93a3054200c2128c66b020108d631d92f5054221bc8ef84d50b5a0a2c02084db09aa1234a18417b893e485a080c63b274618b40668c6680af127c4478749188a094202ad23d1189011602a8057008a032c382830f0202482c31e8470808b05ec06580570d924f6c0228d5882f708d402bc0550196015c0bd920b0c7a12e49ae8db482030e14080417b80ae01540bd86d1108e204442287210e0a032c905863d076a12e41a68d0526ba386a1a6c6d1108e2044065920b0c7a0ed41879127114e1c148118e5319d2141471a42fd849641da02bc05502f61b4441f82fd21ae211c40880cb069a2f9486b8bdf11921c141da814300ae0bcc87f864d0df2003c5ee434d82f6174402a86d1107e0bf486b88471022211439087050196482c32583b5064e30046828bf885fb015490582fd0c7a036217ec0cb00aa482c0bd85d10c960bf41da832718c10bf60658055241605ec2e8864b0da2211c40888450e420bf41da907f064e31fc82082f300ad0bf606583b5064e321a074c5150071015e1da87052046449c45381f1049633a202ac05501960d9448d8aa080ab0fc406586d1107e205c02a84131bb501560bd86d1108e204441e87b1108a1c8441f87ef07e20a941e584af09761a947609041264a426427981b105ae03a417e92450f3e015402b89470f6e0eac1a644bb81961b4441f88170826395a257c6d1107e205c0658e7b0827466c2b0423581963a3448d82348803211c40888450e4220fc3f7932511510fc60bd83cb0196104c1d0816707e21b34422883d108e1c843d88811008a10049ed834f11ca30844738be914c20d4484c8517208215dc093872f05be26342dd440198da29e465985170aee12bc2004413819601140bd80cb0796059c3668845108e1c8440883f102860c9c20093db11ca30844738be914c2426428b90410aee0b5c39785b3116e16ea200c96917490fc646f8c9686ff14f44774327830a0dfc8899368861717444d9417b82be032a0b3c4bb186d03d629f93d91faa104c9a685b90802062c8fc80f506cd032e3b8805f02ce00ec065817b06160c9c366927304460df41f885030d9a211c408907502324f6c005840f177a294c2a991710aca00e45108bf88a072114390852c87e3017c0b3803b02f60c2c939822306fa1b3441f93db0196174446e89bf22e230041e1cd6d0a7e0fc49b443278d9a4f6c939883f108a088c40b872106fa2c1c57e934303550c2e185816701961b340bd805f00760f0c2818c870d9a21243e5883d0ffa211439084b323de088c1be8c3d11fe23ec5cc90db1fce47843d183a3074a139c07581e10e861dfc3e787bf0a4a166c32b832718dd158e19a896a8a07211c40888450e42140c296c5630357127c31d921d03564b9c28480f50d0a193492890f30c62167c69c4503988e324c63c81e10ad2002c5e985ba8787059c06586cd108a1c8402f803b161e2c5c4508b2108fe2bd48f08bd300150c2e0b3830b27b605ec01d805f24e6088c08d8ba906fb18ec14e90a1014a027c43c808309c223d4799880104961264318430b8196059c01d805f184a23ac619830b172611fc614430b85ee2c347e68c2a82f7032c0b3803b00be0c2c939822302f60ade14e8107214221e404180a509c223d454e82b6861732cc4958c4b0616140c5d2430b8d9a2114390883f102e18ec4b491e1093e14249a184d48197017c0b3803b01960df4381829d0b864bcc1e283c309320c2a1bec0cb06fa322c0b3852c8a6f0bcc29b452d80763cc49394445a14206e405284e086fb059c065805f0a5a00ea0e7c29d06f9032e222856d0c321b3401c80cb0ae6073a065c16700be00ec06588490f96211c4088bf915fa24bc5de456d82ce00ec02f8445019618649ed86cd108e20ec4088d13187a31fc4978b1681974bc432d888f0d661ab40658caa888b059c01d805f088a05ec5d244458ba225a4748853f082611121ecc3f107b114f615088f48a6b25a460244018a7e100490e41678ee2017c0b38649241617640b3805f0c92482c29a805f0a5a322a29aca3f24e514b6748847e8a0711fc645416782ce140c9ed800b0e6a2ffa281c17b00be13c6382926482cf017c06c863b2416059a260d3db183912ee9ed8bb488ff127c7ee82d30d66032a224c29d265245b49ce88c48827127c31d853f084a4cf42dc81cb0a590fbe45285ac87bf296c008405f91220046030801103da372403081ed00220f7c6e786c3169636f402f8d0f03c236942b48207266e164c6d883a1267a1bfc3148ff287bf07b4030801100be343c5a58dbd1b9e00ec0f086cd108e212440887cb0a622f843d18dcb0f4224ba193c56d247507b63b8801100be01841ef83ef082612ec3668847102207b47218e2516ee15a439585ab26de2b742be8d8883db0184008805f07be0fbc25d86cd108e20444228721107611240f683271c2e) (ReplayFast.packedGroup 6 0x162446d4139838209d40e0817506e20cb49558f37075e04e20e0c1750dee3cdc19692ab09d20dc49c8829f075e0dd41f381c1147a16540fd87e9093212941648e3e82eb0cb495583af0dfe3cdc0bf8181126a1bdc19692ab09d21bac9c883710ee20a84498837507ca23dc251803104ea0a1c4c58b951e8e05d42b28e3f1c56322c34d8c048def09fc37b832d25560ebc37fc1e70cd51bde1b883af0dee0f9c0e0826f147907069c8832d255613a414f8f371172161c25281c103f61fa237bc371065a4aac79b83af04d604e64c58361027222e425288f68dd71bac1b883af07d242ec13a898a8dd70ebc1b883eb1e6e0fa419692ab037e23dc25286e9917209d451e443383f2035a210c43308411b5e6448b691596046434f8198869b0d342a646cf8e0a4b0a219c4331e8e4362210c6451222108447745438c8e16fc37a829d1e8e226c7dd872c806f0e2c01b434d8a861acc2a9843106991a4600a8cc28ce33c3c8058465201d176e37084dc8abf1a44346453d820200ea281c619028618dc28186910dc5140e3088503009a050c31b86090a7a4dd43bd862c8a7b0a04141896102861a8c9bd450384221dc412943658e0a0ed41b285c2897b18ec4ac84bc89df160c1da8705011e0a940c780e7068e167c5bf8ea50a724112257d3550d6a3f7223dc42b1e8d11de23f85bf22360a743aa887911ea138417893551e66073c8f29252882708a43b88c3487ff11dc8fd41c3838607144d043fb8cce13ba1d3c1a90bb6069a1aed11107310d6e92e887a8663115c22a80c30ff50b9e80d8f1308c2406214bc3fb08a9016680d8f1308ca407a029c05300b23ea2132c01f0d922f0a0e6caa315ce110c55f41c1838214f200fc01f05ce099400f81cd26de38fa0e6c1cd0a9909962c0860d003e16040e686bf052e154436b832d1f564a1c1ff85cf24ca024a11fd2db276e1bda00fc01f0c2e160460c401f847e11ec335833104f2007c3c28265054f14fc3a942658a662b3481a8d7d16ae38f200fc26f04ea09e41338201003e100c96d845506b64cf4281401f84020a9c257801f04c90a9e29982a6866309bc13c82610662104c338433184ce09d41378d6d0c3a1afc13084310d7a00c40838330854f35f4100874520bd099695a8aa2847f11ec13241ad835a144c28a8c0a835b08fc5f2401f8a6649fc1a4905f256a260c7d6919522a6431c08181ad003d0996133861d0d7e09e4132866b054e1acc35b85410a7e1ba456681431082157c3c28393256a497433e83a6854f099c30e86bf04de09d413c82610cd60cb47d590af0d9e1ba40a187530b96157c56688cf06ba15742a88393009635f4299927f054e14cc1c78c0e8dd319ac10087451d991b3e133861d1f5609846b685cf0c3a18ec2a686d70dc51a8627d867c86630cc4913466b86e2262c2cac10d0c2a099c08686130d4216042ca866a8d43043430983710b0205cc2ca86110a1e33ea001c9b7000519c602789748cd709bc00145a986e227ea086c10d06e2262a086c275021904f64938a5e821b0ebc2d48371021a418432c410d86e20f9c0e0813d021a1966845854c8caf00ac00b82528b530dd45398bcf0c390106020855089ff13fc2d44625927a2bba1dec3bd07d517ae35987ed0d79176e0df90e8858f25ac16345d99afe110c72045c9926a38fa2dcc70123d116b6201886923f613522cdc9b700c108f621789b7047a09244ba4595804642543b0887689fb16fc447440789fa101a2c5c5ad0aa115b629391b4877b4a5c1f44131826214ca097c32d2652142c9aa83bd0ac2102c188812e8ac3172c0c0852312d602848504375865a0ebc1ba4503a56a2b32197c32f0a0515768898550889f2a6c1bf84a3083a113a29ec1c70b15073635f86b30d6e0732257c1c7145612ba29ac4150fc6505a296c32d26510d7e196850b06bd14961149186809301247bc42e78d860b9a0e8c54103a1143e4ea8e590e6e366a285c32d07824ca2282c5c90061140e11990a4897736ac2218dd2895f14fc2c5447b8d860cb42ed4373865a0dca191c32323ea243a238c6a109b1104e052897487c70a640104341a04a01b47db841d0d6612a2185c13720b21dd40b541d1883e057424e8904811b1c0c32d808d19561bdc0e8852685cf0f04285407381420904039842d009d0a5e015832f04c24a1a0c1c6bd1f6d05ee4988e3880af032c0c180cb020200ec0bd919900ae1dc429a42518146208a116c0a3100505ee3b8817a842f1274018417b845a05ec08080cb00762644128417b82f6085a128c1010d921b4441f817b071a00ec065938b0a6a3bc41118f930b0210941a0863b0dc6261435985430a820d34375837e846b459c13f90a0845b032c0c1c0a7020200ec8f78223214105ee08086c903061c348f48101030600ec065822d00af05ec3598056845b14d40c1c0cb020200ec31d9171212235b40c186c10cce143c7bf84ef1ae60b9c24c81ef2315060e8b8830a82cf18ec37181850dd104063b8804480bb060c02e40f588f617f204ec517081e1552035c53f0b3e4c12022c09d01ea103c065804500d6192497d855d129d03d6065809d03f207c4022806b0d9a20fc32487c105f24b9c27a894d060a502c4a782970446258a04ec04501964e3c035c0451faa032c04e8413008a17440a18f8f122a08b41f1907f00d6)) (q (ReplayFast.packedGroup 6 0x127c14a9251188a0a8434b809912a50a56320849f17a2434c85186310946062432f89530a4e0d120cdc41319d9005e32086e3002e1c0c748819b08e20a5405380a506ce16642d1429586260a52282cd571cba07845c842958c821c0c7488017033602941b38471052a4ae486a818b083e25aa14ac0170e063a440cd80a506ce062c622864105320a540188527083e4a0a1b3c58f0d6e221c2a340178c821b8c189801709360224320896b059e341c0528366802f11c424d84970b0a02240158017066a244c438839d10660a5404f856d0a0a1c0c7f04505802e4fc430c89c488e34fd434a8f2327ea16242a2819b014a14120cdcc450c821364238819b0a4d1a5623f877107f1161e95186fa89cb447c2a8417da23e05f221fc7711865109e2c391e485ab0bf423142bb8486150a127c42700c108ee2df8fdd0476093c4d584a7006101762c9805c8377059c15d404583760114008822305aa47bc64e42d5837601140088243105a011459081bb18d22e8404780111e96324c22d8513040f14cc7524045840e32cc0228c9d028618e43718c870a7e4cec3768326840f011464e81bb08c5011648f8207196613a4022420798f2311c64985690d96211c408820714ea07942da882b190d081e64985690d9620fc0dd8c69040e473462c420780da321a0ddccb3040e06ec48a42079966081c62384ed05aa327418680ca85ab32cc0dd92c2840f324c59081e118f20f2c0dd933f040e212464385930f9614fc1e8934d07423c7401d41bb923224743828c93188e315434a83490da2211c42488110f9610fc59081e110b64cdc2dd83d503760b5427280ed25151a56382803b00ae3274217843f0576321a21fc705087e00ec0b38c86887f2a5c64341b394ea10fc36183c7036621cc04680d8887f185c21f41b38c2e06cc21fca7700ae184453741b38d2a0bcc3818617087e1fac53b8a6307423a340d9425396ba110c5a2402783ee029c0d28385061e3d24a054015804e021c00a808904a618f431946e9805e006c12946a181420b2a34dc2232809172631e81d48b472bdc2d145c38a0e035a2cac66b028111a623480388a571c0448a4501830a0a742804463848601821f2c991028508160e1820486cf0a6401842fd8c22286c46540699cee38c44dc846306ce0f949b780691f6a14c4737406987ca118c6e983670de639cc5c182fd1a9214ac1d080691c9d14ae1b386f31ce6118c6e983e517060bf46a48a1d128600bc01686611b221454727853303c23bbc76884bd82d20802231c367143a11fc7374367982e0bf46a4836705ee12f4739436786ce0f945c18c171ba6023c718853f068e3a741f5c2851d3d0d9e17e8d4907ca2e0c7188e6f093e14fc2c78e4f02ee062c0f0836707aa022c78343e587ca14ac0a18e3107d6397c25e8e7308c60e84193452b85fa39bc14e8e31030a14068f3874687d739bc28083eb1ba5140625e8e730dea305c17e8d491c9e145c8a687c70f46074ca2b8e30897b39dc381937b1cdd118e19b82fd1a92305c90a915685fb12f417e846320960a045eb8e6e83370a54165410fa6520a7483b82d3021e21e4358839b273a140443191f1033513be31e829d20ee0b4c087878b0a02187c8f8851e85fb0bf425e84631cee39bc38285c285fb12f423182fd052a0e6c0c28e30845b1924295822d090d0bf625e846305fa034c0bf839907361ac414e867925da39da17ec4bd08c60bf473783838c7a4ca414e86b512950bf625e8463143a1c141c180c305fa39ba25ec3b51ced128e0c5895a88c7118c73b8d511cdd118e60b8463170639cc2518dd30ee2329c25e8e5f1c9e145c71884ef1ced12f630a84631706305c7278e730946374c04785170a6612f4a048ea489e304640ef884c897b128c2998e731c9e374c28b8c1708c62e0c04784bd1e963a9225ecf471cdd128e73b84f11cdd118e7378e311cee0ed419343eb932238c21f2c771194d0d8e26385328663222401c431b95662bc428b8ad885930d240a281290dba0c6c164828925763f1489d815320f50c6e22d833123f61154434802d027e280a164c6dd21c90a1e61f8c9305ee2e6a137cc4314e2079464741c1838209bc7b484631ed509be23284672281070689c8f6508da44ea0bac143027305d449a832d255613a45e7813906e20ebc0e083eb07ce1b84179826f0d9a2114390827506c618b432686871c7909be1ba832d255613a42e48174838305d419692ab03ee19aa0bac32d255613a45e7813906e229cc9c8829f054224c41d7828720c60f9c0ba81c105920c6c316826f06c50c6e164822306e20f9c85f87710d421b3441f87a706360ce4636431b904a12d20e0c3af06e20a1c1f3893120c605d485f832d255613a41ba81c082eb04e41b8832d255613a45398bcf27220a7c498831b0c5a05d43bb84d901e212f218dc6a10c3e12f2143c37109463bcc498837507ca0c6c19692ab09d204e41b89391053e21c439184bd050d0f9618d8139065a4aac2749391053e24c41f288710e4612f413f82c8897b18ec86043e586e23cdc1d7827f04ea00441b083e51171128e13f85931e6e0ebc25180110dd20f9609c8371065a4aac2748a73179e0f92251c32d0b2604e41b892ab09d229cc5e7893106ea38fc14383e582ea12f2143c0af03833a7c5c88c23011e37820bac6b30d5a) (q (ReplayFast.packedGroup 6 0x31c4221856500ba30ac8758129059243121f3c90707ba0fc41f3866a87e3059c64a838702ce32543848c5307ce0fc436a805d0772323c6158c71088604a464b823f21d643121f8c167192a213c64b43e782ce32543a88c9687bb059c30d8c948773059c3068c948707184c64a436b82ce185c64a416781b2325c0b3836b191a032c3618b9b0d920ee464983830d9a002c8f78c3f050e103c111889d10ae31fc00886e10a12486a1dccc9702ce0dac64682ef01950dae06c81671632325c5cd8c7f0376318c0308f4b011e0a0474f41bb885e06ea0b7c6cd107e21143ca8721055e05bc7f3416782ce324c1b580d9192e16fc6b3850302090dae0b38c93191a002c1b580570772318a0b3cb9b122e059c64683dd187e436c1d0832718fd059e48b8c9718fe059c0308c7f030a34421eec17502010f6604585da87471c1481183ed038a19ca1c1c41319290dae64b8a9718fd0d9e2cc896e869f0c3c08383751e6e29cc5e783af0cf60dc483183e7104e03c40d081bf03fe47147db834f002239f21a7c9b70c3908ee11d8542865741a436e908080073c94001431b86ee1602181c6dd1f3105862a881610aa509fe221856f059109566788b5c83db185432541eb8af6387c08f825503be2da40f28d330e0a074c0f681ea84ab15ec3b88c890c3238ec70f856504aa300c13f8db91d82202c71b87a70672088c114847b1c5109fe2bd82551806186471d8ded023e15f413f83030f4e1f0c3d183f11a650c0e2bd87711912300c19c82290c2a38a213fc7711912387c36b8b6902ee0dbc7fd8cdc84ab15ec30c8e3b023e15f42b28255084a13b46f687711c6e142c66e838d09ca473a12ac7711912387c6dc8ec1101620543d387cb04aa34cc1ea82f31c6e3c4419c42558e0a07b605e8e3683d74f5c0a18705076a513c0d1817f12f623dc35786ad089d06ce382830f289d066e1258510827b066c5d9412d82322dc208fc619015b15f42bd80ad023e02640968acb132643b2096caeb0c7a04b42808aca825b482c579411f8afa15ec21280ad26d22b2a08bc0ad0afa15ec04c85930ca62b2a04cc0ad0afa15ec56b8a45023e04b429f80990b262bcc3b8811715d618f49a6920b0c4a2a4410081e108fa3b4208bd33d15c204f408b849f15d5045e52f8a451562189439a9180813304b429f80ad0afa15ec08b81b30c4a02641a386991d4906ce2bd857d0655045e2be80ad0af62bac09680ad0afa15ec08f856515de2b8456b889308fe14c45588223022e1a92096c0ad0afa15ec565411f815a15ec2be83dd15950416294806081eb12cc0f640ad8afa02b430c857b023e2b22056c57d015a2b4c2be80ad0aca18545678105156e1b2c41e87b1108a1c8441f8885110247b41118ad90ee2017486b8a55020e142c1be84130a620bcc53d8aa91512063c343871f12461a2c28d812d0746193c92b40ad8afa159405687710da220fc3d3833900b902b62b286d1044602b42be81b3049e120c9b48ac2815b088c24185650afa06cc056877100ba20fc86b88450e42104c07a8a4d020e0df41799041150503d63b8805d107e435c42487cb125a06e435b8c56815b02b40d986810afa1594365883f1092205c3e5861515c61754111877100ba435c5308413020e2a4c1798303079e0e841c140ad8ee206cc30185650d96211439085c50d0215ec2be805d015a2b8c9ed8a611052104c326870d0d0a499418d40ad8366180c2e2857d0aca199c36081eb015a03d20f5c6c10366171433380f50aca1b2c42388110afa07ac1d089ad0b261a94133805700be0c9c55341eb8afa01749ed86c10366171433380f504aa1594365883d0f620d3c133844b149502b612a86cb108e204441e87b1015a0e841a7826714f902b60f589ad0b2605543528ac3015a2aaa0d9c57d0af615940d98aad06562b1a0d9c6cb108e2044422872121321a94326859315da06cc1e588f9007506ce42388110d4a164c3408ac701ce2a3202ec47114de01741b383d880bb125c53b805d14de181453c83d90366125c53b805d14de18546b6842f14ca191453192d301b23d1c1b5827f05060a04499449788e2125a1ecc3d914de11c62388a7887b30f643088a7487b30f643098a76892f184c537447180ba29dc536860d14e2186c532847114ce036402e8a770e02499202ec0d9082629ac53c805d14ea06cc5338a6d01561864532405d94c61b2424b8a4900ba0bdc533800b17a6215a24bca79093629d428584968937188c53c44978d92040402b8a6700bb29dc53184b3092e47bc06c918d14da21141118a650a2e1c8400891e1213229243268e8d22d24864039805d14d5125e3668a7688e314d45344413827204021fcc513103213121ecc3d908564da453543d994ce29a40308a650a2a4ccc42287210d160bcc1b58a6314f20a04453436b85ee090c52443678d9e29e21a2c44305910ba6196836a852b17042f14099956220145224017802e1dc404c829506ce006419682e9068a16141fc4345a5d60d1432086a309a9026600b92eb07ca1c0c320849f013231145964367a5d61c0c383870b155d0a563b88345002e4bac1f282951f150d1600b92eb0e063a4420f853f085e10941ec843109c20f94320877117960a544388b2c852b4bac38183f91d22127c24b849b18ee3f84270839881334bac3818e910c82) (ReplayFast.packedGroup 6 0x38e0718fdc82bf057c380818513c5015631e829d00a905560d6877102a906b651d870502bf1dc408e4155841e4e0a08ec20f0dc502ae9e880868127174408b81010a7a02ac05e8057023a1544452809302bd02ae02f8101019602ac1228bf8815702ac02f80cb00ae05540d685930ca62f720d6c05f00ae14f40aa811717922f7c2b99219035a0a445f4415f82be32440de90a082bf0a7431e82d3095e2144318415580ae14f4250811d8d6614fc2a084a8815702ac01c8117823a045c29e80570202017c0aa85690ae22efc1a08a8882ab040408b86cb107a1ec408e80570a7a032c02f8155177e32e41a08a8902520d441d083271a51055606581170a7a040402f83b9177a032c080853d077220f408b8057068232dc54380cb0d92040426f853d00ae0d041c6817d053a1ec408e811700be0f6409490b706a20d4c1d082db1e2a0b4c3c881550f76432c2cb83aa823b040408b853d0196017c5dd85011a31045e08b8101019614f41dc84df02be334c02b8cc5019614f402b829b053a18f408e8cdb0de6337a0afc05f1751045e08080cb0a7a0ee402f811717f2086c0af80cb0302045c080853d0772015c1a0823902ce032c0bf84df0a7a2b042b8856110be45b411183168437032c08b81010a7a0ee46f1415f822e0404065853d0772137c02b83e50436057c6f1421b80be2fe20afc29d05360f6424d821b202d045e065810109be015c29e805f022e057c147933f107a1ec41ec829d089d0a3e5ed8341053a2a943b7839a82bf045c08080cb0a7a0ee402b8da10196060408b81010a7a0ee402b805f267e21245ee87cb0472318408d8dba822f0404065853d0772137c02b86c902be4cfc42487cb022e0a6c31e8341053a04741c6817d051e114c311811b0089114e8e78acc822f057c08080cb0a7a0ee402b805f089e045c1488c04889f43841f2ca9b085a1adc812884087b30e741ec86b71535045e99f8847102215a49cc8c010a2e1a947609345022e074c3c78a5287b30e6c1ce83a1066648bc24d43b989be0eca0afc05f02be1b34a0e840f26d22faa0afc0cb0202137c02b853d0c7a0a74280829b023a37ac3798dee823b145c3668857108e0bcc40886a1093615dc9a2411b8a7a032c52d829d0c7a041c85081b905560bcc07980a1066a1c7c0cd83a12491017e02f811b27b61dc40b3800b081e057a02fc11d00bd0ece4c98b11030a0ee4270839c823b04749ed811b054a24ac0a18c8b066314fc58881851ffe1574270424587ca4da208dd3db0235085e342919d0b65028e31d84d509ba028c10b411b86620914368883f108a1c843ca83b10ee21b24005840f01b2046c61e83b318c2015c36182ef1fe60fc414691e1113a4cc428483d887671b4442487cb107e1dc436491cd00724094148847122f60fc2122c771066215dc02e8573048a00e21d8c77127b6104c06c43318ee24f6c0b3415f991614fc9be85650da2211c06c8811220505461d8803507d904ee0a286170c32160430c8145089e18447b383b326922f3c385815f241221f49758331012604ec0a843318c321f4c2298330889f3d9c1d9934901fa057c0ff43198632113a334d319113d021e0438089018e0324627465f96a234540f08dc48ca3029c09882f881ff03fc29986490261190624290348c5f390c56e8b1f16ed0a6e017863d0b9a0a6c317400d801a16ea10bc089042d18be3178f7b0c65170e56a8abc838b07142e145998b321532312c0c12511176e04784f08b8315d42e04545870e15122e0c51d18b915b632687e48aaf186c01c44cf899e14ca235c6131be1119e45a896708d6119c8b7454b8d5e152a2a3c77118e9151638486df0d5e1532293c46d130d146e14080108a2315949b78eba876f1b0c7fd83c11fe63c7c0e583b70df1140e0e1927489df431c1ad82e2809b01341c044c5876a340489386f9018221d40ff44bf830221e493285230c7623d4428862e803f1b2430d83790c26007a24dc11f11610e363b8838c892f1d7c41644838446041223ec11f0b0111ee1bc861b04c90f9629f9163267606141f283fd220e479c88a43e5a6be0f9211dc9a304750ab609c82ac86e717341b9444f8aea4932131c23304c50fc60228cb087bb19a47b143b9810e35ca1c1c63d1135038e2e280e285b3274416c4199823206621b5c2230b3508362bf936e82cf0834646836b06be32540b3810086d70d7c4838387117a325a087c10f09dd059e06c835f1262059a1afc0d903ae323c0b3844b192d0b2659f852c83af325c0eb8c930de6059a046ccab1ede02320ebc1d718a6059c1068c8d0592318c06c8167120e11fc63f42c98a2a1054a0b8557103a205c32687f5105e0364345863d053a0bcc31891670926022c25f420d8592318c106838285930bf40b341d783ae1854646420d82ce12cc23141d782ce186c64a8c3f054a240400586cd23de103c42288471092088c390875b0f9619441648011204a31c406c805d1d1a142c14e810718560e340be82f302521a1c42b81d7216e193c481820c85930df406c42878e021aec1af416782ce0f746294167850e325c0b3803719290a1e22d836b07ce0a1c1dc8c8f02ce325402e82c9192e1aec380884f18e208fc221856f050a467a164cc9708b6059c64a890705920de430982648593059c64a870108b60ee435d823f191e))))) (q (q (q (ReplayFast.packedGroup 6 0x47c81d400998d62c8c0478ba2800f134c0d44001800e4f840598771001200043ca804700f601fc4609331123a2304003805f00b100260008767023a011c1e5877106be19a428088fe80031e9c79280790002057c003879500f601fc030800880f300040af80070fde1e54040807b00fe103c43f806100f21a7426188c680f31fbc040807b09862672000c7a71e4a04740af800108623d1c218879500f601fc004d369139a1a74468400180f2075408e863b000200bc01685410046057424e85cb083e103421a84d50bf611e42d6400182be1e5408e8079136e000435986bd05420dcc08e8047000e01ec03f805711ae4cc45058043142d000600389b700f207540af8767023a1b242a68551084a0004150803101ae1334004807d10d605942c0407d80f204741508031099a002414f863b0726060408492650122048408a807d0d5a49ea03ec0c3023a1ae431686e50abe19f2004c04700fa020488588210726060405b800881af01e408e82a100620a7c0038551084a0e242a681d500fa020403d80f7203a3fc4315849908ea06040c381090d72035c80d92651fc61b9c810855b037e015c4d841bfa202270207bc079023a0a840188047000e15340ea83cb0d9203dc4358d6f02ca18ac1ac838c81ef01e408e82a100621544212854d0ece060407b8121808e001c02b88ab263227aa07bc0070d920c6a000c0470aa201e40ea811d079601ec03f81ef200e1ecc0008181097e0dfc1ab81208003047403d808100fe403424c80470a9a154403c81d508ea26dc21283890b4e1ecc80380010a4600c40c68221039206fc13890091fee0f34802400180fe01ec3d988b91fbe44dc80780470796061c0008ff7040603dc3388038800301fc03d90070002156c2d29012800301ec03f800105123c3a0f7c08100fe133477041d58d6e35b474084e082bf011c42487cb0f4e047403c829d02be21e4792844482bf04743d38047000e0f2c0af850102f33c94008415f808e21243e5811d288a088c0dc86b70d6a0e0c2a8411d800e011c1e5803b13de0474368883f0ece4c644e982a7116504762888006808f001c3668047023a057c0bc8771041e4d1a0ded265002105e60038a0b0826288a0afc771107e1e9c3088007123a0dac19c411d808e001c08e810102be05e438282a50cee1b8a0bcc0070202285c3b8892902f220fc3d3800709060ce20d6cf250a8505e62df8a2c82bf001c080883f0f2a01ec03f815f140e23641b582b282bf057c41f87ef02f2231c99288d482f3499438288e682bf05e43b8815e82f3001c080883f0f2a01ec03f82b3044605e40d6879500fe01ec1598223000e04043f78061133a4c944f541ad907e1e5403f807b0566088c00381010f4e01e40d6833b132222ac08c888b067a0f0a0d6c0ff000d05e600380ff1399057e0038101107e1e5403d807f12160ca44228721000e018412788f111fe13f432686850a3a0f9a08ec11d008d0556121834e823b01e409c84e91459011e10d80471186001c03d807f27b62574059883f0f2a0acc111896501ff16fc082404792ca011c285897081671b3400340478436001c01d807b00fe011c461860712ba16fc9a8879709060aca023c007007601e4023895d0dea11dc11d8954808f001c01d80cb0a022552003c047051e278c00380b3051e011a003c337041e011c0ea8007008e27f403d84f1041a225a003c007117e011c3808337023902ce3b8892880b31844485404782aa25b40238a31000e22ec03d807f01662384998879b0eda0162059ca2713b6011c5188079010201ec059876b0fe611fc4d2931f13ed02ce0aa896d000e22ec02cd31913ed011e4ed8007117605544b689f72632005c0238a0f0c7e289c4d2876b0fe61e6400388bb010201ec03f823b0b7e2384159888d1e7d011e00388bb02aa25b44fb9319002e26943b587f3010201ec26184150c32263a003c00713b6001c0238945152e28ea023c007008e23840038a27000e055428089da808f001c4ed82a502860554003834900f201f4040807f030a3b1c7618ec5094a03341c681ef0345001e0aa8771000e08e44f14009a35244ac1e69192800f1dc411c80070286264400489fd11ce020403d807f041e4dcc51a93310f361fd40d640098ee2083c371870112e1001e14d815f057e14ac004804709fe001a023c52b207e00247c7807d00f601fc05f80d302fe3fbc14e84b107fa2264328400782be069c15f852b122a057c0c780b3000e01ec03f80470726502c80983c905b6401c87481790db63fdc7ef841b2021011e1f1818102be0a6c15f852b207e002417e8f8f008e030406a80cd05b212aca0581bd04ba0b9432890770851011e0c0815f05360afc29580091f1e01e403d822d01fe0be42438251008e253c85083a724220e2c02c8d7c81ff01e40c0822d0a5640fc0048915098e03fca059167072a42a4369878880133e3c03c84d9001228b216dc07b00fe0dec80342bf8536057c040807b00fe0afc8068d6f072605fc3c089e2857f0a6c0af82bf213a0a6c4f142bf80f212b48b3829d0f6605fc4e5429ba6ba057e0af828f8ee208e6380811c836b4d5414e833507360f140cd415f9376278c0af80a713fa06d451a80a70472145c4d4423980fa01fc88282bf0dc61b6488641b5836a357439f421b8ee223b20d6d31f1351) (ReplayFast.packedGroup 6 0x11b491a815722fd018e03182f717d62ea41a28bfc80c7018c8cf885508ca45f205bc37905121b741c3814500ae007c38086bb0016116c3068277050a161c4098121003e051430687010d76002c22d85871026379c6668d19280a08ac11380b7019e2aec7a085270bce117c2aa40cf829e052c19d87ab0f4e201c3e185d307a2103c1a58466816f00044368f451f8a3e2405b8123024e110421e8259019d04862b78f451f8a02b6094844319ad015e2e889d700ae15fc23d801f00ae15fc5648deb1c3a002c22d8cdb21d604a405686991ab6448208dcd5b1d7902b63b88c871c3a0dbc2958b6680af007c427838b003e213c1bc8e1d00162b242ba801f109e336c3068e2f068a37aa005c01f0016015c5ad85571c7501ce474912680af2d6c02b80730202389c367811a80e7275c2744057905a02b403980390c32389c02b850b024101ce03980ad80721854056411b80c2088c3b88074815b1dc430c80a3990e30049ed8e2680e700e40398771014600ec1808c871c4e34c441d811a8147142c30c8e3480e701cc03082230ee200ec1808075a4e6321a039c06104461dc428583b70a221c0c42f8c86801720b400f8075014602b40058e1700e636c47128537055101ce7128a5b06f9002e01c80ad022e142c08b812107be002c2078ff305320f0483f807312e904867f98299078241fc324800b081e25d46b68b3c823b142c70d410f8d62454438d86c1076a1c1433c86fd10e2448a07ac3b50e0a265489340a380ea007c2ab80a31c6e27743408079876a01e4225810e8147007c2ab8d7b00ea02b40518d3301ea088c30a8e29053a041c179811d103e205c3e5882f03721a1c35a856c823b174c20781eb0aa503d619c861527ca38a2051c5571c6d01d600f855700ea35ec30a80a281cb17fc15740a38aae300c0568f551c5101d600f80e5015a01d401c80a31fe618549ed86811a56385c17b883b0f4643f40f08ac316c60ddc06683231dc5028e9ed86151a56335404ac00105ee4f6c4e492730e3e41d436690ff10ae089417083a5107e212427387950f961e8c0e980eb0e821e4c14993310116065c0d48b6280eb2f3403a861517f501d600f80e5177a0474049800107820cb43618bcd0d9a211c40888450e420bd417d80ad24e6089c115822317f2183c5fe800b081e2ffc1b980f507320604051864f0d060f340ed81e5012a294c03a83771f49028e84c868517ba142405140f580022fe4366884710222114404883f0f4e23340568afd01ea07844a486830fa20fcc2f4411d90760f541e78001035e233487f885705c2139c07587410f7a0eb41a4809281cb007c05685570072185407240f782ea0c32072c01f01ca38a44e784e9003e03dc08e89791585047666a801f0e0a1b3441e87b10ffa37942b88129088e48ba07bc6af0cb103962d4810101af3d5460140ad8aae1dc46448c5101ae02b45cc861507623202056c7710cf6185405640d78ee2155c6448c51187a035c17b8b990c2a320404987710a16036206bc77101b21dc42ab8c8918a2215c30a8c8100be2e6406b8c610a16015a06bc7710a2e059a056c1011901007e0408e3f003e186c6be4081810202b4715801f0c2a35f2056c171015a38ac7108def267e20fc3d381ad1c7102b67109273003e35f436480d71a6a1b3442487cb04460394179831321fa1c3405680bd115d03960838e3881af05ec08040b786063e82059c51d2305007e00f80b31c7e0e2c06b85788167039471e80b7180a02cc3048e32816f039471e877119164f6c7e840b3800202dc1a487711916035c3688845101220fc3d3801f13be03dc5b5894905aa37bc71584431efa02cc2f682df082e1044105928081ef039471e8313003e02dc1bb80d70da220fc40b86111c5602cca0b840f1b7607d43e0938f05f2502c27a886502c1039671c8001003e02dc1bb83490ee2322c06b86d1108a1c8441f87a7102e277c07285e504ce3b74105825f0f06181471590d7016630c49398c05081e105c20a8711044636ec4a483f516d503963b88c8b01ae1b44422872101ca34d44f280f7180a4f6c8f08e2b0a2a18e411e8dba81ef0b5434086c908b6187205bc77119161b2405b927306d638aa072c0d701ca03dc11181010b3638aa07bc77110be322a072c1391c71007e3b88c8b01ae2b3400f8e3f01ca03dc69a801f1c7e1dc464580d7023a088c2cd8e2b27b61b44602883f061e253c8e68dba823b007c71f87711916035c42f40f7803e38fc3b88acd1916035c71080e510ce035c2cd8e2b27b61b44602883f109247343e58dbb130243f2072d30b16d5007e00f8e211bde1dc45668c8b08b627941c3813b1c7a147471c866b19be04a41b78b6b0ab205f429990c6803f46243b88c8b13ca039400f8e210a3a34d456681e50d0237bc22d8cdf02520dbc5b5817d01ee245436d90c706b6423207bce210a3a1a0422d85331d7903963408771191637bc56680d713ca388400f8cdf01ca04a41b78b6b122a05f436c90c881cb388471e851d01ae116c07240d79c42159c6f740b39c4237bc2b380b319be035c2bf837b1de1035e0058e3e81670d2405980b7812638fa059c57f07163bc2040c771191501fe160862905fe4a9203ec59f108501ee14e84a326a901e61da870506ca0a74353907701360e6c0e5824a80b32b2c23e936e808f)) (q (ReplayFast.packedGroup 6 0xc441208121095e02240da4121853a18f409682cd0482459c1888085024104b6041809b014206d4090c18102fe066a038c1a1009e01c43b2410f8a3a085a07ec073007503d600789ec80fb1ab4358807c81e3003c3ea40e78016300c6998b690a3a082203ed3290de220a2007c00f12f20ed483f800f00fa1ac490986210372351c2cf933c80fb0ed400781fb03ee23a401e870500fa1ac48a892130e3606340158a15054501f61da907f0e0a414c37c8c9b0389003e0a6807300fa003c1da870520a621d437c407d876a0534382807d01ce1a3437c40e78d5e3a6c2a6407d91d207fc07e80f1076a1c1401a9209252e00f40a6807300b241fc3b8807d0b061b8c07384cb0b1e071c2cc818b0b0203d435886c322a207b414c8661085a043c6d5812118d5043e03986c31fca33e40948e0c81eb1be450480f50c06192a07ac2630cc2006c16383950bdd01f61da8705021e265201ec03d00f31b043828667092900f603e838700e60e1403c83d70e0a00f475a81f104961be4007c00f133207ac2c0409d81ae38a203cc03d00fa0e1447481fe807b01f41c2837125760e1c039805907c21c143b881f901e203f420c803d18f60fc40b38c3518d6145c0948feb017a002201ec07d07c203f420c81f9070a0dc495d838700e6016475a81d300f200f407a809d0243332c6e2836f16a1027603980590ee2027403980590ad601cc38286e30c72039c2c985b51016048440b8ced027a1752090c12906de2e3428b8ebc81eb2d7412a8120807b01f406183d70e0a26548fe86b1007a1b8a04ec09d16e23c24606409d825a059a03ec70500fa02741da88e912e6003c1de409d80e601f405b80f500b204ec0dd861c80fb1d4407a81870c3201cc0fd81f3037a01f4326866d0cde092c3c680891466269c50889f9013a12d203ec0f5030e116c38283b507d21bf483f830900fa002a0dfc5e71db906f630c87050a720ed46a641878e0a187432d86371eba0ed46a6836881eb01cc30881390c26185403480f513e214cc28780510caa470c8ef84031dba179c8db40f58c2601cc30a86110b0214cc2878173238101ce0c3807301ea06ee22d800a82a308bc45389730faa0c2435888e91f1a454207ac1510d8201cc0dd828501e906ee50281518d9218740a88371020201cc6a88e2482a31b24332861c80e71c141da8073037a050c0a886a70dfa0bac993801125d6039a0a8c073037a08bc0a181bb030e0ed41cf86c90e0a167c2c281b911ee0fb40a8878d0eee1b8c2cc8581037e186432541bf884a135a0dec073076a160c0c387050ee206f437c92650d62003c00891510422162a0dec1bb00e60ed41cf81870e0a1dc433688f70496408c0df86ef150206f20dfc3b5073e19b40dd88f70e0a092c81188a70b064d3428d41bb8b42062479041b9870a06e447487d480e70ed438280730df21ac4007839709da0af40084073876a0e7c039865b00f101ce1da8705061e28540dd80730e0a32b407386ef098906ee0c383b50e0a28541cf84e902020c3c67f83a30b2618ba0dcc38511ee229a0c3c187241506b636083fa830f19142ef806082f73a5c25e8e9e82cb26bc0cf87e904060d741df83988007000c0b28dfb030e05ec231806882f705940bd41878006059417e8dfa82cb05940018e090a1638120bec37904c905960018e09012601a438080bd1c09000e2a38e0902fa381c0b28dfb17e2000c68f93db1fda01a20bec61702ca37ec5f880690ee24f6c63a416597e2184c0b2417b8c2637ea001c00302f63822001c06902fa37ec2a3923f000505f6034805f17e2024c33d8e0882f726d44be4171870e04ea0b5ca5b0b35059670480690ee231d49ed8dfb1bce49cc1118061037638120b0c4230529057e2a092c082bb32bc2608e6482af099c7ac88fc8297142c5dd40eb835e139c07583ad007f1ef40a54001800200fa0a7c0010e1d052e000874082670004099412780024912091d2b502d60162090c0590232063c3d2884c819f2fd47088df7019e2d740f087a30f861f1c3d38721067208a424b8e00819f2fd470881211c021dc463d82291bda061406741219c2a050c1e589bd1bda2c44007853f0a321222067c2f725aa3f3c07240b38c2e015a056c6131585018e02b86131c4d015e00f80370016018c02b8ab5158202cc55385350c1a2b1202bc0cf00c6015c00f812114a602b47f68a86824300dc00f40cf80c6007c3b8803700b9018e03180ad829a007a031c063015a015a059c5b9003d02b600f8771187a002c38081670aea02cc17b8b9918de47a400f877102ce002c6308535190a112c6414063803e0514005805708b6018c0678121024e43ac3068813024602b468c8cb71f7e34b2091cde319a63efc70c40ad80ae002c22d801f00c6213c2b280cf0242049c0a290eb0c1a204c28e81e5016613bc17b814b015a048c5f5414ba36e0d6c8944127828a002c2e8845b04c9048600f81450016116c05d80c912ae271c102853b03ca3ab2067c063003e02de35d897280c70e1c1bc80b70dba002c090801f028a1c0435d858700ae116c30682851026033c0318123024e334c1a28e18824f051422d851d03ca049c2218cd7025243bc1ad9092824f474c1ad913a8247007c380800b1bc60c648f48da0824315bc2ba8de2819f346465b827f1a59018e0a2845b00c6) (ReplayFast.packedGroup 6 0x15c01f801f0de64f6c4698ba917fe2f741e386c30119015e00f803f000a00841a48291007500fe002805705aa018c010803f1a5e0014005803700ae00fc36688490f9620fc712927304460c7c8e68db480af00fc0318f9b00ae00fc0328005004200ec36688490f9620fc3ca8d2f17fe41bc157832d272d01961b5800480c700fc68b40579c6a00fe002877100ae00fc051803f13ae00dc097803f00ae389c0498004807f001402b8771003e00fc06b8121006d00fe002803f27b6002c01b801f00c6008409088d301261b3419683730d863fec41f91cb0302473421a8bdd086201c48c5403f80ae007c3b88c81004234ac002803702422fec04a803f19a9018e111800524e6088c00280570ee21b3442293e71901015e3b88021000a015c61e8a5b0b36001202bc00505aa1dc42cd822300ae05bc9398b9880af00142cd822300e900860de8005800a00dc71b81211c7d00163b88c89013a001401b86f51c6d0016002801f01ea300c3088e3b1a660bdc0028db90016145422d8e1f0a660e3c1428ee6800b007c01b80051806048471b40058016007c01b91991c76015c70f851d0e0a34cc3b88c8913ba0bdc0028e290ebe451c8be882f0742074c3ca802080af245401bc0570c2e00da02bc0370c22015c71b80571c5200dc0318c030c46007a031c0570ee23d546444057817200dc0bf8611006d011631c823c806f00dc02280cf00ae011201bc045006e1dc4032403780fe011400f800b00ae018c0c380370159019602b81b4808b011405c8065007638da022c0b90ee201fc03280e719b638ec08e804481cf02e43b880e7187a34cc65b811d82d6011a073c00b01ce334c08e8cdc826b14742b9883481cf002c05c813501ce011c7148e1f03c214748be82f305ee300c34d8106826b1dc46448167023b1b340f0851d09a1039e005816b1c3e039c28e82bb0f8e453460140e79c3e078415d87a3180501fe03280b916622c9c5b08b6700fe2da401d804726a220c415d8afd0ebe002a03fc0570239019600f806500fe018c71d407f80ca01fc70f80b3019f184c70b407f80ca01fc00583c101721dc409a81e1035a322471b852d01ce159c06741ad8016147436183c1065a02cc10989a10b2616dc40a87cb0f4606b47fd839705d20a1c2fc8366835b184c5fd413596d202cc08ec61316c5043e326868880ff02e469980b30c2634aa032c0b9003e01942858e35021e01fc697410f803e0474032407f8a22002c3668847102214742dd81e116c9019600f800b07821b34423881101721dc40878d311c3a2d9c051857303c216ac2da85bb1c6a36dc2c9850900ca23e490f8ff30cda01fa087c00b0d9a211c40880b9021e2ef45fc8cf715f9043e00586c30d9a211c40888450e4200fc6948573021d00fe00586cd10921f2c4228721069247847f387a320de1d7c273852105c206bc1d689c3007d035e5cc805f190102e606b80b90cf6007a06bc0b901ee007a05cc00b003e06f40d681351c521dc464480d70e0a06f40d681351c5247a46f68db91c3e14d403480b91c6d04d60de81ad026a36e4322920b003d04d60de81ad026a300c5b48771191212cc0478e1f09e201641c280f1003d04d609a801e837b01cc00f41b58c2632020d6c1ad0ea2007a0d6c1ad003e43ac05980ad016606d40ddc61319a906d600f80b30d76186c01c8709025218341c386131c4608fc66441ad8c3600e43b88c6f1bc62d5455a818702e237aa0bfc01f009f1dc4381804f07820bfc99586c3145e198c0ad80110b4a41f4540415b87820bfc517932b0cc6005c2d2404f808e013c00880cb002e3352027c223008e032c3b892731859011e1a480cb008e056c0088a5b009d056e3b883490196011c68e8b3312be00ec62089f3151645c41e18d2a8103173401582a1066604b47dd8f0c809f1dc462040478102056c8cc8349009e056c36485e50c3a109481d804722e2123c1c684e521bd056e040815b02fe0d24311803a82ff004411183490ee2013c065927318ca011463981d710c20f4a0adc01104460d243b8815b02fe004411187710692032c3669273107e2e7463280450f2a0bdc3bc415b802202043b886e91e96088c02785e50692032c01d86370e06196c30c82810c1600e41f792f924e60a0c58d8b9d18ca023c17340818692032c040801104461dc49398ca081031dc49f0834901963284040803b0f4e0ce411182b6810302041a480cb0076305400b863b1cd20bdc366885721fe20fc284864d0f2a020424f863102b6136209ec771194101be74f827b1d39013e1a480cb00761b3441f87a7027a49cc1118011009e28045ba93df008e0f0c711404f869200ec9398223002206d41b686670d8218ec96f85c503aa0d3415086b90d7a1524307863b1efe00e490181ad04f209dc13a804f00de064a0dac349007649cc11180110c764b7c06586cd107e1e9c5be93df008e0f0c715413d86921dc40658ca11636326401d81671e9e04f2076c0ed03c616ea07cc0f90915028607c84fb0d25026e07d82028117026c050852d065a2cfc9aa916d0302148a010c1a90346515c045818126620ad41468223004210820cdc529031b10bc124823712e9061e9ef83210b8105fe0659273163504f60f08065a66e01947cb413ba4e60362096c333240103f607e8121853a18f409682cd22ce))) (q (q (ReplayFast.packedGroup 6 0xfc06586c90c3a4b443ed8201038100c604a89b70d92187404a80a70862152409a8e85083e228c00e80b90d920c4c95c858106ee00c40b1813504f20d8414c839310d500c61bb801d007e0a2c130830b0061029e0538bd7136e02b404a89b2815b04d40538649007e1b24304831d0e19029e00e80b9012a029c901873925a213dc29d40a78aa6029c00e80b90c92154409a82670d8a025435986b70bfa182429784fb0a75029e4db8135012a00e432486c90b5a187496885530b020ddc0c9827902c605b2039c649014e253c17c8773062604c201dc6c31941007e2538004803b007401d8021152e001200ec073007e007400f803b01ae0082039c0050076008454b804f00db032c73240638ee2088c09d403b800a00fc03184df016614fc3a9803a80c7050c01f84df0766001201fc03f00c60b540ba86150041018e01f877100c600844fa837102aa04e41d793911e6e0ab40f4859b06c208dc09b88b90f724da2031c615007f00fc5e7816e807f05741878063007e0ebc0f3810c807f057403182a500e6032c1e58021026a246c10e86cb108a211c390881115c6284c7248dcf007e39a2031c073019605ac036821d00c604f2036c02100e61b2403680ac82d701cc06581391cc90576039877102d604e40ae416b819605ac0398e2b026a00443b8807300422a0436489e882d701cc0a1816b1d220cc20b7c619004103ae1a486cd108a212439087cb1fce47843d1906f05c203aa0b5c0cb1c5505a618a8305118a06241cd41518d7245b47ee840902973f7414e84ea826b0254010412f8a160082093c53f000904769ec8004822b171c08a411ba5a2187208bd2e712e9040624f800481ff21e44b540fd8b120012076c2310009035e54b833081971b34a0e840f00e902e63b98010813b032c0238cba807b39ac7008005013a0164723856b01721dc464f8b7b023200f46a1869f0a7e0cec1908438813b02e404e8e62819f15942be85ab0071027601e8cd916f6391c04e8dcd019e399c381865b0c6e38043118c130d56023c5ad856702f63a9a067c03d19b2391c04e8dcd0d02035c01c8533019e039e28b8ed11dde05a478040d780da001204ece47000a025401c809d019f159c700409d812a00e405c8b7b007a350c50880171cce147422682f7182611fc731403d819e027401e838501e1033e276800f036500f602c8dcd0e0a1dc464f83b5001e0fb4179830f1826033c01e8b7a819f4f7c04787ab033a1e640bb82b1051a0ed41cd40b99cd600f601e8e628167061414e850107361f9c41c88c4813b1c1493287710e0a245450880f7013a2b841c281b900d701ac0a840658ee2327a01ec0650e0a499401e94570009024e1d09088811717c42fb86b880c32d647aa8afa80bf0184691861700bd01863b88c3b00c234740498bbb21ae20bc114808b1a163d44690840f1a4e06ac00240938172017a045c0611a3a017c3b88c3b011600e41dd80b91775022e30d805e80c3184c02fcd250ee230ec03086cd107e1e9c0bc8d2500be0084366883f0ee230ec0458d1d21ae02cc693408b92a2191411e40619a4e0184045883f00be1dc461d8d2512a200840498d1d21ae02ce0a58d20812706342cd4061811620fc02f8d2512a2342c0108d270126347403092b307823484124837e8127205c02f873081171b34692405f9a4a4f84692805f150a02540458d1d0ee230ec86b8bbb06823482045cd2500be2e7c542405f8116017c68e408b8ee205ac61d405f816605144a8805f01262eec690863d053a022c1d382ca807f1a9484c904109e60b5c01f40b99a4e172469040b3965e346c2bb8771261630ea056ce3f022e38aa051c04714f9027664f8ced1c8e38041b78b7a812b109403ad369000901c606c8e791836214c6a740278c7a27d4296829d05921d7454a40198032006c2e74021804201d42f08095004e0084038853300ea00e4140828300fe064a04ac021085e3ae43bd819a80ff17d444a4075804203fc038c021009f1dc40b580d8804f1844010c0930042009c0388cba804f01d40138021007600e4670807f175a02346758703144a013a046c57306a901fe67085730d9603f442487cb108e20446708573165624bc0f0813519d501d60108071808e0196122800480af3ecc1c04027804233bc50c804700760cc40024021820201cc715897700424da402b8027030a445202bc07302024f641e18e64804f14fc00883ef0aa10086010802700ae0f7a031cb7d26162b8a02bc0730202392432480390ae601cc080802110be088c4138005195a14fc9b48e69192216743da4027804204041878057004e253c74a886680af00e40c786c900e604041e58e491426373c2b986cb00ae05142d784011cd1015e2c0936f1c5500fe3528ec101da06c4093402192ee04040398ca08017268c23f823a800b002c059800480170084005845b000a007c38086bb0c260e2c3068de5047e0d0c71140378aea00e2010c005016600fc0dd8005016600847128057000a007c059803f0016116c38086bb006e161c6f281291c2e499451285330235015e00280b3015900fe01080051c561c041db40218c26001601f801f0c22015c0028cd505de3892002c005007e007c37987710042018c5de93db1879018e002803f003e1bcc308877101ae002c00286cd107e205ca0b88490f96) (ReplayFast.packedGroup 6 0x60e95e87788303032c08c80a282ff1dc42078f5302cd051e8638147225905ee1b7838500b105e6215885882eb049c2a6400f801e3b9c1688e9c820b19b40aa81051e7500e6237803882df10ec01c416d88c200e20b5c465007105a628e803882c315bc01c415f888600e20a5c567007100162c680048277163c002412f8b220012082c59f000903ce0c5800481df061400240df88d603ba022c9a3008902ce2e581d0815f004450440a1891a0282055c42302bd026e31e80aa80fb4aac224400b801a041400e801107e2001423f800a802b145c065400f80222a7c3b8800f001202340f080af013644fc7fe400b8016428431e82ab0166041c07981168017002c340863d010e02cc06f400b80161dc403e812f002a3f740a584a70ac504be14e86b50b964aac09740df827618f43408087053a20a47ee84a701be147c92380970c3e13842f984ea827718f43408087053a1ad42e5812f873a062c4b540df8c7a021c14e916d02d235a203bc0cb015a04f402d833b00221e9c8bb80a8808708a4a01805b0f8a00443d180a8807f1dc400e40178126078403b40118e0641f400887031095004600280170086037c008803f16b5004630b86110021037e3b88617019500fe3b8804302ce001400b86f3007e185c00440438c22185c3798161000a005c30c8039007a05ac30487030d02003431b865b00862a64355845702da0a04142812f1dfe3b9476b8edf1d420b7c114813b01be14d403d412f888604bc077813b007d05b677581bf1de905ae304861700d1058617786170019057689486dd2275056e10c82ec808718248ef870300861ab42e682ec82ab129400241179e5a14c2052c081014a133408b411b82aa190c795811b0c4600320abc5130071046e3b883a1001a32b4111811b003a01ac3d485010261055614e800c80cb194c00240118022019201ec0110079002600880088247004409140598022016209ec0110cbd04ee0088254826f00442e141358022094a098c0110a0901a60088068825f004425d412b8022143a08dc0111c7d04360088450820b004449240ef802237da075c0111a7503660088d5281af004466540cf80222f9a065c01118d502e60088daa815b004468a40a980223772053c0111b89028e0088b50813b00445b8409980222e32049c011161102360088c488107004460f407b8022303203bc011178d01c60088c2280df0044471406d80223962035c0111aad018e0088e7e80b700446f0404f80223852025c0111cb9011e0088b36807700445c8403180222fd200cc0111745003e0088b22801b004473e8011001a353c3b880d9001e2e245148e5500320c347068cf906de01641c281b900d603c200cc0110ee203640078b891caa00346a787050cf6383467c836f00b20ed450a400d80620cb41e0839902ae0044006803100760f04196839705320e643618a29008e00140c5849100321982023c04b0c3a00ee00280110096003401883c1065a0e5c51482990bd639e4023861520290036008804b001e2e2472a81e107961dc406c8e3700e2046401d800c809700440078b891caa00c43798c1b0c2200f40ad8dd90c32023c01c803f882a0fe2018c0110ee2036467c800f171239540188e0d06de01643798e79007e0014023c0110c8e38340078b891caa07843fb80390a3a159c226805b05e60e841218161059e4da40258942807f0044018877101b23834379800f17120dbc71b800d802200f473c8b8903c24dbc9b485650132103c01c851d001900c6008877101b2306c018803b8022306c0078b8903c21dc406c83cb0c2238dc73c80710f4604643e480a926de016440880cf1bb100c6008803d04523d0c71b87ab100e1cd42eb400f800a003c3828244801f050c3718915030a091400784b9034900860088e7c803b32d4008c01d006200440108017000900c6010816f00761844010c021006216fc08280050bc24da2018c04f004300c401f80cb000a018c0108d3f0062018c06580471cc1008601880cb000a018c0108c1080c74f6404a83c2808f00c409a80950072032c04689e701d500c600e8011006200ee366883f0f4e088c01087710196001419c803b150100c600e801100423d2c01f80cb008e02745958ceb175a331c17b808f00dd00860108619019600740188011048600fc023806313ea24e2031c063053a008401f80310d9200740088243008e090411980cb017a060c330870d043a00b47f988f5013a028c0498b2a80c70074018806300210086018801d0022088c3b88021025e04ea010c01d006200441208233004227d435e832d048601b42e3843700e901b601089f5065a00740188011048208cc121803f00ee05fc03d806c80ef00740188011048626ca036c01d00620044121806c80630254018824300ee00e4065850d003a00fc36485810fb60804140912e80ef01dc0188135000a35b442e896a80ef04d41bb80310486088c366883f0f4e007401f87710196021404188ad121a0cfc8588190806347a409a8e85014e10c420f88a300621b1413380770a9207f4056837701dd02b604a80770d92160203bc1351d0a029c218803104ce04ac2a64031814e10c400e80b91d0a26dc09a8095006202b403b837716760cbc2888ef0815b025432481350b5a00e436480ad06ee046c44440ad812a192400e85ad0072)) (q (ReplayFast.packedGroup 6 0xf6c13a8b391dba00040db82dd069605bc0994021800a1c24041845c803f00142a285490e1215ec0d3821f010d006e00285450af63cf400d90c302da11a486290c70c1a19fa00dcf3d003300142a2857b0c1a0ffc04b9035002f4b44267400d8c1a0012004c617000b006c002800d05fa002402d400d803200142598009004d001600680190036005c00280ac802f003400c84b3001201aa006c01f001a002400b800d017600240318009003201c4098917e801b006c002c645085e0014006401f8c22006e00d86190041006e00c801b003e049c01380bb00b6006400f803d009e012c09880291f8e052c0ab880d0b75008600f8019004e02ec00f8071003600b4017401d804600e200dc7710176006400f8027003a0254027804b005204c40a594030042203415c801a805f007c00c806a803b007c00e402d8ee2007c01d801f00b6018c014801d05ee00c2014c01f00e200f4114803e80474dac3ef401f8012003431d801f02023dfa00fc009012a004430e4019801a007c03c8018803f006401180bb0052007c04a86492122008432480950b8a0a748b68fdd00fa21e49ce84e1014a14ec7eb401f8052008405d8531013600642e28fdd04b6049c00f8fb309c217ba014c019005a00341ee8028805b00b401e80bb004600643b8801d00b601c40c4803b0452023c3078113126d00b630280188047182400cc00d0ee2006430a80950012008c00e803d0d360152011c0950012007401e8f5500e1006600c8639004500669a380188053049c08085a30035006600c80450c39006e0808014803300249a3812b0a66006422a801b070a01a4027815f236d006e2c081730a6604ac78040198b96007c00c801b0afa02cc0048029015600b4316802f268e425a017c65d0c3900b600c801b0afa007c2e580290156008a014c89508ae0614011c6370c39006e09c80230012150400f801b005a00a401786c7086a04ec00a83950b46141c31a401982ea160420e8074802f062402d4015824e03f2007c1690015001608085bf0bc6032426d80050091002e0af8038801303d405d800b00221dc400b801907e202340048167002a0bdc0074017808602ec006800b00b2005c075809d00f60bdc0478031045200f405883eb019900c60c18338802f002c02c80430176004428b80170126011c0188f55007900c617b800d0062088c19c80e50f560a34390810f00a100c60068f470c2a18141ff853300d204d477e40178086002c02c851701760034008807700de00c400b8127016a00f42df861500fe0c94299814b018a039c04c40778016016402180bb011e01dc01e8229014602040ef81190fad0166006801100b1028e04782f70f39020601e8229011e004406c8517024e3f1c1a387f116fe3a9474180570a66103c08f854a80ef010c04780bb0016003400880b100ee036428b81871d4901de00680bb001602c4021808f0022078402c8e9f1d2e145c17b8285033e14e477340438176002c00887710152033c06580a7014602e40568077027a0bdc0c083d5024e05d402187c90aa2159408f803d102202042dd40b9801602e43b880cb01ee03c40bd80d6819b3a74058800c8017002c00640c182ee164c076400b8576002a05ac517024e3ef42e99411103a124c40880fd0b261aa4352400b8c7a00143b8800b007a5014111853080ff049c192802f005a007c055866100fd027e7ba909b0292413204bc16b290d021e64881a102750206217812a80ab009c264800c804f0034013811b20fe015414e907726520cd40408087017e03fc32183130a3d021e83b865d20fe254c18380cd22cd020614e868f24d5009e010802722ce428413d8021004e459c14e80c11f72428413e832d0c7a021c040812301f6102c13588828103008401390a101820cb49aa805502120904071402780420304196829d1f7214b431e80870102025c59f80270816055435980fc8103015401080c101020cb49aa829d1f7218f404380e30222042408a894b110602d404f80f302ca048a079c27304da041a05ac257016a048a071c32d26aa0a747dc8f170c7a021c29180e31296109c08a40818042030419693550c7a021c079829d00aa043404088791681043602a832d053a14b41ab863d02a2148c04b82850a3d030602a80c10041033614e8397021a0b4a060c29d0c7a021c06086b50c6608d4066810d812e007c27040cd8c7a029408b40c1853a18f40e793291e6603041e482f10a3e459c05286308193040426a40c7a03e44340ca906881330e3410081372259020e10c828a80db05a4342405980b2020c036803d045202ec0868099217e3d2c7644099810602a404c808f021a3a5c74f84bd02e901b603680bb013101b60548083031e023c05886150256081a02cc0bb013201b405480830bb601641c280f100c5031636188a30d71005600a8166817702ec02a80c4802b00541f840c581de049c2ae80ef21c102ee7c7800581de048406680890176031406380c912120012066c055028603340968155000a04ec283824c819b03341ce839b0d6a2502096c1a300aa050c05e81f10865048602a8143241602f626f80ef024e04ec096855d003e233a02ac0550242003202ac00d01de0a7425780bd073602240aa811b00aa1c320c4c0630a2e012a0c3c6150a6500160778004830b034c06180c9080d) (q (ReplayFast.packedGroup 6 0x1924777800b044616b4025840f00e60104894401b801e000400b800d02ea1dc461b801f002a1dc40f28c7d000705140af8129218a423401f84568003003c00b800d0002000c00d81750ee2007e00e805c803700e40088175003a00cc5688ae515b605a429291e914b1000e000800d02ea00745734001802e00340008cf5000600540f2877119520514094836f211a2e1400d80648003005c0068003000200443b88145185e01240288129211a01347774001800600048e78ce28003000c008814503ca007c679812906de42345c08001008e00fc3c680ef034d007e0a281691dde012c7664017806205d400f8017003a00a200bc00f002205d400e8033005a00bc0b480171ddd002e011800a802f003c0088039006a0034093801702b6013c8f48056800f004429980390c760404003401f801a473c013801f001e010c029c15f1dd500ce0ba801d006614cc4c18eee80a3059c0b48ca4809f14ec8a18c08800b11ec0024001800220da026c0010a060012025c00106b50126000826e808f070c002404580022a7a021c813000901060008744807f000492e403d9eae001201dc213000900e63808004806f1afc00240358d760012019c57b000900c6000805e805f0004547402d80022a22014c0011525009e0008cbc80431b74002401f8002330200ec57f0009006e0008626802f034c06180d509f2005a00ac0050c2e1dc400a8001017a395a00ac00116e634f400d80010402005200dc0050afe37e4306838b1ca2057c77591fb080900560008005002a1d1400d801d003e04640108df91ca227fc9ef87ad0eb605640948ce70c0205f2010c119003a004c0b481571c26377c1b78cfd004e1eb419f8021044639a42de8e74804f1db440881990182216a010c0050ba228dc0be401f800a1834573401d803a2afc0a58ad8803b058400f401b80021d1400a85e5052e006c00e81cd02be007e01b8df8803b00043a285e5052e3b3a00dc01b0bca07340af8e131bf205a4009c5bb0026202a00dc15d00090056002801b00ba007c0ee801d18fa0034654800f02c2057c00a80010401007600080050036007c00482010c1a003c002816700ba077482d8813004231e400e8ca4804300140b387010d7605a49a28b43101e0e8439086f90c9a01b40b3401f8002006c02e805f1896059c10081df0ad60034621800f000a204c00ec15f02b9006e002857f02e9005614b815c800f0414003400f8c360012000c005070e01d4000800f0036502404884cd003e2edc00a401b800a003c03a80010e124e0c8f482c3048d003e0028545000215fc384800f0eb247a49c49209029a44c43a78014801f001403a85450afe003c240847300a61524000857b12ee159400484cf02f21c74299916106c612cc8488595256a017436a80570036153c82182e32252445c7fc912b0066040c977867507ee1c9c112814e80374ad400d8f291e261df479e401b8066036c03387270e521f34399801b20ca0374833401b8eae406c06e901c801f0014000854512ee15fc007801b003a185c0148a5d17420464583401d800a15142bf801d0c2e297200ec005000225dc0b88bb117e6302c5d0836f160d006e002800f0c1a006c309800500ea103c2a2857b0afe15940108a5914ae294452a815f02d20072010c0050a8a01d4000857b12ee15fc384802d00421aec2c3816717da2eac0138afe805b303c010c0050aca05a4195802125761f6422c913302a616c200dc005001e00042a2857f0b5200a4530801b02322c2a007c00506ea003a014c0050a8a15ec03a860d23f615fc83490650cd605ac3488f28803700142a28075000215ec4bb857f02ce05a4010866b038e031c450400f800a184c002800f02e215142bd897700ea18348fd840f000215fc00d8029005a2c8421f8ca518f2077c0af812922524aec862402d9ea633ac5bc836f1bfd00a60b38f531c89006e0028545001e1b542bd897700ea00042bf87090036161c010816902ce05fc06f8ce116da009e09483a8804300142b2832b0c82051a00dc0050a8a003c36a857b12ee01d430691fb0a92103c000801b16e605a48db805722a62c0c0af80611629006e00d811920d2419489a81690bb2037a00dc16702d23bba007c0050c2e001400d85450afe183436a800f12e62bc2007c0050a8a15fc2bd8075081e25dc02e842f0daa15944b98ae321ae1f7c55f8ae7001e2b6200dc0050a8a15fc2bd80010c1a01d42a4801b006a12140a680091306291c36a8613009a2294134828b11e6031a00dc0050a8a15fc2bd800100ea18348fd801f0c2e006a00fc0b70009006e4c18a47039a41e48138197227100663098004802f253400a4007a0aa14ca000c0050e12151436e857f03b2000409380408003001438485450dba076430b860d000215ec03291f925b62582000c005270600142ee860d0a8a1b5436e84df0a9215ec4bb857f0e1207643358b351a06000402e801700420c3c13a800707b612dc00c8ae30452298200cd0cd14fd001e0d480071335005e00285450bba183436a86dd0a921c2402b82c50eb24c8c01381a6800300142a2857f0dba1c2426f866b1a0615ec0ec8b35002e177430683ff0daa152400d92b5003240d4043801f1e263ca47d480e109c6000404f80570eb24c8c013c3910429000600281030a8a1b5436e82230042) (ReplayFast.packedGroup 4 0x2ea00840078019000600040ba801d0009000e0018175010a02242a48a1f025d000e0008003078205d40058003000200ec7a6800d000e25840b18008800f000c01c8011000200dc3128007015d002e08e800100320992001c175003a000a004c2790249000e007800b0ba2000c004400b8032003c0008a1904c9002600080ed010a0992001c00113c20992000c00902ea0074000911f028204fc068802b0216000c0458268800700040a080d3027e4a8c05f800300160094022400b800204fc951814101a602fc01287710032195c1454003800205d4007816308b1000600c800f000600443b8800102ea00740098eef0a66012c005803923d24ad402e8ab91eaa2942009c039002224ec00a81690025005601c80111bea37fc0ab8f551b5247a45f9401381d237c46d18f5523d22fb2000c00f0006003402180530001002e00880f9014200f2001c00f0002005c0068015001605140f2801302be000c004801502ea33f40b48eef0cfe012c89440139c06003c00480170016006c00a81e502ea15947098f5502d250145fb8eef002645f4111853313022d7a005c1750016007455f400b8036003c00a8001001a05d42b2815f003a2b8c7aa8a6100122bc40198169280a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33701 : (runProg 6 (evenMask 217) (s33701,get4 s33701 0) p33701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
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
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6583 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h74 h84 h93 h94 h106 h107 h110 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s33701 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z6964,(R u1 Z5 1)⟩,⟨(R Z807 u112 112),Z4676,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨(R u65 Z1695 65),(R Z5289 u45 45),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2694 116),(R Z5805 u107 107),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4021 u112 112),(R Z7163 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4826,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1857,(R Z5391 u45 45),Z1857,Z1857⟩,⟨Z2878,(R (R u61 Z5959 61) u74 74),Z2878,Z2878⟩⟩,⟨⟨Z386,(R Z4285 u112 112),Z7325,Z386⟩,⟨(R Z1207 u20 20),Z4931,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2019 71),(R Z5590 u45 45),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3291 126),(R u61 Z6675 61),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4490,Z7627,(R u93 Z631 93)⟩,⟨(R u84 Z1434 84),Z5048,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2293 u107 107) u112 112),(R (R Z5689 u53 53) u112 112),(R (R Z2293 u107 107) u112 112),(R (R Z2293 u107 107) u112 112)⟩,⟨Z3498,Z6810,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3784,(R Z6998 u28 28),(R u65 Z26 65)⟩,⟨Z859,(R Z4710 u53 53),Z859,Z859⟩,⟨Z1744,(R Z5311 u63 63),Z1744,Z1744⟩,⟨Z2748,(R (R (R Z5822 u45 45) u63 63) u112 112),Z2748,Z2748⟩⟩,⟨⟨Z290,Z4060,Z7211,Z290⟩,⟨(R u93 Z1067 93),Z4847,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1908,(R Z5407 u63 63),Z1908,Z1908⟩,⟨Z2920,(R u61 Z6075 61),Z2920,Z2920⟩⟩,⟨⟨Z493,Z4306,Z7420,Z493⟩,⟨Z1228,Z4949,Z1228,Z1228⟩,⟨Z2049,(R (R Z5621 u53 53) u107 107),Z2049,Z2049⟩,⟨Z3335,(R Z6733 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z680,Z4542,Z7715,Z680⟩,⟨Z1553,Z5205,Z1553,Z1553⟩,⟨Z2443,(R (R Z5717 u45 45) u107 107),Z2443,Z2443⟩,⟨Z3546,Z6835,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7068 u74 74),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z4745,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1771,Z5346,Z1771,Z1771⟩,⟨(R u126 Z2812 126),(R Z5838 u112 112),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4191,Z7247,(R u71 Z321 71)⟩,⟨Z1114,(R (R Z4876 u45 45) u112 112),Z1114,Z1114⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5442 u63 63),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z3055 121),(R u61 Z6231 61),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z544 u107 107),Z4358,Z7479,(R Z544 u107 107)⟩,⟨(R (R Z1336 u94 94) u122 122),Z4996,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5640,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3388,Z6757,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4619 u63 63) u107 107),(R Z7759 u28 28),(R u71 Z736 71)⟩,⟨(R u93 Z1592 93),Z5241,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 Z2541 121),(R (R Z5734 u53 53) u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z6860,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3939 u107 107),(R (R Z7128 u28 28) u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z945 84),(R Z4783 u63 63),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1822,(R Z5365 u45 45),Z1822,Z1822⟩,⟨Z2856,(R Z5857 u53 53),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z338 7),Z4247,Z7272,(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z4892,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R Z5488 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3201 126),(R u61 Z6471 61),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z579,(R Z4453 u53 53),(R Z7589 u28 28),Z579⟩,⟨Z1388,(R (R Z5029 u45 45) u112 112),Z1388,Z1388⟩,⟨(R (R Z2213 u41 41) u59 59),Z5660,(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3443,Z6784,Z3443,Z3443⟩⟩,⟨⟨Z774,(R (R Z4646 u45 45) u63 63),Z774,Z774⟩,⟨Z1649,Z5262,Z1649,Z1649⟩,⟨(R u116 Z2602 116),(R Z5752 u63 63),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3656,Z6906,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3757,Z6973,(R u1 Z13 1)⟩,⟨Z811,Z4682,Z811,Z811⟩,⟨(R u65 Z1703 65),(R (R Z5294 u53 53) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z5810 u63 63) u107 107),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4026,Z7187,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4831 u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1861 116),(R Z5395 u45 45),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R (R Z2902 u54 54) u64 64),(R u61 Z5987 61),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4290,(R Z7355 u28 28),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),Z4935,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,(R Z5597 u63 63),Z2030,Z2030⟩,⟨(R u126 Z3303 126),Z6716,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u93 Z641 93),Z4502,Z7667,(R u93 Z641 93)⟩,⟨Z1439,(R Z5052 u53 53),Z1439,Z1439⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5694 u53 53),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3506,Z6814,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7018,(R u65 Z30 65)⟩,⟨Z882,(R Z4716 u53 53),Z882,Z882⟩,⟨Z1751,(R Z5319 u45 45),Z1751,Z1751⟩,⟨Z2761,(R Z5826 u45 45),Z2761,Z2761⟩⟩,⟨⟨Z294,Z4098,Z7218,Z294⟩,⟨Z1079,(R Z4852 u112 112),Z1079,Z1079⟩,⟨Z1919,(R Z5411 u63 63),Z1919,Z1919⟩,⟨Z2924,(R (R u61 Z6115 61) u74 74),Z2924,Z2924⟩⟩,⟨⟨Z503,(R Z4311 u63 63),(R Z7446 u28 28),Z503⟩,⟨(R u121 Z1270 121),(R Z4959 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2054,(R (R Z5625 u45 45) u112 112),Z2054,Z2054⟩,⟨Z3352,(R (R Z6738 u28 28) u74 74),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z4551 u63 63),(R Z7735 u28 28),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1576 u29 29) u63 63),(R Z5214 u45 45),(R (R Z1576 u29 29) u63 63),(R (R Z1576 u29 29) u63 63)⟩,⟨(R Z2451 u112 112),(R Z5722 u107 107),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3566,(R Z6841 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R Z7078 u74 74),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),Z4768,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1787,Z5350,Z1787,Z1787⟩,⟨(R u126 Z2818 126),(R (R Z5842 u63 63) u112 112),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4212,(R Z7253 u28 28),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R Z4880 u45 45),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1954,(R Z5460 u53 53),Z1954,Z1954⟩,⟨Z3071,(R u61 Z6295 61),Z3071,Z3071⟩⟩,⟨⟨Z548,(R Z4366 u63 63),Z7506,Z548⟩,⟨Z1341,(R Z5005 u112 112),Z1341,Z1341⟩,⟨(R u106 Z2164 106),Z5645,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3415,Z6763,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R Z4625 u45 45),Z7777,(R u71 Z745 71)⟩,⟨Z1604,Z5247,Z1604,Z1604⟩,⟨(R u121 Z2548 121),(R Z5739 u53 53),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3618,Z6869,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z163,Z3967,(R (R Z7132 u28 28) u74 74),Z163⟩,⟨Z969,(R Z4790 u107 107),Z969,Z969⟩,⟨Z1831,Z5370,Z1831,Z1831⟩,⟨Z2863,(R Z5861 u63 63),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z342 7),Z4254,Z7277,(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R Z4898 u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),(R Z5495 u53 53),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3245,(R u61 (R Z6539 u28 28) 61),Z3245,Z3245⟩⟩,⟨⟨Z591,Z4458,(R Z7594 u28 28),Z591⟩,⟨Z1392,(R Z5034 u45 45),Z1392,Z1392⟩,⟨Z2248,(R (R Z5673 u107 107) u112 112),Z2248,Z2248⟩,⟨Z3454,Z6788,Z3454,Z3454⟩⟩,⟨⟨Z779,(R Z4650 u112 112),Z779,Z779⟩,⟨(R Z1654 u94 94),(R Z5267 u63 63),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z5792 u45 45) u53 53) u107 107),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3665,Z6911,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z6978,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4688,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,(R Z5299 u53 53),Z1715,Z1715⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5814 u107 107),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z268,Z4042,Z7197,Z268⟩,⟨(R Z1046 u53 53),Z4836,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1866,(R (R Z5399 u53 53) u112 112),Z1866,Z1866⟩,⟨(R u116 Z2909 116),(R u61 Z6015 61),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4297 u53 53),Z7377,(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),Z4940,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2038,(R Z5604 u53 53),Z2038,Z2038⟩,⟨Z3319,Z6720,Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4509 u63 63),(R Z7690 u28 28),Z653⟩,⟨(R u93 Z1485 93),(R Z5056 u63 63),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2347 u125 125),Z5700,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,(R Z6819 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,Z7030,(R u65 Z34 65)⟩,⟨(R Z888 u20 20),Z4723,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 Z1756 106),(R Z5323 u53 53),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2769 u125 125),(R Z5830 u45 45),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z298,(R Z4106 u53 53),Z7224,Z298⟩,⟨(R (R Z1100 u30 30) u54 54),Z4857,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1923,Z5415,Z1923,Z1923⟩,⟨(R u121 Z2957 121),(R u61 Z6175 61),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,Z4326,(R Z7450 u28 28),Z515⟩,⟨(R u121 Z1277 121),(R Z4983 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2072,(R Z5629 u45 45),Z2072,Z2072⟩,⟨Z3372,(R Z6744 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),(R Z4599 u107 107),(R Z7742 u28 28),(R u7 Z714 7)⟩,⟨(R u93 Z1581 93),Z5219,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2463,(R Z5726 u45 45),Z2463,Z2463⟩,⟨Z3572,(R Z6845 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3881,(R Z7090 u74 74),Z88⟩,⟨Z910,(R Z4775 u107 107),Z910,Z910⟩,⟨(R Z1813 u107 107),(R Z5355 u45 45),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2832,(R (R Z5846 u63 63) u112 112),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z330 71),(R Z4223 u45 45),Z7262,(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z4884 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,(R (R Z5477 u53 53) u107 107),Z1963,Z1963⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R u61 Z6331 61),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z555,(R Z4436 u107 107),(R Z7522 u28 28),Z555⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5010,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R Z5649 u53 53) u63 63),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z3424,Z6774,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z751 71),(R Z4630 u45 45),Z7822,(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5252,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z5744,Z2560,Z2560⟩,⟨Z3632,Z6877,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3986,(R Z7140 u74 74),(R u84 Z181 84)⟩,⟨(R u84 Z1001 84),Z4794,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1843 u52 52),(R (R Z5383 u107 107) u112 112),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2868,(R (R Z5865 u53 53) u63 63),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z362 71),Z4267,Z7284,(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z4902 u63 63),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z5499 u53 53),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3255,(R u61 (R Z6555 u28 28) 61),Z3255,Z3255⟩⟩,⟨⟨(R Z596 u74 74),(R Z4467 u63 63),Z7607,(R Z596 u74 74)⟩,⟨(R u84 Z1425 84),(R Z5040 u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2252,(R (R Z5679 u63 63) u107 107),Z2252,Z2252⟩,⟨Z3465,Z6794,Z3465,Z3465⟩⟩,⟨⟨Z787,(R (R Z4660 u53 53) u112 112),Z787,Z787⟩,⟨Z1659,(R Z5280 u107 107),Z1659,Z1659⟩,⟨(R u116 Z2643 116),(R (R Z5796 u107 107) u112 112),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3674,(R Z6922 u28 28),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R Z6993 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4692 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1731,(R Z5306 u63 63),Z1731,Z1731⟩,⟨(R u116 (R u84 Z2711 84) 116),(R (R Z5818 u45 45) u112 112),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z286,Z4054,Z7204,Z286⟩,⟨(R u93 Z1054 93),(R Z4842 u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1900,Z5403,Z1900,Z1900⟩,⟨Z2913,(R u61 Z6047 61),Z2913,Z2913⟩⟩,⟨⟨Z452,Z4301,Z7406,Z452⟩,⟨Z1224,(R Z4945 u112 112),Z1224,Z1224⟩,⟨Z2045,(R (R Z5617 u45 45) u107 107),Z2045,Z2045⟩,⟨Z3326,Z6726,Z3326,Z3326⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4526 u112 112),Z7698,(R (R Z675 u30 30) u46 46)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5200 u45 45),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2423 u45 45),(R (R Z5704 u53 53) u63 63),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3531,(R Z6829 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,(R Z7048 u74 74),(R u1 Z39 1)⟩,⟨Z895,(R Z4730 u63 63),Z895,Z895⟩,⟨Z1765,Z5341,Z1765,Z1765⟩,⟨(R u126 Z2803 126),(R (R (R Z5834 u45 45) u53 53) u63 63),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4111,Z7234,(R u7 Z317 7)⟩,⟨Z1106,(R Z4870 u107 107),Z1106,Z1106⟩,⟨Z1931,(R Z5436 u112 112),Z1931,Z1931⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R u61 Z6199 61),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z525,Z4348,Z7469,Z525⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z4990 u63 63),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u112 112),(R (R Z5634 u53 53) u112 112),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3382,Z6751,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4610 u107 107),(R Z7750 u28 28),(R u7 Z723 7)⟩,⟨Z1588,Z5236,Z1588,Z1588⟩,⟨(R Z2479 u64 64),(R Z5730 u45 45),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3609,Z6852,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3915,(R Z7102 u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨Z935,Z4779,Z935,Z935⟩,⟨(R Z1817 u107 107),Z5360,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2852,(R Z5850 u112 112),Z2852,Z2852⟩⟩,⟨⟨Z334,(R Z4239 u53 53),Z7267,Z334⟩,⟨(R u7 Z1141 7),(R (R Z4888 u63 63) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1974 u110 110),(R (R Z5484 u45 45) u53 53),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u116 Z3115 116),(R u61 Z6379 61),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4442 u112 112),Z7548,(R Z569 u28 28)⟩,⟨Z1377,(R Z5023 u107 107),Z1377,Z1377⟩,⟨Z2198,(R Z5654 u107 107),Z2198,Z2198⟩,⟨Z3433,Z6780,Z3433,Z3433⟩⟩,⟨⟨Z765,(R Z4642 u45 45),Z765,Z765⟩,⟨Z1639,(R Z5257 u63 63),Z1639,Z1639⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5748 u53 53),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3647,(R Z6894 u74 74),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z4002,(R Z7153 u74 74),Z194⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4798 u63 63),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1849,(R Z5387 u107 107),Z1849,Z1849⟩,⟨Z2874,(R Z5869 u53 53),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z367 71),(R Z4279 u107 107),(R Z7297 u28 28),(R u71 Z367 71)⟩,⟨Z1198,Z4926,Z1198,Z1198⟩,⟨(R u71 Z2012 71),(R Z5504 u53 53),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3259 u125 125),(R u61 Z6599 61),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4482 u45 45),Z7614,(R Z621 u45 45)⟩,⟨(R u84 Z1429 84),Z5044,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2262,(R Z5684 u45 45),Z2262,Z2262⟩,⟨Z3472,Z6806,Z3472,Z3472⟩⟩,⟨⟨Z798,(R Z4668 u112 112),Z798,Z798⟩,⟨(R (R Z1680 u41 41) u49 49),(R (R Z5285 u45 45) u112 112),(R (R Z1680 u41 41) u49 49),(R (R Z1680 u41 41) u49 49)⟩,⟨Z2652,(R (R (R Z5801 u63 63) u107 107) u112 112),Z2652,Z2652⟩,⟨Z3689,(R Z6936 u28 28),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,Z6966,(R u1 Z6 1)⟩,⟨(R Z808 u112 112),(R Z4677 u53 53),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u65 Z1698 65),(R Z5290 u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2695 116),(R (R Z5806 u63 63) u107 107),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4022 u112 112),(R Z7164 u74 74),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4827,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u116 Z1858 116),(R Z5392 u45 45),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2888,(R u61 Z5963 61),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z389 1),(R Z4286 u112 112),Z7337,(R u1 Z389 1)⟩,⟨(R u84 Z1209 84),Z4932,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2021 71),Z5592,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3292 126),(R u61 Z6679 61),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z632,Z4494,Z7636,Z632⟩,⟨(R u84 Z1435 84),Z5049,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2334,(R Z5690 u112 112),Z2334,Z2334⟩,⟨Z3500,Z6811,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,Z7004,(R u65 Z27 65)⟩,⟨Z864,(R Z4711 u53 53),Z864,Z864⟩,⟨(R u106 Z1746 106),(R Z5312 u63 63),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2749,(R Z5823 u45 45),Z2749,Z2749⟩⟩,⟨⟨Z291,Z4062,Z7214,Z291⟩,⟨Z1072,(R Z4848 u63 63),Z1072,Z1072⟩,⟨Z1909,(R Z5408 u53 53),Z1909,Z1909⟩,⟨(R u116 Z2921 116),(R u61 Z6079 61),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z496,Z4307,(R Z7434 u28 28),Z496⟩,⟨Z1232,Z4950,Z1232,Z1232⟩,⟨Z2050,(R Z5622 u107 107),Z2050,Z2050⟩,⟨Z3337,(R Z6734 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4546,Z7718,(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1558,Z5206,Z1558,Z1558⟩,⟨(R (R Z2448 u107 107) u112 112),(R (R Z5718 u107 107) u112 112),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3547,Z6836,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R (R Z7072 u28 28) u74 74),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),(R Z4747 u53 53),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z5347,Z1773,Z1773⟩,⟨(R u126 Z2813 126),(R (R Z5839 u53 53) u112 112),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4203,(R Z7249 u28 28),(R u71 Z322 71)⟩,⟨Z1118,(R Z4877 u45 45),Z1118,Z1118⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5450 u53 53),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3057 121),(R u61 Z6247 61),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4362,(R Z7491 u28 28),(R Z545 u107 107)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R Z4998 u53 53),(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5641,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3390,Z6759,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4621 u45 45) u112 112),(R Z7762 u28 28),(R u71 Z739 71)⟩,⟨(R u93 Z1594 93),(R Z5243 u53 53),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2542 121),(R Z5735 u112 112),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,Z6864,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,(R Z3943 u45 45),(R (R Z7129 u28 28) u74 74),Z141⟩,⟨(R u84 Z947 84),Z4786,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1823,(R Z5366 u112 112),Z1823,Z1823⟩,⟨Z2859,(R Z5858 u53 53),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z339 7),Z4248,Z7273,(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z4893 u63 63),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R Z5489 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u61 (R Z6495 u28 28) 61),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z581,(R Z4454 u53 53),(R Z7590 u28 28),Z581⟩,⟨Z1389,(R Z5030 u45 45),Z1389,Z1389⟩,⟨(R Z2214 u59 59),Z5661,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3446,Z6785,Z3446,Z3446⟩⟩,⟨⟨Z776,(R (R Z4647 u45 45) u63 63),Z776,Z776⟩,⟨Z1651,(R Z5264 u53 53),Z1651,Z1651⟩,⟨(R Z2611 u122 122),(R (R (R Z5789 u45 45) u107 107) u112 112),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3658,(R Z6907 u28 28),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,Z6975,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4683,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1704 65),(R Z5295 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2700 116),(R (R Z5811 u53 53) u107 107),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z247,Z4027,Z7189,Z247⟩,⟨(R u84 Z1017 84),Z4832,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1862,(R (R Z5396 u45 45) u63 63),Z1862,Z1862⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R u61 (R Z5991 u28 28) 61),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4291,(R Z7356 u28 28),(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),(R Z4936 u63 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2031,(R Z5599 u107 107),Z2031,Z2031⟩,⟨(R u126 Z3305 126),Z6717,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u93 Z644 93),Z4505,Z7668,(R u93 Z644 93)⟩,⟨(R u84 Z1440 84),(R (R Z5053 u53 53) u63 63),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5695,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3517,Z6815,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,Z7019,(R u65 Z31 65)⟩,⟨Z884,(R (R Z4717 u53 53) u63 63),Z884,Z884⟩,⟨(R u106 Z1752 106),(R Z5320 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2764,(R (R Z5827 u45 45) u63 63),Z2764,Z2764⟩⟩,⟨⟨Z295,Z4099,Z7220,Z295⟩,⟨Z1082,Z4853,Z1082,Z1082⟩,⟨Z1920,(R Z5412 u53 53),Z1920,Z1920⟩,⟨Z2928,(R (R u61 (R Z6131 u28 28) 61) u74 74),Z2928,Z2928⟩⟩,⟨⟨Z509,(R Z4312 u63 63),(R Z7447 u28 28),Z509⟩,⟨(R u121 Z1271 121),Z4960,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2057,(R Z5626 u45 45),Z2057,Z2057⟩,⟨Z3353,(R Z6740 u74 74),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4590 u45 45) u107 107),(R Z7736 u28 28),(R u7 Z707 7)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z5215 u112 112),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z5723 u107 107),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3568,(R Z6842 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R Z7079 u74 74),(R u65 Z68 65)⟩,⟨Z907,Z4769,Z907,Z907⟩,⟨Z1790,(R Z5351 u63 63),Z1790,Z1790⟩,⟨Z2821,(R (R Z5843 u53 53) u112 112),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z327 71),(R Z4218 u107 107),(R Z7254 u28 28),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),(R Z4881 u45 45),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1956,Z5462,Z1956,Z1956⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R u61 Z6307 61),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z550,Z4422,Z7509,Z550⟩,⟨Z1358,Z5006,Z1358,Z1358⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5646 u63 63),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3417,Z6764,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z746 71),(R Z4626 u45 45),Z7798,(R u71 Z746 71)⟩,⟨Z1606,(R Z5249 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2550 121),Z5740,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3619,Z6871,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3971 u63 63),(R (R Z7133 u28 28) u74 74),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),(R Z4791 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1833,Z5371,Z1833,Z1833⟩,⟨Z2864,(R Z5862 u63 63),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z343 7),Z4256,Z7278,(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z4899 u53 53),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z5496,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3246,(R u61 (R Z6543 u28 28) 61),Z3246,Z3246⟩⟩,⟨⟨(R Z593 u74 74),Z4462,Z7598,(R Z593 u74 74)⟩,⟨Z1393,(R (R Z5035 u45 45) u63 63),Z1393,Z1393⟩,⟨Z2249,(R (R Z5676 u53 53) u107 107),Z2249,Z2249⟩,⟨Z3455,Z6789,Z3455,Z3455⟩⟩,⟨⟨Z780,(R Z4651 u112 112),Z780,Z780⟩,⟨(R Z1655 u94 94),(R (R Z5277 u45 45) u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R Z5793 u45 45) u107 107),(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3668,Z6912,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z6979,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4689 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,Z5301,Z1718,Z1718⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z5815 u63 63) u107 107),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z269,Z4044,Z7198,Z269⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z4837 u63 63),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1871,(R Z5400 u112 112),Z1871,Z1871⟩,⟨(R u116 Z2910 116),(R (R u61 Z6031 61) u74 74),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4298 u53 53),Z7378,(R Z436 u74 74)⟩,⟨(R u84 Z1221 84),Z4941,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2041,Z5605,Z2041,Z2041⟩,⟨Z3321,(R Z6721 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4510 u63 63),(R Z7691 u28 28),Z654⟩,⟨(R u93 Z1487 93),Z5193,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2401,(R Z5701 u63 63),Z2401,Z2401⟩,⟨Z3524,Z6821,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R Z7040 u74 74),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z4724,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1757,Z5324,Z1757,Z1757⟩,⟨(R Z2770 u125 125),(R (R Z5831 u45 45) u63 63),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4107 u53 53),Z7226,(R u7 Z302 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4858 u63 63),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1924,(R Z5416 u63 63),Z1924,Z1924⟩,⟨(R u121 Z2961 121),(R u61 Z6179 61),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,(R Z4334 u107 107),(R Z7452 u28 28),Z519⟩,⟨(R u121 (R u93 Z1279 93) 121),Z4985,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2077 u112 112),(R Z5630 u45 45),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3373,(R Z6745 u74 74),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),(R Z4602 u107 107),(R Z7743 u28 28),(R u7 Z716 7)⟩,⟨(R u93 Z1582 93),Z5220,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5727 u45 45),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3575,(R Z6847 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R (R Z7097 u28 28) u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,(R Z4776 u45 45),Z915,Z915⟩,⟨Z1814,(R Z5356 u112 112),Z1814,Z1814⟩,⟨(R Z2848 u53 53),(R (R Z5847 u53 53) u112 112),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4224 u45 45),Z7264,(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z4885 u53 53) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R (R Z5481 u45 45) u112 112),Z1969,Z1969⟩,⟨(R u116 Z3102 116),(R u61 Z6335 61),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z557,(R Z4438 u45 45),(R Z7526 u28 28),Z557⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R Z5011 u63 63),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),Z5650,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨Z3425,Z6775,Z3425,Z3425⟩⟩,⟨⟨Z758,(R (R Z4635 u45 45) u53 53),Z7823,Z758⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5254 u53 53),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z5745,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3635,Z6878,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3988,(R Z7145 u74 74),(R u84 Z183 84)⟩,⟨(R u84 Z1002 84),(R Z4795 u53 53),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1845,(R Z5384 u107 107),Z1845,Z1845⟩,⟨Z2869,Z5866,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z363 71),Z4270,Z7286,(R u71 Z363 71)⟩,⟨Z1182,(R Z4903 u63 63),Z1182,Z1182⟩,⟨(R u7 Z1997 7),Z5500,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3256,(R u61 (R Z6559 u28 28) 61),Z3256,Z3256⟩⟩,⟨⟨Z597,Z4470,Z7608,Z597⟩,⟨Z1426,(R (R Z5041 u63 63) u112 112),Z1426,Z1426⟩,⟨Z2259,(R (R Z5680 u45 45) u112 112),Z2259,Z2259⟩,⟨Z3469,Z6795,Z3469,Z3469⟩⟩,⟨⟨Z790,(R Z4662 u112 112),Z790,Z790⟩,⟨(R u1 Z1663 1),(R Z5282 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),(R (R (R Z5798 u53 53) u107 107) u112 112),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3675,Z6925,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R Z6994 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4702,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1734 u42 42),(R Z5308 u53 53),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R (R Z5819 u45 45) u53 53) u112 112),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z287,Z4055,(R Z7205 u28 28),Z287⟩,⟨Z1056,Z4843,Z1056,Z1056⟩,⟨Z1902,(R Z5404 u53 53),Z1902,Z1902⟩,⟨Z2914,(R u61 Z6055 61),Z2914,Z2914⟩⟩,⟨⟨Z457,Z4302,(R Z7413 u28 28),Z457⟩,⟨(R u84 Z1225 84),Z4946,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2046,(R (R Z5618 u107 107) u112 112),Z2046,Z2046⟩,⟨Z3327,Z6727,Z3327,Z3327⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4530,Z7707,(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5201 u112 112),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2425 u45 45) u63 63),Z5705,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3533,Z6831,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R Z7049 u74 74),(R u1 Z40 1)⟩,⟨Z897,(R Z4731 u63 63),Z897,Z897⟩,⟨Z1767,(R Z5343 u107 107),Z1767,Z1767⟩,⟨(R u126 Z2806 126),(R Z5835 u45 45),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4115,Z7241,(R u71 Z318 71)⟩,⟨Z1108,(R (R Z4872 u53 53) u107 107),Z1108,Z1108⟩,⟨Z1937,Z5437,Z1937,Z1937⟩,⟨(R u121 Z3045 121),(R u61 Z6203 61),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z540,Z4350,Z7470,Z540⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z4993 u107 107),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u112 112),(R Z5636 u112 112),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3384,Z6753,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4614 u107 107),(R Z7751 u28 28),(R u7 Z725 7)⟩,⟨Z1589,(R Z5238 u107 107),Z1589,Z1589⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5731 u45 45) u63 63),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3610,Z6853,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R Z7120 u74 74),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z938 u20 20),(R Z4780 u53 53),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,Z5361,Z1818,Z1818⟩,⟨Z2853,(R (R Z5851 u63 63) u112 112),Z2853,Z2853⟩⟩,⟨⟨(R u7 Z335 7),Z4243,Z7268,(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z4889,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u110 110),(R Z5485 u45 45),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3116,(R u61 Z6383 61),Z3116,Z3116⟩⟩,⟨⟨(R Z571 u28 28),Z4446,Z7549,(R Z571 u28 28)⟩,⟨Z1381,(R (R Z5025 u53 53) u107 107),Z1381,Z1381⟩,⟨Z2207,(R Z5655 u45 45),Z2207,Z2207⟩,⟨Z3437,Z6781,Z3437,Z3437⟩⟩,⟨⟨Z768,(R Z4643 u45 45),Z768,Z768⟩,⟨Z1640,(R Z5259 u107 107),Z1640,Z1640⟩,⟨(R u116 Z2589 116),(R (R Z5749 u53 53) u63 63),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3649,(R Z6896 u74 74),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4006,(R Z7154 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4806 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1852 116),(R Z5388 u107 107),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2875,(R (R Z5870 u53 53) u63 63),Z2875,Z2875⟩⟩,⟨⟨(R u71 Z368 71),(R Z4281 u45 45),Z7300,(R u71 Z368 71)⟩,⟨Z1202,(R Z4928 u107 107),Z1202,Z1202⟩,⟨(R u71 Z2013 71),(R (R Z5505 u53 53) u63 63),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3260 u125 125),(R u61 Z6603 61),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R Z4483 u45 45),Z7615,(R (R Z625 u29 29) u45 45)⟩,⟨Z1430,Z5045,Z1430,Z1430⟩,⟨(R u106 Z2282 106),(R Z5685 u45 45),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3489,Z6807,Z3489,Z3489⟩⟩,⟨⟨Z801,(R (R Z4670 u63 63) u112 112),Z801,Z801⟩,⟨(R u65 Z1689 65),(R Z5286 u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z5802 u107 107),Z2656,Z2656⟩,⟨Z3696,Z6939,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3755,Z6971,(R u1 Z7 1)⟩,⟨(R Z809 u112 112),(R Z4678 u53 53),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨(R u65 Z1700 65),(R (R Z5291 u45 45) u63 63),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z5807 u53 53) u107 107),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4023 u112 112),(R Z7166 u74 74),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4829 u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1859,(R (R Z5393 u45 45) u53 53),Z1859,Z1859⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R u61 Z5971 61),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4287 u112 112),Z7338,(R u1 Z392 1)⟩,⟨Z1210,(R Z4933 u53 53),Z1210,Z1210⟩,⟨(R u71 Z2022 71),(R Z5594 u53 53),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3294 126),Z6714,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4498 u53 53),(R Z7645 u28 28),(R u93 Z635 93)⟩,⟨(R u84 Z1437 84),(R Z5050 u63 63),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2336,(R Z5691 u112 112),Z2336,Z2336⟩,⟨Z3501,Z6812,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3818,Z7016,(R u65 Z28 65)⟩,⟨Z869,(R Z4714 u53 53),Z869,Z869⟩,⟨(R u106 Z1749 106),Z5314,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2755,(R (R Z5824 u45 45) u53 53),Z2755,Z2755⟩⟩,⟨⟨Z292,Z4074,Z7216,Z292⟩,⟨Z1076,(R Z4850 u107 107),Z1076,Z1076⟩,⟨Z1911,Z5409,Z1911,Z1911⟩,⟨(R u116 Z2922 116),(R u61 Z6083 61),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z497,Z4308,Z7439,Z497⟩,⟨(R u121 Z1265 121),(R Z4951 u63 63),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2052,(R Z5623 u107 107),Z2052,Z2052⟩,⟨Z3339,(R Z6735 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4547,Z7723,(R (R Z702 u94 94) u110 110)⟩,⟨Z1559,(R Z5207 u63 63),Z1559,Z1559⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z5719 u107 107),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3550,(R Z6839 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R Z7075 u74 74),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z4749,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1779,(R Z5348 u53 53),Z1779,Z1779⟩,⟨(R u126 Z2815 126),(R Z5840 u112 112),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4206,(R Z7250 u28 28),(R u71 Z324 71)⟩,⟨Z1121,(R Z4878 u45 45),Z1121,Z1121⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5456 u45 45),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z3059 121),(R u61 (R Z6255 u28 28) 61),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,Z4363,Z7494,Z546⟩,⟨(R (R (R Z1339 u74 74) u94 94) u122 122),Z5000,(R (R (R Z1339 u74 74) u94 94) u122 122),(R (R (R Z1339 u74 74) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R Z5642 u63 63),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3412,Z6760,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4623 u45 45) u112 112),(R Z7763 u28 28),(R u71 Z740 71)⟩,⟨(R u93 Z1595 93),Z5244,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2544 121),(R Z5736 u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,Z6865,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,(R Z3947 u112 112),(R (R Z7130 u28 28) u74 74),Z159⟩,⟨(R u84 Z948 84),Z4787,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1825,Z5367,Z1825,Z1825⟩,⟨Z2860,(R (R Z5859 u53 53) u63 63),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z340 7),(R Z4249 u63 63),Z7274,(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z4895,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),(R (R Z5490 u53 53) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3242,(R u61 Z6507 61),Z3242,Z3242⟩⟩,⟨⟨Z582,(R Z4455 u53 53),(R Z7592 u28 28),Z582⟩,⟨Z1390,(R (R Z5032 u45 45) u53 53),Z1390,Z1390⟩,⟨Z2242,(R Z5662 u63 63),Z2242,Z2242⟩,⟨Z3447,Z6786,Z3447,Z3447⟩⟩,⟨⟨Z777,(R (R Z4648 u45 45) u63 63),Z777,Z777⟩,⟨Z1652,Z5265,Z1652,Z1652⟩,⟨Z2613,(R (R Z5790 u45 45) u107 107),Z2613,Z2613⟩,⟨Z3661,Z6909,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3760,Z6976,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4686,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1706,(R Z5296 u112 112),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z5812 u53 53) u107 107),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z262,Z4030,(R Z7192 u28 28),Z262⟩,⟨Z1023,(R Z4834 u53 53),Z1023,Z1023⟩,⟨(R u116 Z1863 116),(R Z5397 u112 112),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2905 116),(R u61 Z6003 61),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u65 Z428 65),Z4292,(R Z7357 u28 28),(R u65 Z428 65)⟩,⟨Z1217,Z4937,Z1217,Z1217⟩,⟨Z2035,(R Z5600 u45 45),Z2035,Z2035⟩,⟨(R Z3315 u112 112),Z6718,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z647,Z4506,Z7673,Z647⟩,⟨Z1443,Z5054,Z1443,Z1443⟩,⟨(R (R Z2345 u110 110) u125 125),Z5696,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3519,Z6817,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,Z7027,(R u65 Z32 65)⟩,⟨(R Z885 u20 20),(R (R Z4719 u53 53) u63 63),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z1753 106),Z5321,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2766 u125 125),(R (R Z5828 u45 45) u53 53),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z296,Z4100,Z7222,Z296⟩,⟨Z1088,(R Z4855 u53 53),Z1088,Z1088⟩,⟨Z1921,(R Z5413 u53 53),Z1921,Z1921⟩,⟨(R u121 Z2955 121),(R (R u61 Z6143 61) u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z512,Z4318,(R Z7448 u28 28),Z512⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z4962 u53 53),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2059,(R Z5627 u45 45),Z2059,Z2059⟩,⟨Z3355,(R Z6741 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4594 u107 107) u112 112),(R Z7737 u28 28),(R u7 Z710 7)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5216,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2459,(R (R Z5724 u63 63) u107 107),Z2459,Z2459⟩,⟨Z3569,(R Z6843 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R (R Z7085 u28 28) u74 74),(R u65 Z71 65)⟩,⟨Z908,Z4771,Z908,Z908⟩,⟨Z1791,Z5352,Z1791,Z1791⟩,⟨Z2825,(R Z5844 u112 112),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),(R Z4221 u45 45),Z7258,(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),(R (R Z4882 u45 45) u63 63),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1957,(R (R Z5473 u45 45) u107 107),Z1957,Z1957⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R u61 (R Z6311 u28 28) 61),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z551,Z4426,Z7515,Z551⟩,⟨(R (R Z1362 u25 25) u28 28),(R Z5008 u53 53),(R (R Z1362 u25 25) u28 28),(R (R Z1362 u25 25) u28 28)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R Z5647 u53 53),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨Z3418,Z6766,Z3418,Z3418⟩⟩,⟨⟨(R u71 Z748 71),(R Z4627 u45 45),Z7799,(R u71 Z748 71)⟩,⟨Z1614,(R Z5250 u45 45),Z1614,Z1614⟩,⟨(R u121 Z2551 121),Z5741,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,Z6874,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3974,(R (R Z7136 u28 28) u74 74),(R Z165 u20 20)⟩,⟨(R u84 Z999 84),(R Z4792 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1836,(R Z5372 u63 63),Z1836,Z1836⟩,⟨Z2865,(R Z5863 u53 53),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z344 7),Z4263,Z7282,(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R Z4900 u53 53) u63 63),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z5497,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3247,(R u61 (R Z6547 u28 28) 61),Z3247,Z3247⟩⟩,⟨⟨(R Z594 u74 74),Z4463,Z7602,(R Z594 u74 74)⟩,⟨(R u84 Z1422 84),(R Z5036 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2250,(R Z5677 u107 107),Z2250,Z2250⟩,⟨Z3456,Z6790,Z3456,Z3456⟩⟩,⟨⟨Z783,(R Z4654 u112 112),Z783,Z783⟩,⟨(R Z1656 u94 94),(R (R Z5278 u107 107) u112 112),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R Z5794 u45 45) u107 107),(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,⟨Z3670,Z6913,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R Z6982 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4690 u63 63),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R Z5302 u63 63),Z1724,Z1724⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z5816 u63 63) u107 107),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z270,(R Z4046 u63 63),Z7199,Z270⟩,⟨(R u93 Z1051 93),Z4838,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1893 u45 45),(R Z5401 u112 112),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u116 Z2911 116),(R u61 Z6039 61),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z446,(R Z4299 u53 53),Z7380,Z446⟩,⟨Z1222,(R Z4943 u107 107),Z1222,Z1222⟩,⟨Z2042,Z5606,Z2042,Z2042⟩,⟨Z3323,Z6723,Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z4512 u63 63),(R Z7692 u28 28),Z657⟩,⟨(R u93 Z1490 93),Z5196,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2406,(R Z5702 u53 53),Z2406,Z2406⟩,⟨Z3528,Z6824,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R (R Z7043 u28 28) u74 74),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),(R Z4727 u63 63),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 Z1758 106),Z5325,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2771 u125 125),(R (R Z5832 u45 45) u53 53),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4108 u53 53),Z7227,(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4868 u45 45) u107 107),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1925,(R Z5417 u63 63),Z1925,Z1925⟩,⟨(R u121 Z2962 121),(R u61 Z6183 61),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z520,(R Z4338 u45 45),Z7461,Z520⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z4987 u53 53),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2078 u112 112),(R (R Z5631 u45 45) u63 63),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3375,Z6749,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),(R Z4604 u107 107),(R Z7747 u28 28),(R u7 Z719 7)⟩,⟨(R u93 Z1583 93),(R Z5221 u63 63),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z5728 u45 45) u53 53),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3579,Z6848,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3899,(R Z7099 u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,(R Z4777 u112 112),Z917,Z917⟩,⟨(R Z1815 u107 107),Z5357,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2850 u63 63),(R (R Z5848 u53 53) u112 112),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4227 u112 112),Z7265,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z4886 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1971 u110 110),(R Z5482 u45 45),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u116 Z3105 116),(R u61 Z6351 61),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z561,(R Z4439 u45 45),Z7532,Z561⟩,⟨Z1373,(R (R Z5021 u45 45) u107 107),Z1373,Z1373⟩,⟨Z2194,(R Z5651 u63 63),Z2194,Z2194⟩,⟨Z3427,Z6776,Z3427,Z3427⟩⟩,⟨⟨Z761,(R Z4639 u45 45),Z7827,Z761⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5255,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R Z5746 u63 63),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3642,Z6880,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3990,(R Z7147 u74 74),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4796,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1846,(R Z5385 u107 107),Z1846,Z1846⟩,⟨Z2872,(R Z5867 u63 63),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z364 71),Z4271,Z7287,(R u71 Z364 71)⟩,⟨Z1191,Z4921,Z1191,Z1191⟩,⟨(R u71 Z2007 71),(R Z5502 u63 63),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3257,(R u61 (R Z6567 u28 28) 61),Z3257,Z3257⟩⟩,⟨⟨(R Z598 u74 74),(R Z4478 u107 107),Z7612,(R Z598 u74 74)⟩,⟨Z1427,Z5042,Z1427,Z1427⟩,⟨Z2260,(R Z5681 u45 45),Z2260,Z2260⟩,⟨Z3470,(R Z6796 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z795,(R Z4666 u112 112),Z795,Z795⟩,⟨(R u1 Z1666 1),(R Z5283 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R (R Z5799 u107 107) u112 112),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3677,Z6926,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R Z6995 u28 28),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4704,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1740 106),(R (R Z5309 u53 53) u63 63),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 Z2713 116),(R (R Z5820 u45 45) u112 112),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z288,Z4058,Z7208,Z288⟩,⟨(R u93 Z1058 93),(R Z4845 u53 53),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1903,Z5405,Z1903,Z1903⟩,⟨(R u116 Z2916 116),(R u61 Z6059 61),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z462 u42 42),Z4303,Z7418,(R Z462 u42 42)⟩,⟨(R u84 Z1226 84),Z4947,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2047,(R Z5619 u107 107),Z2047,Z2047⟩,⟨Z3328,Z6728,Z3328,Z3328⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4531,Z7713,(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5202,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2427 u45 45) u63 63),(R Z5706 u63 63),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,⟨Z3534,Z6832,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3858,(R Z7050 u74 74),(R u1 Z41 1)⟩,⟨Z899,Z4735,Z899,Z899⟩,⟨Z1768,(R Z5344 u45 45),Z1768,Z1768⟩,⟨(R u126 Z2807 126),(R (R Z5836 u45 45) u63 63),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4118 u63 63),Z7243,(R u71 Z319 71)⟩,⟨Z1109,(R Z4874 u107 107),Z1109,Z1109⟩,⟨(R (R Z1945 u46 46) u54 54),Z5438,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z3046 121),(R u61 Z6215 61),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4354 u53 53),Z7471,(R Z541 u107 107)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z4994 u45 45),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R Z2082 u112 112),(R (R Z5637 u63 63) u112 112),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3385,(R Z6754 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z728,(R Z4616 u107 107),(R Z7753 u28 28),Z728⟩,⟨(R u93 Z1590 93),(R Z5239 u45 45),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2535 121),(R Z5732 u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,Z6858,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R Z7121 u74 74),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z940 u20 20),Z4781,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,(R Z5362 u63 63),Z1819,Z1819⟩,⟨Z2854,(R (R Z5852 u63 63) u112 112),Z2854,Z2854⟩⟩,⟨⟨(R u7 Z336 7),Z4244,Z7269,(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z4890 u53 53),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1976 u110 110),(R Z5486 u45 45),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u116 Z3117 116),(R u61 (R Z6411 u28 28) 61),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z572 u28 28),Z4447,Z7557,(R Z572 u28 28)⟩,⟨Z1384,(R Z5027 u107 107),Z1384,Z1384⟩,⟨(R (R Z2210 u41 41) u59 59),(R Z5656 u112 112),(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3439,Z6782,Z3439,Z3439⟩⟩,⟨⟨Z770,(R Z4644 u45 45),Z770,Z770⟩,⟨Z1641,(R Z5260 u45 45),Z1641,Z1641⟩,⟨(R u116 Z2598 116),Z5750,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3651,Z6903,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4014 u107 107),(R Z7155 u74 74),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),Z4807,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1855,(R (R Z5389 u63 63) u107 107),Z1855,Z1855⟩,⟨Z2876,(R (R Z5871 u53 53) u63 63),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z369 71),(R Z4282 u45 45),Z7308,(R u71 Z369 71)⟩,⟨(R Z1203 u20 20),(R Z4929 u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2016 71),(R Z5507 u63 63),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3261 u125 125),(R u61 Z6635 61),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z626,(R Z4484 u45 45),Z7618,Z626⟩,⟨(R u84 Z1431 84),(R Z5046 u63 63),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u106 Z2283 106),(R (R Z5686 u45 45) u63 63),(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨Z3491,(R Z6808 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z805,(R (R Z4671 u63 63) u112 112),Z805,Z805⟩,⟨(R u65 Z1692 65),(R Z5287 u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,(R (R Z5803 u53 53) u107 107),Z2665,Z2665⟩,⟨Z3716,Z6941,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R Z6972 u28 28),(R u1 Z12 1)⟩,⟨(R Z810 u112 112),(R Z4679 u53 53),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u65 Z1701 65),(R Z5292 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2697 116),(R Z5808 u107 107),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4024 u112 112),Z7181,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4830 u45 45),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1860 116),(R Z5394 u45 45),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R u61 Z5975 61),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4288 u112 112),Z7346,(R u1 Z398 1)⟩,⟨Z1212,Z4934,Z1212,Z1212⟩,⟨(R u71 Z2023 71),Z5596,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3301 126),Z6715,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4499 u53 53),(R Z7647 u28 28),(R u93 Z637 93)⟩,⟨(R u84 Z1438 84),(R Z5051 u53 53),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2339,(R (R Z5692 u63 63) u112 112),Z2339,Z2339⟩,⟨Z3505,Z6813,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3820,Z7017,(R u65 Z29 65)⟩,⟨Z873,(R Z4715 u53 53),Z873,Z873⟩,⟨Z1750,(R Z5318 u107 107),Z1750,Z1750⟩,⟨Z2758,(R Z5825 u45 45),Z2758,Z2758⟩⟩,⟨⟨Z293,(R Z4086 u107 107),(R Z7217 u28 28),Z293⟩,⟨Z1077,(R Z4851 u45 45),Z1077,Z1077⟩,⟨Z1914,Z5410,Z1914,Z1914⟩,⟨(R u116 Z2923 116),(R u61 Z6087 61),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z499,(R Z4310 u63 63),(R Z7444 u28 28),Z499⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z4958 u45 45),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2053,(R (R Z5624 u63 63) u107 107),Z2053,Z2053⟩,⟨Z3351,(R Z6737 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4548,(R Z7734 u28 28),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z1574 u29 29),Z5210,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2450 u107 107) u112 112),(R (R Z5721 u53 53) u107 107),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3564,(R Z6840 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R Z7077 u74 74),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),(R Z4750 u63 63),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1782,Z5349,Z1782,Z1782⟩,⟨(R u126 Z2816 126),(R Z5841 u112 112),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4211,(R Z7252 u28 28),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R (R Z4879 u45 45) u53 53),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1951,Z5458,Z1951,Z1951⟩,⟨(R Z3069 u107 107),(R u61 Z6271 61),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z547,(R Z4365 u63 63),Z7505,Z547⟩,⟨(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z5001 u63 63),(R (R (R Z1340 u74 74) u94 94) u122 122),(R (R (R Z1340 u74 74) u94 94) u122 122)⟩,⟨(R u121 Z2128 121),(R Z5643 u53 53),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3413,Z6761,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4624 u45 45) u112 112),Z7776,(R u71 Z742 71)⟩,⟨Z1597,Z5245,Z1597,Z1597⟩,⟨(R u121 Z2547 121),(R (R Z5737 u63 63) u112 112),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,Z6866,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3963,(R (R Z7131 u28 28) u74 74),(R Z162 u20 20)⟩,⟨(R u84 Z952 84),Z4788,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1827,(R Z5369 u53 53),Z1827,Z1827⟩,⟨Z2862,Z5860,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z341 7),(R Z4251 u63 63),Z7275,(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z4897 u63 63),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),(R (R Z5493 u63 63) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3243,(R u61 Z6515 61),Z3243,Z3243⟩⟩,⟨⟨Z590,(R Z4456 u53 53),(R Z7593 u28 28),Z590⟩,⟨Z1391,(R Z5033 u45 45),Z1391,Z1391⟩,⟨Z2247,(R (R Z5672 u45 45) u107 107),Z2247,Z2247⟩,⟨Z3452,Z6787,Z3452,Z3452⟩⟩,⟨⟨Z778,(R Z4649 u112 112),Z778,Z778⟩,⟨(R Z1653 u94 94),Z5266,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2632,(R (R Z5791 u45 45) u107 107),Z2632,Z2632⟩,⟨Z3663,Z6910,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3761,Z6977,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4687,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R (R Z5297 u63 63) u112 112),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R (R Z5813 u53 53) u63 63) u107 107),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z267,Z4038,Z7195,Z267⟩,⟨(R Z1044 u29 29),Z4835,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u116 Z1864 116),(R Z5398 u112 112),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2908,(R u61 Z6011 61),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),Z4294,Z7370,(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z4939,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2036,Z5602,Z2036,Z2036⟩,⟨Z3317,Z6719,Z3317,Z3317⟩⟩,⟨⟨Z652,Z4507,(R Z7689 u28 28),Z652⟩,⟨(R u93 Z1484 93),(R Z5055 u63 63),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5697 u63 63),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3521,Z6818,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,Z7028,(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z4722,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1755 106),Z5322,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2767 u125 125),(R Z5829 u45 45),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z297,Z4102,Z7223,Z297⟩,⟨(R (R Z1098 u30 30) u54 54),Z4856,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1922,(R (R Z5414 u53 53) u63 63),Z1922,Z1922⟩,⟨(R u121 Z2956 121),(R (R u61 Z6151 61) u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,Z4322,(R Z7449 u28 28),Z514⟩,⟨(R u121 Z1276 121),(R Z4982 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2069,(R (R Z5628 u45 45) u53 53),Z2069,Z2069⟩,⟨Z3357,(R Z6743 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z713 7),(R Z4598 u107 107),(R Z7741 u28 28),(R u7 Z713 7)⟩,⟨(R u93 Z1580 93),(R Z5218 u53 53),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2461,(R (R Z5725 u45 45) u112 112),Z2461,Z2461⟩,⟨Z3570,(R Z6844 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3875,(R Z7088 u74 74),(R Z87 u74 74)⟩,⟨Z909,Z4772,Z909,Z909⟩,⟨Z1792,(R Z5354 u107 107),Z1792,Z1792⟩,⟨Z2831,(R Z5845 u112 112),Z2831,Z2831⟩⟩,⟨⟨(R u71 Z329 71),(R Z4222 u45 45),Z7261,(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),(R Z4883 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1962,(R Z5476 u107 107),Z1962,Z1962⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R u61 Z6323 61),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z553,(R Z4434 u107 107),Z7517,Z553⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z5009,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z5648 u53 53),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z3422,Z6771,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),(R Z4628 u45 45),Z7800,(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5251 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2556,(R Z5742 u63 63),Z2556,Z2556⟩,⟨Z3627,Z6875,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3982,(R Z7138 u74 74),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4793,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1839 u52 52),(R (R Z5382 u45 45) u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2866,(R Z5864 u53 53),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z361 71),Z4266,Z7283,(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z4901,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z5498 u63 63),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3254,(R u61 (R Z6551 u28 28) 61),Z3254,Z3254⟩⟩,⟨⟨(R Z595 u74 74),(R Z4466 u63 63),Z7605,(R Z595 u74 74)⟩,⟨Z1424,(R (R Z5038 u53 53) u112 112),Z1424,Z1424⟩,⟨Z2251,(R Z5678 u107 107),Z2251,Z2251⟩,⟨Z3458,Z6792,Z3458,Z3458⟩⟩,⟨⟨Z785,(R (R Z4659 u53 53) u112 112),Z785,Z785⟩,⟨(R Z1658 u94 94),(R Z5279 u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 Z2640 116),(R (R (R Z5795 u45 45) u63 63) u107 107),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3672,Z6920,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z6985,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4691 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1728,Z5305,Z1728,Z1728⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z5817 u45 45) u112 112),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z285,(R Z4047 u63 63),Z7203,Z285⟩,⟨Z1053,(R Z4840 u107 107),Z1053,Z1053⟩,⟨Z1899,(R (R Z5402 u63 63) u112 112),Z1899,Z1899⟩,⟨Z2912,(R u61 Z6043 61),Z2912,Z2912⟩⟩,⟨⟨Z451,(R Z4300 u53 53),(R Z7401 u28 28),Z451⟩,⟨Z1223,(R Z4944 u45 45),Z1223,Z1223⟩,⟨Z2044,(R Z5607 u63 63),Z2044,Z2044⟩,⟨Z3325,Z6725,Z3325,Z3325⟩⟩,⟨⟨Z663,(R Z4518 u107 107),(R Z7694 u28 28),Z663⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5197,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2408,(R Z5703 u53 53),Z2408,Z2408⟩,⟨Z3530,Z6826,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R Z7046 u74 74),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),(R Z4728 u63 63),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1761,(R Z5326 u63 63),Z1761,Z1761⟩,⟨(R u126 Z2800 126),(R (R Z5833 u45 45) u53 53),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4110,(R Z7228 u28 28),(R u7 Z316 7)⟩,⟨Z1105,(R (R Z4869 u107 107) u112 112),Z1105,Z1105⟩,⟨Z1928,(R Z5435 u45 45),Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R u61 (R Z6195 u28 28) 61),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z522,(R Z4342 u112 112),Z7463,Z522⟩,⟨Z1288,Z4989,Z1288,Z1288⟩,⟨Z2079,(R Z5632 u112 112),Z2079,Z2079⟩,⟨Z3378,Z6750,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4606 u53 53) u107 107),(R Z7749 u28 28),(R u7 Z722 7)⟩,⟨Z1586,Z5235,Z1586,Z1586⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5729 u45 45),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3606,Z6851,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3911,(R Z7100 u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z4778,Z928,Z928⟩,⟨(R Z1816 u107 107),(R Z5359 u53 53),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2851 u53 53) u63 63),(R (R (R Z5849 u53 53) u63 63) u112 112),(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4231,Z7266,(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z4887 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1972 u110 110),(R Z5483 u45 45),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z3114 116),(R u61 Z6375 61),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z564,(R Z4440 u45 45),Z7547,Z564⟩,⟨Z1374,(R (R Z5022 u107 107) u112 112),Z1374,Z1374⟩,⟨Z2196,(R Z5652 u63 63),Z2196,Z2196⟩,⟨Z3428,Z6779,Z3428,Z3428⟩⟩,⟨⟨Z764,(R Z4640 u45 45),Z7843,Z764⟩,⟨Z1638,Z5256,Z1638,Z1638⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),(R Z5747 u53 53),(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3645,Z6882,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z189,Z3998,(R Z7152 u74 74),Z189⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4797,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1847 116),(R (R Z5386 u53 53) u107 107),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2873,(R Z5868 u63 63),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z365 71),(R Z4278 u107 107),Z7289,(R u71 Z365 71)⟩,⟨Z1197,Z4925,Z1197,Z1197⟩,⟨(R u71 Z2010 71),(R Z5503 u53 53),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3258 u125 125),(R u61 Z6583 61),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z599,(R Z4481 u45 45),Z7613,Z599⟩,⟨(R u84 Z1428 84),(R Z5043 u53 53),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2261,(R (R Z5683 u45 45) u53 53),Z2261,Z2261⟩,⟨Z3471,Z6802,Z3471,Z3471⟩⟩,⟨⟨Z796,(R Z4667 u112 112),Z796,Z796⟩,⟨(R u1 Z1672 1),(R (R Z5284 u63 63) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2648 116),(R (R Z5800 u107 107) u112 112),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3679,Z6934,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R Z6996 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4706 u63 63),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1743 106),Z5310,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2746,(R (R Z5821 u45 45) u112 112),Z2746,Z2746⟩⟩,⟨⟨Z289,Z4059,Z7210,Z289⟩,⟨(R u93 Z1064 93),Z4846,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1905,Z5406,Z1905,Z1905⟩,⟨(R u116 Z2917 116),(R u61 (R Z6063 u28 28) 61),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z464 u42 42),Z4304,Z7419,(R Z464 u42 42)⟩,⟨(R u84 Z1227 84),(R Z4948 u53 53),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2048,(R Z5620 u107 107),Z2048,Z2048⟩,⟨Z3333,(R Z6731 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4539 u53 53),Z7714,(R (R Z678 u30 30) u46 46)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5204 u53 53),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2441,(R Z5707 u63 63),Z2441,Z2441⟩,⟨Z3545,Z6834,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R Z7061 u74 74),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),Z4739,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1770,(R Z5345 u112 112),Z1770,Z1770⟩,⟨(R u126 Z2809 126),(R (R Z5837 u45 45) u63 63),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4119 u63 63),Z7244,(R u71 Z320 71)⟩,⟨Z1112,(R (R Z4875 u63 63) u107 107),Z1112,Z1112⟩,⟨(R Z1947 u54 54),(R Z5439 u53 53),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z3048 121),(R u61 Z6219 61),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4356 u53 53),Z7474,(R Z543 u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4995 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5639 u53 53),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3386,Z6756,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4618 u63 63) u107 107),(R Z7754 u28 28),(R u71 Z733 71)⟩,⟨(R u93 Z1591 93),(R Z5240 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2538 121),(R Z5733 u112 112),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,Z6859,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3931,(R Z7123 u74 74),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z941 u20 20),Z4782,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1820,(R Z5364 u107 107),Z1820,Z1820⟩,⟨Z2855,Z5855,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z337 7),Z4246,Z7271,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),Z4891,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R (R Z5487 u45 45) u63 63),Z1977,Z1977⟩,⟨(R Z3120 u122 122),(R u61 Z6423 61),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z577,Z4448,Z7581,Z577⟩,⟨Z1387,(R (R Z5028 u63 63) u107 107),Z1387,Z1387⟩,⟨(R (R Z2212 u41 41) u59 59),(R Z5659 u53 53),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3441,(R Z6783 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z771,(R (R Z4645 u45 45) u63 63),Z771,Z771⟩,⟨Z1642,(R Z5261 u112 112),Z1642,Z1642⟩,⟨(R u116 Z2599 116),(R Z5751 u63 63),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3653,Z6905,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4018 u45 45),(R Z7157 u74 74),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4812 u63 63),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1856 116),(R (R Z5390 u45 45) u112 112),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2877,(R Z5872 u63 63),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z370 71),(R Z4283 u45 45),Z7313,(R u71 Z370 71)⟩,⟨(R Z1205 u20 20),(R Z4930 u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2018 71),(R Z5589 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3263 u125 125),(R u61 Z6651 61),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4486 u112 112),Z7623,(R u93 Z628 93)⟩,⟨Z1432,(R Z5047 u53 53),Z1432,Z1432⟩,⟨(R u106 Z2284 106),(R Z5687 u112 112),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3495,Z6809,Z3495,Z3495⟩⟩,⟨⟨(R Z806 u112 112),(R (R Z4672 u63 63) u112 112),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u65 Z1694 65),(R (R Z5288 u45 45) u53 53),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2693 116),(R Z5804 u107 107),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3719,Z6954,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33701 ok33701)
