import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s30022 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83571943637016) (lf 57349) (lf 57349)) (node (lf 35736342749209) (lf 123156845821980) (lf 35736342749209) (lf 35736342749209)) (node (lf 4765294659) (lf 126457259802696) (lf 4765294659) (lf 4765294659)) (node (lf 136904835915977) (lf 104463671476246) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379382255801213173892) (lf 1409163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368229) (lf 15435874332) (lf 1368229) (lf 1368229)) (node (lf 120410282221763) (lf 1103503963624030216) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781975) (lf 7674755349754201849888) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422740499) (lf 12885426187) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 8486457135990288580660) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 7453115184498247565320) (lf 14430134467) (lf 14430134467)) (node (lf 3424537) (lf 8560226106682844512324) (lf 3424537) (lf 3424537))) (node (node (lf 88520954929301) (lf 1008889885857382424) (lf 88520954929301) (lf 88520954929301)) (node (lf 1116998272919437464) (lf 1035927978309894198) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123710025195735) (lf 720652910891106316) (lf 123710025195735) (lf 123710025195735)) (lf 3260743))) (node (node (node (lf 1204363) (lf 954846689523597323) (lf 1204363) (lf 1204363)) (node (lf 123708011454617) (lf 864791188308672540) (lf 123708011454617) (lf 123708011454617)) (node (lf 112713432342661) (lf 1671294) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523735087) (lf 720660607472500762) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552868493) (lf 981883680853491723) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994520702000933650442) (lf 102266125140026) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769868) (lf 1103486373048336416) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007261) (lf 114360215797796) (lf 2007261) (lf 2007261))) (node (node (lf 46732801122323) (lf 136353133158520) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 12080627764) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653250196) (lf 7453205256490795139080) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3293473) (lf 127557308317776) (lf 3293473) (lf 3293473))) (node (node (lf 50031738724379) (lf 9150395792063801491480) (lf 50031738724379) (lf 50031738724379)) (node (lf 855787295844155546) (lf 8043735281518988918842) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193520556818464) (lf 122055186694156) (lf 193520556818464) (lf 193520556818464)) (lf 3424599))) (node (node (node (lf 4630683653) (lf 102258473926663) (lf 4630683653) (lf 4630683653)) (node (lf 15235063971) (lf 954868679756480540) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 9150593984532266614870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 7453223284083444187168) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 954863185621057590) (lf 1302663) (lf 1302663)) (node (lf 103915460010125) (lf 136350985601144) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 1103489672657010736) (lf 16040730831) (lf 16040730831)) (node (lf 3227907) (lf 8560289140584953397286) (lf 3227907) (lf 3227907))) (node (node (lf 954862087049461892) (lf 1117010364392734806) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638307581975) (lf 7896071254737473241142) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 8560081958509419560968) (lf 52232909840411) (lf 52232909840411)) (lf 3211569)) (node (node (lf 15944730714125) (lf 105563317338136) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 1116994970625966138) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024067) (lf 7010501419716539875348) (lf 6913024067) (lf 6913024067)) (lf 3424615))) (node (node (node (lf 581639) (lf 1105948) (lf 581639) (lf 581639)) (node (lf 810742502000967812) (lf 14227767324) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12101532530700077023240) (lf 1117015861346893920) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 2007253) (lf 8560081971703559094304) (lf 2007253) (lf 2007253))) (node (node (lf 5436088337) (lf 963872580610506763) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 837768495193604148) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 16443326538) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3293453) (lf 936853181466984510) (lf 3293453) (lf 3293453))) (node (node (lf 118209782145171) (lf 16644104312) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499317) (lf 8486457137089800208438) (lf 1499317) (lf 1499317)) (node (lf 14832853197) (lf 130851011411976) (lf 14832853197) (lf 14832853197)) (lf 3506491)) (node (node (lf 6375596055) (lf 8265105198911463276568) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 9150566950839874437184) (lf 1581121) (lf 1581121)) (node (lf 131407277777123) (lf 122055723565076) (lf 131407277777123) (lf 131407277777123)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 94568200732683) (lf 286739) (lf 286739)) (node (lf 53330676293661) (lf 837768490630152220) (lf 53330676293661) (lf 53330676293661)) (node (lf 6644359235) (lf 1117002667207360584) (lf 6644359235) (lf 6644359235)) (node (lf 136355080093896) (lf 10066903062) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 352267) (lf 837768495797583924) (lf 352267) (lf 352267)) (node (lf 1368201) (lf 819754099771097140) (lf 1368201) (lf 1368201)) (node (lf 14698537163) (lf 1103478675124649996) (lf 14698537163) (lf 14698537163)) (node (lf 2039929) (lf 8560226086891635212320) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 105561572507659) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 7010429355525432049672) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 999910174259494982) (lf 3244315) (lf 3244315))) (node (node (lf 10805780631) (lf 83571339657240) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814629402) (lf 7822284280641524072506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025162911) (lf 8560009903114404757516) (lf 123710025162911) (lf 123710025162911)) (lf 3457353))) (node (node (node (lf 1597587) (lf 1008889888475185176) (lf 1597587) (lf 1597587)) (node (lf 1008911880453079184) (lf 963870381587218460) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7822338331541218279556) (lf 119860995244116) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909417) (lf 90170288537626) (lf 909417) (lf 909417))) (node (node (lf 7527046280383705464964) (lf 1035926879402246196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 105564660023360) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1103489671851704356) (lf 5436465227) (lf 5436465227)) (node (lf 1720444884563640414) (lf 96768163708966) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46732801155093) (lf 14228185172) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 7379535399074901999670) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 8560009900915381501960) (lf 52232641372183) (lf 52232641372183)) (lf 3309861)) (node (node (lf 85232590957989897410068490) (lf 7379517368183718068248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685107381) (lf 954865384040333370) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212113) (lf 7010456383720266088468) (lf 123710025212113) (lf 123710025212113)) (lf 3440987))) (node (node (node (lf 13221568645) (lf 109960223064092) (lf 13221568645) (lf 13221568645)) (node (lf 12013887651) (lf 12885426204) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 14362329174) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 8560027928508030550048) (lf 2023669) (lf 2023669))) (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (node (lf 846771849111306380) (lf 8043600170231632674868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 1103509463866605616) (lf 1712209) (lf 1712209)) (node (lf 3449251) (lf 855780690921766960) (lf 3449251) (lf 3449251))) (node (node (lf 47830433718291) (lf 14630871130) (lf 47830433718291) (lf 47830433718291)) (node (lf 11437512784544503578646) (lf 8486367065097252634678) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 882780298453483528) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375413)) (node (node (lf 1279039888305635340) (lf 109961363914776) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96114251522628260181950494) (lf 1008918479602712640) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007331) (lf 93468420816916) (lf 15504007331) (lf 15504007331)) (lf 3391859))) (node (node (node (lf 1122313) (lf 136348502523932) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 981902372551442460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 1117019159881777254) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121147495) (lf 8191210140623480274976) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1116994971229945914) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 105565196386356) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 1103509466014089296) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3260687) (lf 1071961172301365310) (lf 3260687) (lf 3260687))) (node (node (lf 7896026202252887867526) (lf 1032203) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499289) (lf 117659958689846) (lf 1499289) (lf 1499289)) (node (lf 1826911) (lf 8559955859918876213260) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 12819112095) (lf 119856968712216) (lf 12819112095) (lf 12819112095)) (node (lf 1441187619047604256) (lf 1008911878103760960) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135805726941351) (lf 6493974572352735019030) (lf 135805726941351) (lf 135805726941351)) (lf 3408255)))) (node (node (node (node (lf 1106053) (lf 837753102634795032) (lf 1106053) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 963869282075574300) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14161633475) (lf 117661435412566) (lf 14161633475) (lf 14161633475)) (node (lf 15973761226) (lf 8560226081394077073430) (lf 15973761226) (lf 15973761226))) (node (node (lf 1400971) (lf 900818890580885556) (lf 1400971) (lf 1400971)) (node (lf 15637815461) (lf 864791195556511798) (lf 15637815461) (lf 15637815461)) (node (lf 121510062301387) (lf 1103509461450686476) (lf 121510062301387) (lf 121510062301387)) (node (lf 25233924200) (lf 130852622024736) (lf 25233924200) (lf 25233924200))) (node (node (lf 14161207443) (lf 1117002667811340360) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 8486484157588052852788) (lf 3959873587) (lf 3959873587)) (node (lf 186922681532436) (lf 82472499068936) (lf 186922681532436) (lf 186922681532436)) (node (lf 3391773) (lf 14898937926) (lf 3391773) (lf 3391773))) (node (node (lf 10268876937) (lf 6715425574329711493144) (lf 10268876937) (lf 10268876937)) (node (lf 105016045559979) (lf 105565599039546) (lf 105016045559979) (lf 105016045559979)) (node (lf 8265145767599913156766) (lf 93467883945996) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3342667))) (node (node (node (lf 872488965) (lf 83571944439832) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 100064014286876) (lf 2617548835) (lf 2617548835)) (node (lf 954875284611965060) (lf 9150593983432754987092) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7449944113) (lf 104463939911706) (lf 7449944113) (lf 7449944113))) (node (node (lf 1187979) (lf 98965375664180) (lf 1187979) (lf 1187979)) (node (lf 12550758563) (lf 14362706006) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 1103512761596231716) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 8781505954281794551846) (lf 17249018081) (lf 17249018081))) (node (node (lf 117110136283283) (lf 116557293273172) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058227) (lf 8264979114614571089974) (lf 12685058227) (lf 12685058227)) (node (lf 135254830145746) (lf 90169080578056) (lf 135254830145746) (lf 135254830145746)) (lf 3260711)) (node (node (lf 120409073868947) (lf 819738703521300504) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685058221) (lf 981886981804605498) (lf 12685058221) (lf 12685058221)) (node (lf 123709890896033) (lf 84672327663636) (lf 123709890896033) (lf 123709890896033)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 116553869918219) (lf 11074183301) (lf 11074183301)) (node (lf 1315079680977813508) (lf 13422362652) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729796874311) (lf 9150593986731289870426) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023651) (lf 91270202834976) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 1116992772206690358) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 819754096684089396) (lf 3288719399) (lf 3288719399)) (node (lf 53331750363153) (lf 1103512763341062206) (lf 53331750363153) (lf 53331750363153)) (node (lf 3178761) (lf 11811733552) (lf 3178761) (lf 3178761))) (node (node (lf 47832447049751) (lf 15033491552) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388631) (lf 9150485880549023481910) (lf 12282388631) (lf 12282388631)) (node (lf 122610245066907) (lf 936823494653034504) (lf 122610245066907) (lf 122610245066907)) (lf 3522869)) (node (node (lf 2214846491) (lf 13691453464) (lf 2214846491) (lf 2214846491)) (node (lf 105015911309487) (lf 8265096213702441074752) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029942616135) (lf 104463537258516) (lf 61029942616135) (lf 61029942616135)) (lf 3375481))) (node (node (node (lf 79791760533807327459983364) (lf 98967589650443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282290339) (lf 1008926169741606940) (lf 12282290339) (lf 12282290339)) (node (lf 127556839309448) (lf 1103472077786349576) (lf 127556839309448) (lf 127556839309448)) (node (lf 8523800663) (lf 107762877497376) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 102263910547514) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 918844287226544180) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1103509466953613406) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 127556100358206) (lf 3227925) (lf 3227925))) (node (node (lf 18143619768341) (lf 810731499300290584) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953493657) (lf 9150566945342316298294) (lf 12953493657) (lf 12953493657)) (node (lf 69825498701911) (lf 7231817308207136849932) (lf 69825498701911) (lf 69825498701911)) (lf 3440961)) (node (node (lf 14966579355) (lf 9150593950447406153752) (lf 14966579355) (lf 14966579355)) (node (lf 12953575585) (lf 1035933475868033088) (lf 12953575585) (lf 12953575585)) (node (lf 1108013067185963174) (lf 8560027923010472411158) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 83571943604235)))) (node (node (node (node (lf 1597573) (lf 900803497418096664) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 1035926877187244060) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1459205866317692932) (lf 1117015866581385312) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 130857051963562) (lf 8560289131788860375062) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9887580933094851559428) (lf 954862086377865268) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1908913) (lf 1116992774689718326) (lf 1908913) (lf 1908913)) (node (lf 121510062301381) (lf 16442900502) (lf 121510062301381) (lf 121510062301381)) (node (lf 1153058410315284712) (lf 104464611000356) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 15944596496403) (lf 119860458373131) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170915) (lf 9150593965840568942644) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364932) (lf 693629114103578632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178785) (lf 1071978764487606342) (lf 3178785) (lf 3178785))) (node (node (lf 32437673631771) (lf 8043591147639215128600) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911211163) (lf 109963645616186) (lf 105015911211163) (lf 105015911211163)) (node (lf 1004422578034032798) (lf 107761535320076) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3490133))) (node (node (node (lf 1409392645) (lf 98959536390155) (lf 1409392645) (lf 1409392645)) (node (lf 3422871587) (lf 1008908577555300380) (lf 3422871587) (lf 3422871587)) (node (lf 56630151028807) (lf 1117009264277127252) (lf 56630151028807) (lf 56630151028807)) (node (lf 663601) (lf 8560226083593100328986) (lf 663601) (lf 663601))) (node (node (lf 1695889) (lf 864791188308672523) (lf 1695889) (lf 1695889)) (node (lf 103915460059301) (lf 1117015864433901664) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449731143) (lf 16443031590) (lf 7449731143) (lf 7449731143)) (node (lf 3162371) (lf 111061815083046) (lf 3162371) (lf 3162371))) (node (node (lf 810731505810817156) (lf 14362402902) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148056213) (lf 837769594705231926) (lf 12148056213) (lf 12148056213)) (node (lf 135254830145686) (lf 91268592222216) (lf 135254830145686) (lf 135254830145686)) (lf 3244331)) (node (node (lf 981886983751221386) (lf 102264782405656) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356244511) (lf 126456320278586) (lf 35738356244511) (lf 35738356244511)) (node (lf 1153045214564941984) (lf 720657308937617428) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440993))) (node (node (node (lf 1105927) (lf 119852807454727) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 1671196) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120437257) (lf 1117012562812010586) (lf 44535120437257) (lf 44535120437257)) (node (lf 1859763) (lf 792721500045443104) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 864793387331960843) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 8264979113515059462196) (lf 4228243499) (lf 4228243499)) (node (lf 123709085556937) (lf 134704133701702) (lf 123709085556937) (lf 123709085556937)) (node (lf 3293449) (lf 127555160834096) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279781031942) (lf 123153758814219) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16577388711) (lf 112162400878646) (lf 16577388711) (lf 16577388711)) (node (lf 999920078253801626) (lf 114358336749576) (lf 999920078253801626) (lf 999920078253801626)) (lf 3522871)) (node (node (lf 2080595991) (lf 8486457120597125791768) (lf 2080595991) (lf 2080595991)) (node (lf 864796144299327646) (lf 117660629778496) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029808136231) (lf 9932685332) (lf 61029808136231) (lf 61029808136231)) (lf 3473785))) (node (node (node (lf 13490004101) (lf 116559775957003) (lf 13490004101) (lf 13490004101)) (node (lf 15503646887) (lf 119855223881756) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 1103489669972656136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986667575) (lf 936836688792567840) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 963875879145439243) (lf 1204243) (lf 1204243)) (node (lf 4362477585) (lf 7896161325630509187124) (lf 4362477585) (lf 4362477585)) (node (lf 14698586323) (lf 5534653800828964536328) (lf 14698586323) (lf 14698586323)) (node (lf 3277079) (lf 936856480001867844) (lf 3277079) (lf 3277079))) (node (node (lf 1261025489527685140) (lf 900803493189877784) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1581209) (lf 1008906380545622070) (lf 1581209) (lf 1581209)) (node (lf 69825364451407) (lf 84671790792716) (lf 69825364451407) (lf 69825364451407)) (lf 3195205)) (node (node (lf 8191210140627843104918) (lf 10201579544) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953460897) (lf 116561655005256) (lf 12953460897) (lf 12953460897)) (node (lf 8121032807) (lf 93468555034646) (lf 8121032807) (lf 8121032807)) (lf 117656804573195))))) (node (node (node (node (node (lf 155653) (lf 83564762955787) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 1409052) (lf 53330676293663) (lf 53330676293663)) (node (lf 5033730115) (lf 136352864600136) (lf 5033730115) (lf 5033730115)) (node (lf 16712016103) (lf 8560145016600784257046) (lf 16712016103) (lf 16712016103))) (node (node (lf 1138699) (lf 136350985674872) (lf 1138699) (lf 1138699)) (node (lf 1450151) (lf 16643981340) (lf 1450151) (lf 1450151)) (node (lf 13758980291) (lf 1103509461182251016) (lf 13758980291) (lf 13758980291)) (node (lf 16577781943) (lf 111061412429856) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 12886040640) (lf 5570224147) (lf 5570224147)) (node (lf 106114751766673) (lf 9150539922645040398388) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 76974940848136) (lf 14430134419) (lf 14430134419)) (node (lf 3490073) (lf 122058944790596) (lf 3490073) (lf 3490073))) (node (node (lf 84122774184073) (lf 10200776728) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 1116992771602710582) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 7674566187574735667212) (lf 123710025195727) (lf 123710025195727)) (lf 3293511))) (node (node (node (lf 1335435) (lf 954846693215076376) (lf 1335435) (lf 1335435)) (node (lf 864779649745617040) (lf 900819985864507420) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111478853765) (lf 117661971955796) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911055) (lf 7674566195271317061658) (lf 16040911055) (lf 16040911055))) (node (node (lf 112711552835717) (lf 12080701492) (lf 112711552835717) (lf 112711552835717)) (node (lf 1342097980609806346) (lf 1008911881190768704) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990904631520952460) (lf 16442982432) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007229) (lf 122056797306916) (lf 2007229) (lf 2007229))) (node (node (lf 29139004497941) (lf 13691314302) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550824099) (lf 1035926878798266420) (lf 12550824099) (lf 12550824099)) (node (lf 1761367) (lf 7674566185375712411656) (lf 1761367) (lf 1761367)) (node (lf 3178789) (lf 130855843250256) (lf 3178789) (lf 3178789))) (node (node (lf 50031738740763) (lf 810731504266543128) (lf 50031738740763) (lf 50031738740763)) (node (lf 846779546229620890) (lf 8265096210403906191418) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585320401457250336) (lf 127552744914956) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 102258473926667) (lf 4630814725) (lf 4630814725)) (node (lf 11476983971) (lf 963875879145439260) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1008923972731666518) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 7674584212968361459744) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 954863182198259723) (lf 1433735) (lf 1433735)) (node (lf 846773498580123812) (lf 6863008549512073887796) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14966972619) (lf 134701986136112) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 8781650069469870669862) (lf 3260675) (lf 3260675))) (node (node (lf 954862087250813060) (lf 117656804900950) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 65424633159703) (lf 8043645207327418089526) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224275530) (lf 855758700689211400) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244337)) (node (node (lf 18143888187405) (lf 8486367048604578218008) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216672815) (lf 109964048269376) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913024035) (lf 90169885884436) (lf 6913024035) (lf 6913024035)) (lf 3285391))) (node (node (node (lf 1122439) (lf 229387) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 1035944469373550620) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077006856) (lf 136354877866086) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 2007221) (lf 8781442900588476366880) (lf 2007221) (lf 2007221))) (node (node (lf 5436219409) (lf 981886979388424203) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 7822284277342989189172) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 1103503968053215306) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162383) (lf 12751257662) (lf 3162383) (lf 3162383))) (node (node (lf 118209782210711) (lf 16643981323) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581239) (lf 9150539923744552026166) (lf 1581239) (lf 1581239)) (node (lf 15101305045) (lf 7010429357724455305228) (lf 15101305045) (lf 15101305045)) (lf 3522875)) (node (node (lf 6375858207) (lf 117657945423896) (lf 6375858207) (lf 6375858207)) (node (lf 35738356162593) (lf 981890280339488832) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726957799) (lf 127553281785876) (lf 135805726957799) (lf 135805726957799)) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 810731504870522904) (lf 548883) (lf 548883)) (node (lf 35736342700049) (lf 864790088797028380) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 14228750420) (lf 13624713411) (lf 13624713411)) (node (lf 16040878251) (lf 999881586957139990) (lf 16040878251) (lf 16040878251))) (node (node (lf 614411) (lf 837768490630152203) (lf 614411) (lf 614411)) (node (lf 1908903) (lf 12081004596) (lf 1908903) (lf 1908903)) (node (lf 14698504387) (lf 134699570216972) (lf 14698504387) (lf 14698504387)) (node (lf 206716307161192) (lf 8781587015776552484896) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 963880280480464968) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 963869284760207412) (lf 3959857203) (lf 3959857203)) (node (lf 186922681647172) (lf 81372987424776) (lf 186922681647172) (lf 186922681647172)) (node (lf 3277083) (lf 1071967769371164742) (lf 3277083) (lf 3277083))) (node (node (lf 10268893321) (lf 864785696656195608) (lf 10268893321) (lf 10268893321)) (node (lf 1414164371814563866) (lf 7896071256936496496698) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245099727) (lf 90169349013516) (lf 122610245099727) (lf 122610245099727)) (lf 3539273))) (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624741008) (lf 981884780365135900) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 918844288368394372) (lf 9150566961834990714964) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 909393) (lf 91269800181786) (lf 909393) (lf 909393))) (node (node (lf 918828891648401546) (lf 1116991672695062580) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611234467) (lf 13423181896) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 16443015204) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640382) (lf 855775193363628070) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 46732801187861) (lf 14227767307) (lf 46732801187861) (lf 46732801187861)) (node (lf 169328347856932) (lf 918836590779252790) (lf 169328347856932) (lf 169328347856932)) (node (lf 12618104422856248672326) (lf 7231862342004387381256) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162407)) (node (node (lf 102815008776339) (lf 7822239225953552613400) (lf 102815008776339) (lf 102815008776339)) (node (lf 12685107373) (lf 963872583295090746) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490641) (lf 7231817312605183361044) (lf 141302345490641) (lf 141302345490641)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 13690437643) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 1116998268757737500) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 1035945570495938646) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 6494001599448057430048) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 12214255627) (lf 1695919) (lf 1695919)) (node (lf 846773498580074636) (lf 8264961099116549947444) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436465225) (lf 1103512762401538096) (lf 5436465225) (lf 5436465225)) (node (lf 3514795) (lf 104465416306736) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 1117012563415990362) (lf 30238650343447) (lf 30238650343447)) (node (lf 11437512780695877238806) (lf 9150449851752004452406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287405265141786) (lf 7674728314962298044424) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391797)) (node (node (lf 1279038238836817932) (lf 9150485864056349065240) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405495) (lf 13691781184) (lf 106115691405495) (lf 106115691405495)) (node (lf 1859779) (lf 7010555462912068419604) (lf 1859779) (lf 1859779)) (lf 3424627))) (node (node (node (lf 40133852209157) (lf 9060728860) (lf 40133852209157) (lf 40133852209157)) (node (lf 10847144912193109417990) (lf 1008923970718318620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035209) (lf 1103458883646619656) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121147479) (lf 8560145022098342395936) (lf 8121147479) (lf 8121147479))) (node (node (lf 14026940557) (lf 102263037575175) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 8486367063997741006900) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 16443490398) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3293455) (lf 111063425695806) (lf 3293455) (lf 3293455))) (node (node (lf 7896026205551489900678) (lf 1117019160485757030) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2039991) (lf 9150548930943806783542) (lf 2039991) (lf 2039991)) (node (lf 53332690034775) (lf 5903633720499123699724) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 14966595743) (lf 9150566928849641881624) (lf 14966595743) (lf 14966595743)) (node (lf 1441187619047604256) (lf 126456722931776) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365787996386) (lf 87970996813846) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 837753097467133963) (lf 1138821) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 981883680853491740) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1017928978064244931) (lf 14631403610) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15973761194) (lf 122055857782806) (lf 15973761194) (lf 15973761194))) (node (node (lf 1663115) (lf 112162266054667) (lf 1663115) (lf 1663115)) (node (lf 1351817) (lf 954863188104085558) (lf 1351817) (lf 1351817)) (node (lf 114912724082829) (lf 1103512759985618956) (lf 114912724082829) (lf 114912724082829)) (node (lf 17249018103) (lf 8781695102167609573408) (lf 17249018103) (lf 17249018103))) (node (node (lf 14161240211) (lf 109960223506504) (lf 14161240211) (lf 14161240211)) (node (lf 3691405347) (lf 9150566944242804670516) (lf 3691405347) (lf 3691405347)) (node (lf 121510330785989) (lf 5903651732698609958920) (lf 121510330785989) (lf 121510330785989)) (node (lf 3440925) (lf 15570108486) (lf 3440925) (lf 3440925))) (node (node (lf 10805780617) (lf 6862999526919656341528) (lf 10805780617) (lf 10805780617)) (node (lf 105016045559963) (lf 8486367067296275890234) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008928926708973726) (lf 96766418878476) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3375445))) (node (node (node (lf 1409359877) (lf 83571339624459) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 864793387331960860) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 126458065109076) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449747505) (lf 10335338522) (lf 7449747505) (lf 7449747505))) (node (node (lf 1187975) (lf 837769595309211702) (lf 1187975) (lf 1187975)) (node (lf 6862972516324592599178) (lf 1117010366875762774) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 1103478676869480486) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 107763280150566) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108257235077) (lf 116556688949259) (lf 117108257235077) (lf 117108257235077)) (node (lf 12148170917) (lf 102266795671606) (lf 12148170917) (lf 12148170917)) (node (lf 122060220809366) (lf 8560027915313891016712) (lf 122060220809366) (lf 122060220809366)) (lf 3309863)) (node (node (lf 837756402512576650) (lf 7084387477402337886232) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864795044787683500) (lf 123157785346106) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 141302345375905) (lf 8559982885914686996500) (lf 141302345375905) (lf 141302345375905)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 116557561364508) (lf 13221666949) (lf 13221666949)) (node (lf 160531180961796) (lf 1117002666804314140) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535120453641) (lf 126458467762266) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 8191102054232423186464) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 100064618856502) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 7084387492795500675124) (lf 4228259887) (lf 4228259887)) (node (lf 114912858317001) (lf 134703328313412) (lf 114912858317001) (lf 114912858317001)) (node (lf 3211529) (lf 111062486171696) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 15033171979) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819292327) (lf 900819989488533558) (lf 12819292327) (lf 12819292327)) (node (lf 122610245001371) (lf 9127378952) (lf 122610245001371) (lf 122610245001371)) (lf 3359031)) (node (node (lf 2214846487) (lf 8043735262827291246616) (lf 2214846487) (lf 2214846487)) (node (lf 105015911309471) (lf 116561118134336) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029942616103) (lf 8560145015501272629268) (lf 61029942616103) (lf 61029942616103)) (lf 3408249))) (node (node (node (lf 9740205138888510980100) (lf 100067101958198) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15503515811) (lf 14630469660) (lf 15503515811) (lf 15503515811)) (node (lf 127557309112456) (lf 1103473177297993736) (lf 127557309112456) (lf 127557309112456)) (node (lf 8523800631) (lf 8191237162221244547104) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027071633) (lf 112163071459339) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 109963242962996) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1103512765488545886) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 130854635290686) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 819738698689249304) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482905) (lf 981884782781349942) (lf 1482905) (lf 1482905)) (node (lf 69825498701903) (lf 693631313126834188) (lf 69825498701903) (lf 69825498701903)) (lf 3506497)) (node (node (lf 12819095703) (lf 1008889887871205400) (lf 12819095703) (lf 12819095703)) (node (lf 12953559217) (lf 1116998269160849472) (lf 12953559217) (lf 12953559217)) (node (lf 1108016365787996326) (lf 7010510428015306260502) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 11543830539)))) (node (node (node (node (lf 1204359) (lf 112160387686424) (lf 1204359) (lf 1204359)) (node (lf 87046201075363972785569808) (lf 1116991671687872540) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 117111478853827) (lf 123158993551456) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 6051252716781923729434) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 963869285364187188) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1908873) (lf 100067101884470) (lf 1908873) (lf 1908873)) (node (lf 114912724033677) (lf 1103503964563554326) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105589) (lf 8560145024297365651492) (lf 2105589) (lf 2105589))) (node (node (lf 29138736029715) (lf 123158993305611) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170899) (lf 1008905281033994292) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 84671522357256) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3211553) (lf 122059347443786) (lf 3211553) (lf 3211553))) (node (node (lf 50029859676187) (lf 8264952076524132401176) (lf 50029859676187) (lf 50029859676187)) (node (lf 102816351084699) (lf 900822188511789114) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 9395814412) (lf 1843297) (lf 1843297)) (lf 3539285))) (node (node (node (lf 2483134469) (lf 98965375057948) (lf 2483134469) (lf 2483134469)) (node (lf 6644097059) (lf 12482723868) (lf 6644097059) (lf 6644097059)) (node (lf 56630687899719) (lf 119861129461846) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047094321) (lf 122056126218266) (lf 7047094321) (lf 7047094321))) (node (node (lf 1302667) (lf 900819990092513334) (lf 1302667) (lf 1302667)) (node (lf 103915460059277) (lf 15436447846) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 1103503965637296166) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 114360350015526) (lf 3187075) (lf 3187075))) (node (node (lf 954846693886673028) (lf 14362001419) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9002857884217955877012) (lf 7379562420672666271798) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 765686708141637640) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3260715)) (node (node (lf 8043618172539877081226) (lf 837753102030815256) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 69823350956091) (lf 136351925076026) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564843680) (lf 7674566191972782178324) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490145))) (node (node (node (lf 73735) (lf 119852807454731) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 963886874261880860) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 126458870415456) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 7674638256163890004000) (lf 1728691) (lf 1728691))) (node (node (lf 3288473609) (lf 864793392365174842) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 102266661453876) (lf 7449468971) (lf 7449468971)) (node (lf 114912724066449) (lf 2007110) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 130853695766576) (lf 3178765) (lf 3178765))) (node (node (lf 118207768879251) (lf 15436144742) (lf 118207768879251) (lf 118207768879251)) (node (lf 16577388695) (lf 8043735279319965663286) (lf 16577388695) (lf 16577388695)) (node (lf 990912328639266970) (lf 8560226073697495678984) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359035)) (node (node (lf 4228112411) (lf 9150539907251877609496) (lf 4228112411) (lf 4228112411)) (node (lf 864796144299262110) (lf 963875881829974080) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65427854647335) (lf 1044916484390305812) (lf 65427854647335) (lf 65427854647335)) (lf 3506553))) (node (node (node (lf 10268844169) (lf 117659288002646) (lf 10268844169) (lf 10268844169)) (node (lf 127005875298467) (lf 15033171996) (lf 127005875298467) (lf 127005875298467)) (node (lf 1486230763019452426) (lf 134699301781512) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16712130791) (lf 10737991712) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 981890277923356683) (lf 1543675923) (lf 1543675923)) (node (lf 1369129474381430800) (lf 8043735278220454035508) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916739) (lf 5682227753418909384712) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 13153910852) (lf 3293463) (lf 3293463))) (node (node (lf 1261021641035644936) (lf 954846689523630104) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 2040001) (lf 126456051843126) (lf 2040001) (lf 2040001)) (node (lf 69825364418639) (lf 8559982881516640485388) (lf 69825364418639) (lf 69825364418639)) (lf 3227973)) (node (node (lf 1318945) (lf 1035911485635477528) (lf 1318945) (lf 1318945)) (node (lf 17248559281) (lf 117661166649416) (lf 17248559281) (lf 17248559281)) (node (lf 7047274569) (lf 96767089967126) (lf 7047274569) (lf 7047274569)) (lf 123154362793995))))) (node (node (node (node (node (lf 286725) (lf 83572212072472) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 126455380754460) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033746499) (lf 13422805064) (lf 5033746499) (lf 5033746499)) (node (lf 15638257865) (lf 8781505945485701529622) (lf 15638257865) (lf 15638257865))) (node (node (lf 106507) (lf 819754097288069172) (lf 106507) (lf 106507)) (node (lf 11879637129) (lf 1032220) (lf 11879637129) (lf 11879637129)) (node (lf 14698520779) (lf 1103512759717183496) (lf 14698520779) (lf 14698520779)) (node (lf 16577650871) (lf 114359947362336) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 1116998269764829248) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 954862085505450036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 5682263782215928414216) (lf 14698569923) (lf 14698569923)) (node (lf 3522841) (lf 127556503011396) (lf 3522841) (lf 3522841))) (node (node (lf 10268893333) (lf 1035911484024258584) (lf 10268893333) (lf 10268893333)) (node (lf 34638576050203) (lf 7379562422871689527354) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195679) (lf 87970325725196) (lf 123710025195679) (lf 123710025195679)) (lf 3342663))) (node (node (node (lf 1597579) (lf 963853892201398296) (lf 1597579) (lf 1597579)) (node (lf 1008894837821472912) (lf 112162400288796) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111747289221) (lf 963886876946251860) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911023) (lf 87971265249306) (lf 16040911023) (lf 16040911023))) (node (node (lf 774698310208405636) (lf 12080021515) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 96218878664867) (lf 12886310976) (lf 96218878664867) (lf 96218878664867)) (node (lf 990906280989720716) (lf 1103503965234642976) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1810621) (lf 127554355527716) (lf 1810621) (lf 1810621))) (node (node (lf 46731190542357) (lf 13691240459) (lf 46731190542357) (lf 46731190542357)) (node (lf 12550824083) (lf 1116991672091082804) (lf 12550824083) (lf 12550824083)) (node (lf 52232641470535) (lf 87970057289736) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195173) (lf 127558247841886) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 6863008534118911098904) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 116560715481146) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585320401457250336) (lf 82473304375316) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 105562176487452) (lf 9463472261) (lf 9463472261)) (node (lf 12013854883) (lf 981890277923356700) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 126458199326806) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 90170691190816) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 963870384875814966) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 7084369478396991160372) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 16443113520) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 96768432144426) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 117656200593419) (lf 1237015) (lf 1237015)) (node (lf 11437260579116744491030) (lf 8265006136212335362102) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224275482) (lf 104462731952136) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260721)) (node (node (lf 10477894764999764770828) (lf 9150449835259330035736) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 69823216672799) (lf 9150485886046581620800) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892579) (lf 7010510426915794632724) (lf 1892579) (lf 1892579)) (lf 3482023))) (node (node (node (lf 1237127) (lf 1138716) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 1117009263874179100) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035269) (lf 15436071014) (lf 128107132035269) (lf 128107132035269)) (node (lf 2023543) (lf 855771894828744736) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 12483354682) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 8043645206227906461748) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 1103509465611436106) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3211535) (lf 999903577189695550) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 16644137080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953510041) (lf 954863185017077814) (lf 12953510041) (lf 12953510041)) (node (lf 15101305037) (lf 666609715362562060) (lf 15101305037) (lf 15101305037)) (lf 3244351)) (node (node (lf 10805829787) (lf 963853891597418520) (lf 10805829787) (lf 10805829787)) (node (lf 175926223028272) (lf 123158187999296) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777063) (lf 7010456384819777716246) (lf 131407277777063) (lf 131407277777063)) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 810731505138958360) (lf 548899) (lf 548899)) (node (lf 53330676293657) (lf 900818886352863260) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 1008923977966157910) (lf 14161584323) (lf 14161584323)) (node (lf 16040681643) (lf 111060741341206) (lf 16040681643) (lf 16040681643))) (node (node (lf 1155211) (lf 864790093561856052) (lf 1155211) (lf 1155211)) (node (lf 1450149) (lf 1035926881885274164) (lf 1450149) (lf 1450149)) (node (lf 8043708269824413548682) (lf 16442818572) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161192) (lf 122056528871456) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 8265123228703135580212) (lf 3557187619) (lf 3557187619)) (node (lf 186922681647124) (lf 5682272789415183171592) (lf 186922681647124) (lf 186922681647124)) (node (lf 3293467) (lf 13959299142) (lf 3293467) (lf 3293467))) (node (node (lf 88520954912905) (lf 1008900884732313624) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414162721943142426) (lf 8043645209526441345082) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245099679) (lf 6272640659568023879692) (lf 122610245099679) (lf 122610245099679)) (lf 3244363))) (node (node (node (lf 7158066364012550996100) (lf 1035911486239457304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008911880453030032) (lf 12214255644) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 954873085387358340) (lf 981901275455766612) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 909361) (lf 93468823470106) (lf 909361) (lf 909361))) (node (node (lf 647215) (lf 98965107228724) (lf 647215) (lf 647215)) (node (lf 12550774955) (lf 1671340) (lf 12550774955) (lf 12550774955)) (node (lf 6376005711) (lf 1103503965503078436) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563509310) (lf 104464745218086) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 83418980732527781374738436) (lf 1035944471588290644) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 169328347856916) (lf 7822257256844736544822) (lf 169328347856916) (lf 169328347856916)) (node (lf 12618104422856248672278) (lf 738665110377365512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3211559)) (node (node (lf 120407194820755) (lf 100065759117336) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953559221) (lf 119859250413626) (lf 12953559221) (lf 12953559221)) (node (lf 123710025113761) (lf 693635711173345300) (lf 123710025113761) (lf 123710025113761)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 116553869918215) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 105561572507676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 1117010363788755030) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007251) (lf 7010510433512864399392) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581133446) (lf 12214951990) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (node (lf 6510223439) (lf 16443228222) (lf 6510223439) (lf 6510223439)) (node (lf 3547567) (lf 8560145030894435418160) (lf 3547567) (lf 3547567))) (node (node (lf 47830836387863) (lf 119855828156506) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544503480342) (lf 864791192469504054) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610379350219) (lf 107761266884616) (lf 122610379350219) (lf 122610379350219)) (lf 3424565)) (node (node (lf 1279039888305586188) (lf 963882480644571160) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691405487) (lf 112163071967296) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859747) (lf 96766955749396) (lf 1859747) (lf 1859747)) (lf 3539315))) (node (node (node (lf 40133852274697) (lf 8455946251) (lf 40133852274697) (lf 40133852274697)) (node (lf 88859811120685952352403462) (lf 14362001436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127557309112516) (lf 1103463281693196296) (lf 127557309112516) (lf 127557309112516)) (node (lf 8121147447) (lf 8781505950983259668512) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805715081) (lf 102263642112058) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 9150449850652492824628) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 16443572328) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 114361960628286) (lf 3326223) (lf 3326223))) (node (node (lf 7896026205551422750854) (lf 136348502573176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16711606425) (lf 963870384271835190) (lf 16711606425) (lf 16711606425)) (node (lf 53332690034767) (lf 82472767504396) (lf 53332690034767) (lf 53332690034767)) (lf 3375425)) (node (node (lf 10671579287) (lf 981868290106933272) (lf 10671579287) (lf 10671579287)) (node (lf 175926222913568) (lf 136352327729216) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266394278) (lf 8560009908611962896406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 864774700399067160) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820312) (lf 1008905279020367900) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 1613893) (lf 119860458668122) (lf 1613893) (lf 1613893)) (node (lf 15973564586) (lf 127553416003606) (lf 15973564586) (lf 15973564586))) (node (node (lf 1155085) (lf 954862086109429812) (lf 1155085) (lf 1155085)) (node (lf 1908901) (lf 981884785868357686) (lf 1908901) (lf 1908901)) (node (lf 121509793849541) (lf 134700107087892) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130793) (lf 91270471270436) (lf 16712130793) (lf 16712130793))) (node (node (lf 7748434236364146507923) (lf 116561923440651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959840803) (lf 981883683269722164) (lf 3959840803) (lf 3959840803)) (node (lf 117112149942421) (lf 6493947543058389352456) (lf 117112149942421) (lf 117112149942421)) (node (lf 3490077) (lf 15972810822) (lf 3490077) (lf 3490077))) (node (node (lf 720660063086346376) (lf 7084360455804573614104) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916399648923) (lf 9150449853951027707962) (lf 103916399648923) (lf 103916399648923)) (node (lf 1008928926708908190) (lf 104463000387596) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 11542953995) (lf 2483101701) (lf 2483101701)) (node (lf 6644080675) (lf 954865381221548060) (lf 6644080675) (lf 6644080675)) (node (lf 56629748359235) (lf 136353669906516) (lf 56629748359235) (lf 56629748359235)) (node (lf 860241) (lf 111061009776666) (lf 860241) (lf 860241))) (node (node (lf 1302673) (lf 837769590141796363) (lf 1302673) (lf 1302673)) (node (lf 103915728511147) (lf 14631141466) (lf 103915728511147) (lf 103915728511147)) (node (lf 7449731147) (lf 1103486373450989606) (lf 7449731147) (lf 7449731147)) (node (lf 17248821441) (lf 11140644902) (lf 17248821441) (lf 17248821441))) (node (node (lf 117110136316053) (lf 981902375571374166) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170901) (lf 8486340043499488362550) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568553951382) (lf 6272640657369000624136) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3162411)) (node (node (lf 981871590588432522) (lf 7379535382582227583000) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1564735) (lf 9150593969139103825978) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 7010483405318030360596) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 117656804573212) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 109959619084316) (lf 11611185315) (lf 11611185315)) (node (lf 57729259986953) (lf 136354072559706) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023603) (lf 8560036935707285307424) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 100064014286859) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 7822257255745224917044) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573325) (lf 16443277380) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 114361021104176) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 1117015861950873696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819292311) (lf 963882482657837110) (lf 12819292311) (lf 12819292311)) (node (lf 999920078253867210) (lf 1044909887320539144) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408183)) (node (node (lf 4228128799) (lf 8265096191712208519192) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 9150539929242110165056) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 57731273252903) (lf 8781505944386189901844) (lf 57731273252903) (lf 57731273252903)) (lf 3424633))) (node (node (node (lf 9740205143287027277830) (lf 100067101294603) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12282355879) (lf 1035947767908483100) (lf 12282355879) (lf 12282355879)) (node (lf 1044949476249731208) (lf 1103478674856214536) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7986798679) (lf 8560172043696106668064) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 954868679756480523) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 963882482523619380) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 1103512766159634536) (lf 6107586627) (lf 6107586627)) (node (lf 3211543) (lf 8560289153779092930622) (lf 3211543) (lf 3211543))) (node (node (lf 18143619768329) (lf 837753097467166744) (lf 18143619768329) (lf 18143619768329)) (node (lf 2039989) (lf 123157516910646) (lf 2039989) (lf 2039989)) (node (lf 52232909938767) (lf 7453178237092054122508) (lf 52232909938767) (lf 52232909938767)) (lf 3522881)) (node (node (lf 14966579351) (lf 126454038577176) (lf 14966579351) (lf 14966579351)) (node (lf 12953559201) (lf 13691846728) (lf 12953559201) (lf 12953559201)) (node (lf 1108016365720846502) (lf 91269531746326) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100064618266635)))) (node (node (node (node (lf 1335431) (lf 112160386777099) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 98964502642716) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289283) (lf 15436709990) (lf 117111747289283) (lf 117111747289283)) (node (lf 8523735143) (lf 7010483408616565243930) (lf 8523735143) (lf 8523735143))) (node (node (lf 1206980094371930122) (lf 963869282075574283) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1044931881714614408) (lf 864793394579767354) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 121510062301325) (lf 1103509462121775126) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105565) (lf 107763145932836) (lf 2105565) (lf 2105565))) (node (node (lf 29139004465171) (lf 1671303) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550856883) (lf 126455917625396) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 7231844327605877866504) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244321) (lf 127556905664586) (lf 3244321) (lf 3244321))) (node (node (lf 32437539397651) (lf 98966247473176) (lf 32437539397651) (lf 32437539397651)) (node (lf 855787295844221098) (lf 13691732026) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332689952801) (lf 111060070252556) (lf 53332689952801) (lf 53332689952801)) (lf 3359063))) (node (node (node (lf 4630618117) (lf 100064618266652) (lf 4630618117) (lf 4630618117)) (node (lf 11476967587) (lf 1116994970222805020) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 9150566962934502342742) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 127553684439066) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 112162400952374) (lf 1433739) (lf 1433739)) (node (lf 103915728511141) (lf 16644407416) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 1103509463195516966) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 122056931524646) (lf 3195139) (lf 3195139))) (node (node (lf 954862087250813074) (lf 14362435670) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1499191) (lf 918839889314185270) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 93467615510536) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 18143888236565) (lf 7822284261949826400280) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956087) (lf 12483280954) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214430625952) (lf 87970862596116) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3514795))) (node (node (node (lf 188423) (lf 123151744991239) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 981901273039798300) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874249) (lf 136354475212896) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108019663920054450) (lf 96767761055776) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957257) (lf 954865381221548043) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 8486340042399976734772) (lf 4228243495) (lf 4228243495)) (node (lf 123709085556881) (lf 134705073340486) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195149) (lf 107764890763326) (lf 3195149) (lf 3195149))) (node (node (lf 118208171548823) (lf 15435874315) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653868811560468630) (lf 8265096208204882935862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 122054918258696) (lf 15101305051) (lf 15101305051)) (lf 3391803)) (node (node (lf 6375596059) (lf 954846692342661144) (lf 6375596059) (lf 6375596059)) (node (lf 864796144030826654) (lf 8265123235300205346880) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 108203214782563847118798918) (lf 111060607123476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539321))) (node (node (node (lf 13490069641) (lf 1409159) (lf 13490069641) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 1117015860944044060) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 1103492968507588616) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712130775) (lf 999887084515278880) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 1008911876090232843) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 8265096207105371308084) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 1044942872669372484) (lf 3326231) (lf 3326231))) (node (node (lf 1261025489527685128) (lf 963853888912588824) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 16711688345) (lf 136351656640566) (lf 16711688345) (lf 16711688345)) (node (lf 105784551419033653416149022) (lf 7010483400919983849484) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439)) (node (node (lf 18144022470681) (lf 1116976278928293912) (lf 18144022470681) (lf 18144022470681)) (node (lf 17248559265) (lf 119860189937736) (lf 17248559265) (lf 17248559265)) (node (lf 66527500755017) (lf 8560081966206000955414) (lf 66527500755017) (lf 66527500755017)) (lf 136348502523915))))) (node (node (node (node (node (lf 548869) (lf 94568201642008) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 819754091852234780) (lf 53328528777241) (lf 53328528777241)) (node (lf 5570617411) (lf 9150620998433449492552) (lf 5570617411) (lf 5570617411)) (node (lf 16712016073) (lf 107762206408726) (lf 16712016073) (lf 16712016073))) (node (node (lf 221195) (lf 819754091852234763) (lf 221195) (lf 221195)) (node (lf 15637815463) (lf 136347898544156) (lf 15637815463) (lf 15637815463)) (node (lf 13893198019) (lf 1103475376589717516) (lf 13893198019) (lf 13893198019)) (node (lf 1117028512710705334) (lf 8191291205416773091360) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 105562176995392) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 8043744285419708792884) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 5903624711100845686792) (lf 14698569875) (lf 14698569875)) (node (lf 3195163) (lf 13556596806) (lf 3195163) (lf 3195163))) (node (node (lf 88520954929289) (lf 1116976278524887064) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629418) (lf 918839889582620730) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025162959) (lf 8191075021639542636556) (lf 123710025162959) (lf 123710025162959)) (lf 3408201))) (node (node (node (lf 1335443) (lf 981868290710913048) (lf 1335443) (lf 1335443)) (node (lf 1008911880453079192) (lf 954863182198259740) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 954875284611965122) (lf 8265123246295321624660) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407076245678) (lf 8560009910810986151962) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 918813498284261508) (lf 12080734260) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11745468587) (lf 1116998272247857216) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 1103478676735262756) (lf 1695823) (lf 1695823)) (node (lf 140753864720572) (lf 93469628776486) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 29138736029701) (lf 963886877550231636) (lf 29138736029701) (lf 29138736029701)) (node (lf 6863008549520194945170) (lf 7084387493895012302902) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 47834326425623) (lf 8191075019440519381000) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227941) (lf 8781695136252470034526) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 7084369463003828371480) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559227) (lf 9150539925943575281722) (lf 12953559227) (lf 12953559227)) (node (lf 193520556703776) (lf 5903651739295679725588) (lf 193520556703776) (lf 193520556703776)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 105557411463179) (lf 10000343173) (lf 10000343173)) (node (lf 15235080355) (lf 1008911876090232860) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 136353804124246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1666396739890462770) (lf 8191093047033168429088) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 981884783385329718) (lf 1433759) (lf 1433759)) (node (lf 846773498580123788) (lf 7822239241346715402292) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040845519) (lf 1103503966308384816) (lf 16040845519) (lf 16040845519)) (node (lf 3318163) (lf 104465013653546) (lf 3318163) (lf 3318163))) (node (node (lf 30238247673875) (lf 14630469643) (lf 30238247673875) (lf 30238247673875)) (node (lf 11437512784544503578662) (lf 105565330604086) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 8560145008904202862600) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309873)) (node (node (lf 1279039888305635348) (lf 864774699795087384) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 96111964126363120197550110) (lf 900825487046672448) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007363) (lf 91269397528596) (lf 15504007363) (lf 15504007363)) (lf 3359091))) (node (node (node (lf 1368199) (lf 126452897726492) (lf 1368199) (lf 1368199)) (node (lf 10846928735012479320070) (lf 116556688949276) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 16644030584) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523817079) (lf 104464342564896) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 12482723851) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 8265006135112823734324) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 16443375696) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244303) (lf 1044939574134489150) (lf 3244303) (lf 3244303))) (node (node (lf 7895918115861830975622) (lf 1106046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711688375) (lf 8043744286519220420662) (lf 16711688375) (lf 16711688375)) (node (lf 14832804045) (lf 81373255860236) (lf 14832804045) (lf 14832804045)) (lf 3277119)) (node (node (lf 10805829783) (lf 8265123213309972791320) (lf 10805829783) (lf 10805829783)) (node (lf 175926223028256) (lf 9150593972437638709312) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526567) (lf 84672461881366) (lf 131407143526567) (lf 131407143526567)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819738704125280280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 954862082686615580) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235326147) (lf 14362968150) (lf 15235326147) (lf 15235326147)) (node (lf 15235375275) (lf 114359276273686) (lf 15235375275) (lf 15235375275))) (node (node (lf 1269899) (lf 864790088797028363) (lf 1269899) (lf 1269899)) (node (lf 11879620745) (lf 837769597792239670) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082885) (lf 1103503963892465676) (lf 114912724082885) (lf 114912724082885)) (node (lf 25233924214) (lf 127554087092256) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 13422911560) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 119858847760436) (lf 3557187603) (lf 3557187603)) (node (lf 1531270608053633044) (lf 675614715594063880) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3375389) (lf 1044949469739221062) (lf 3375389) (lf 3375389))) (node (node (lf 10805780629) (lf 11543969816) (lf 10805780629) (lf 10805780629)) (node (lf 11584834533905444192282) (lf 8265006138411358617658) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1008928926708973774) (lf 91268860657676) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3260747))) (node (node (node (lf 1089541) (lf 1116976279532273688) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 1116992771199516700) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 123159530176596) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449944145) (lf 96767358402586) (lf 7449944145) (lf 7449944145))) (node (node (lf 81605370723245044590002182) (lf 98964502642699) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550791339) (lf 14228488276) (lf 12550791339) (lf 12550791339)) (node (lf 7449747535) (lf 1103509463061299236) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884026638398) (lf 8560145025396877279270) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117108257235091) (lf 1117009264881107028) (lf 117108257235091) (lf 117108257235091)) (node (lf 169328347742228) (lf 7896044233139708969014) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104419007622332438) (lf 7453223270889304653832) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3227943)) (node (node (lf 120409073901723) (lf 8486322012608304431128) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559213) (lf 9150566947541339553850) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490593) (lf 7674539170375017906196) (lf 141302345490593) (lf 141302345490593)) (lf 3162463))) (node (node (node (lf 13221601413) (lf 116557292929052) (lf 13221601413) (lf 13221601413)) (node (lf 1351717) (lf 1008916274136809500) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 123159932829786) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007219) (lf 7674593220167616217120) (lf 2007219) (lf 2007219))) (node (node (lf 1187857) (lf 1035927978913873974) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8486322028001467220020) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 1103509464806129726) (lf 6510223433) (lf 6510223433)) (node (lf 3383707) (lf 107763951239216) (lf 3383707) (lf 3383707))) (node (node (lf 47832447000599) (lf 119855223881739) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388647) (lf 109963377180726) (lf 12282388647) (lf 12282388647)) (node (lf 122610379350171) (lf 8560172030501967134728) (lf 122610379350171) (lf 122610379350171)) (lf 3506485)) (node (node (lf 1302559) (lf 1008918476918358040) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 8043735284817523802176) (lf 106115691405471) (lf 106115691405471)) (node (lf 1892455) (lf 855765297758978068) (lf 1892455) (lf 1892455)) (lf 3252619))) (node (node (node (lf 9739988966106397196292) (lf 98967590330420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 117656200593436) (lf 11745419427) (lf 11745419427)) (node (lf 114362699776136) (lf 1103469878763061256) (lf 114362699776136) (lf 114362699776136)) (node (lf 8523800679) (lf 882793492593016864) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940553) (lf 102263037575179) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 864790092957876276) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 16443621486) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 122058542137406) (lf 3195157) (lf 3195157))) (node (node (lf 1253401) (lf 94568200765464) (lf 1253401) (lf 1253401)) (node (lf 1581237) (lf 119858981978166) (lf 1581237) (lf 1581237)) (node (lf 69825498701915) (lf 7010456379322219577356) (lf 69825498701915) (lf 69825498701915)) (lf 3408193)) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (node (lf 12953575613) (lf 12885934144) (lf 12953575613) (lf 12953575613)) (node (lf 1071984270166999206) (lf 90170020102166) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 864774695634010123) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 12080021532) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953868501719538221060) (lf 15034056800) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15168258218) (lf 130851950936086) (lf 15168258218) (lf 15168258218))) (node (node (lf 9887580933094851559428) (lf 954862082686615563) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1450121) (lf 12215222326) (lf 1450121) (lf 1450121)) (node (lf 112713566560397) (lf 16442884116) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018089) (lf 96768029491236) (lf 17249018089) (lf 17249018089))) (node (node (lf 1220629) (lf 117661435486294) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 123157382692916) (lf 12550840499) (lf 12550840499)) (node (lf 121510330671253) (lf 7010456377123196321800) (lf 121510330671253) (lf 121510330671253)) (node (lf 3522845) (lf 1044957166320730182) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 7822230218754297856024) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 864793391492759610) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926440472734) (lf 8560145011103226118156) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3424597))) (node (node (node (lf 4630585349) (lf 98965106622492) (lf 4630585349) (lf 4630585349)) (node (lf 2886000675) (lf 981886979388424220) (lf 2886000675) (lf 2886000675)) (node (lf 47834058006599) (lf 14228111444) (lf 47834058006599) (lf 47834058006599)) (node (lf 860209) (lf 114359544709146) (lf 860209) (lf 860209))) (node (node (lf 1433745) (lf 864791193073483830) (lf 1433745) (lf 1433745)) (node (lf 97318390292621) (lf 15033794656) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 134701315047462) (lf 6375989319) (lf 6375989319)) (node (lf 141303889002688) (lf 999890383050162214) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 117110136283269) (lf 1008923973335646294) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058197) (lf 9150422830154240180278) (lf 12685058197) (lf 12685058197)) (node (lf 135254360342678) (lf 747672309632122888) (lf 135254360342678) (lf 135254360342678)) (lf 3195179)) (node (node (lf 981886983952621706) (lf 7822257240352062128152) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 35738356244535) (lf 1008908579568877626) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714698912) (lf 7231844334202947633172) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 117653515763723) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056227) (lf 123158993305628) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874309) (lf 14630764634) (lf 57729796874309) (lf 57729796874309)) (node (lf 1859795) (lf 93469226123296) (lf 1859795) (lf 1859795))) (node (node (lf 5435957261) (lf 864793392096739386) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8043618184630142189620) (lf 3154468903) (lf 3154468903)) (node (lf 123709085573321) (lf 1103509465208782916) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260681) (lf 122057602613296) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279848181766) (lf 123154363039840) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282290327) (lf 13691699254) (lf 12282290327) (lf 12282290327)) (node (lf 999920078253867162) (lf 111059801817096) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424567)) (node (node (lf 6375612447) (lf 116558433779736) (lf 6375612447) (lf 6375612447)) (node (lf 864796144299327662) (lf 954868682575216704) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 56631493189671) (lf 107762072190996) (lf 56631493189671) (lf 56631493189671)) (lf 3449251))) (node (node (node (lf 10268778629) (lf 105564659515403) (lf 10268778629) (lf 10268778629)) (node (lf 15503581351) (lf 1117012562409111580) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1103486371437723656) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 909815090625691680) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674638256168252833928) (lf 963875882433953856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 13691682868) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 5460866824533992112136) (lf 14430150867) (lf 14430150867)) (node (lf 3227927) (lf 8781695118660283990078) (lf 3227927) (lf 3227927))) (node (node (lf 18143619751945) (lf 864774695634042904) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711590041) (lf 9150593966940080570422) (lf 16711590041) (lf 16711590041)) (node (lf 69825364451415) (lf 7674539165976971395084) (lf 69825364451415) (lf 69825364451415)) (lf 3547567)) (node (node (lf 14966841503) (lf 136349643374616) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 1117004871196672072) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908841) (lf 7453250300183650320406) (lf 1908841) (lf 1908841)) (lf 105562176487435)))) (node (node (node (node (lf 1597575) (lf 954846692946640920) (lf 1597575) (lf 1597575)) (node (lf 123705863905425) (lf 837769590141796380) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747322053) (lf 16644669560) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523735119) (lf 7231844337501482516506) (lf 8523735119) (lf 8523735119))) (node (node (lf 95117487743109) (lf 981883683873701940) (lf 95117487743109) (lf 95117487743109)) (node (lf 1400875) (lf 12483657786) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 1103503964831989786) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105533) (lf 11006427172) (lf 2105533) (lf 2105533))) (node (node (lf 46731190509587) (lf 1671179) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388643) (lf 136351522422836) (lf 12282388643) (lf 12282388643)) (node (lf 9003002017000365523092) (lf 720650711867850760) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3277089) (lf 122059750096976) (lf 3277089) (lf 3277089))) (node (node (lf 50029725442067) (lf 8486313005409049673752) (lf 50029725442067) (lf 50029725442067)) (node (lf 855787295844221082) (lf 112162669314106) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 193520556818512) (lf 114358605185036) (lf 193520556818512) (lf 193520556818512)) (lf 3408215))) (node (node (node (lf 2483200005) (lf 100059182235659) (lf 2483200005) (lf 2483200005)) (node (lf 12013838499) (lf 102263037575196) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 123159664394326) (lf 56630687948871) (lf 56630687948871)) (node (lf 974931) (lf 130852219371546) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 112162400288779) (lf 1695883) (lf 1695883)) (node (lf 103915728511117) (lf 1409150) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 1103503965905731626) (lf 14966989007) (lf 14966989007)) (node (lf 3219847) (lf 127554489745446) (lf 3219847) (lf 3219847))) (node (node (lf 7822230218758660702340) (lf 1035945571099918422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 30239992635415) (lf 7822284278442500816950) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905947) (lf 96766150443016) (lf 52232909905947) (lf 52232909905947)) (lf 3178801)) (node (node (lf 18143888236557) (lf 7896071238244798824472) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956079) (lf 1035930177333149754) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859683) (lf 8560009907512451268628) (lf 1859683) (lf 1859683)) (lf 3539297))) (node (node (node (lf 319495) (lf 123151744991243) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 1008922871206674460) (lf 12148056197) (lf 12148056197)) (node (lf 12101532530700077023300) (lf 15033417824) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2040053) (lf 8191147090228696973344) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 963872583899070522) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 9150422829054728552500) (lf 7449468967) (lf 7449468967)) (node (lf 123709085524113) (lf 134705744511046) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 8560172060188781084734) (lf 3244301) (lf 3244301))) (node (node (lf 118209782161559) (lf 15436177510) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953510069) (lf 116560447045686) (lf 12953510069) (lf 12953510069)) (node (lf 14832853205) (lf 127552476479496) (lf 14832853205) (lf 14832853205)) (lf 3440955)) (node (node (lf 4228112407) (lf 8043744270026546003992) (lf 4228112407) (lf 4228112407)) (node (lf 860289795624386718) (lf 119859653066816) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 108203214782563847118798886) (lf 114359142055956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075))) (node (node (node (lf 13490135177) (lf 1409035) (lf 13490135177) (lf 13490135177)) (node (lf 11879637157) (lf 123153758814236) (lf 11879637157) (lf 11879637157)) (node (lf 13893214411) (lf 16442785800) (lf 13893214411) (lf 13893214411)) (node (lf 16712130743) (lf 1044923081460072480) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 12886007872) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 116560312827956) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 630578719320277000) (lf 14698602707) (lf 14698602707)) (node (lf 3408153) (lf 114362363281476) (lf 3408153) (lf 3408153))) (node (node (lf 1261025489527668744) (lf 981868287690506264) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 2039961) (lf 12214845494) (lf 2039961) (lf 2039961)) (node (lf 105785658228184424395685918) (lf 7231844329804901122060) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227975)) (node (node (lf 35736342749213) (lf 105564659515420) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595480224) (lf 123158724870216) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032777) (lf 855766397270605846) (lf 8121032777) (lf 8121032777)) (lf 9060728843))))))
set_option maxRecDepth 524288 in
private def p30022 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec128474181be422a39bc7410e6d1d9e0ed805f068241422bac575204205642bc86fb0ed20f222bac5770aea1d9c1e4508b87c60bea844c1eb0b311d9637b8764a10f16542cb908589fe156a841c0f309c91da63d887688f231dac3c84097810a035401d8096a0871f3c39382528e67003c8218732a10303ec0b88152a0ff16e4274507d820e00b27a6c1e701991ba60248f4c84d3017c13440af8dd202ba82fc05f20bd41ee07a9079897e0332395c72b013541de50f83bd146541d63be86d0a0e706241ae5071844616e223cc40508f13f9e16b8fe6a0df024417180cca00b02bc8028154a0d7076c043906aa0db0d04004506b81fe0d0481050698062026a150c08705411bb637680ae8dc702bc37187df0da201ca833c05b02ea0552832c6e3015d418e7f48268a0c3063c09d47678ece02ba3e4c7e30f92191a807c05b201d01d606c805b00e9403e01a806e9fe305d406c82d10013016c80787b10e66099c00480051fe1403e02d86d90df6403a3b3c6e90f861d9a82fc0ff03b202241c28341034a414482ec6f70e113fd600780af1fea1af239ec7b10e79416e06584e88ef71f3c3bd5059847a0b1a3c2c76b0f091cae39580ae8dcb1b940574ff7815e3fdc0d25057a08a0fb282ad0250421414e81186dea0a303fc0a942a1870a0a82827c4f30ad61512826c2e707b5412e04482a0a0930eec1f250478fd21d763f1875ca08b1f543b850438f621b12820c4f11fb91b2e365879889d713ac2d0503f8cce1a327dac7e90f4f1f8c3d3475b9f6a1d6a3eac7d70fa91bae37580aea07b1e8c3de87ec8f2b1f8c3ca503b86160cb281cc0e704453f061f28fc10eb540de7e7832aa06b19c42b886aca0670c2c195503186220f041c4502f81ce3f823f2c7e70fca3f4a816c4c1019940ae26385948d8f0394363502983260fc40768222a04f0a8c0578ff50e6d1cd63ef87348e5f1f3c39750258e3a408e3e786d4a033017c80c502180ba02bc8028158a03f1f9c3ad501d86d20f5a80dcfcf0d190636023818ca03300cc03750179fa21a3236ec7e10db91afe044805f0d7d40563f08736a023017c8085001811a03ac05246bf846e1afc808478383a206fc05780990e571b8c3ef86da8d8f023402280a48d771cac39986bb0d8e1b443c190008dcf1b9c0575001a00201ca3bfc7cf0efd404e39987b10f05404611b82688d7f1cb435f87370545403e037800302a5403604b900b85f61b743a0c7e10e81402604984bd0199401e80280aea007400c05746f78f9e1bda802c6f70f9e1b9a801c6e91ed2054a3a3c6c70e8d400600384429fc302347f046f38fbe1bca7ffc05d006a03640ba806f1fc702bc7f186d08e171f0c3854ffd8efa1c627f6cfed0e553fee0ec81529ff31f7c39547078fc21c1a3bec7df0ef93fde3838ff58fc21b923c7c70b0f861e3a7f9c71904251cc608281648df31be43e187309fe3054c0378fef8de63fb63ef86d08ddf1c6c3f086ee9fd71b1c3994fe98e6602bc36386ea836f023c0db4fe7846e099a7f2c2fb015e1cfc7f1c7df0dc53f8602580a49e873cfc34541bb811e06ea1ecc6671e850f5e1ec80c707ad3e9e26785ff1f011d66330841f0ace1462366c6cd0eb1091e7d3875a848b0914123865c9fbf197c30086989fbb14343cc868f0d971b2c3ed4fcb9f723ece7e587e48f4b081c2d046cf9f661b3c3ad87a51fb70e2432285449fb306840e34fd78f320c2c365874f06593f5608b81949fa7199c3564f939f261d6a7e8c32d1f9f1f4c3a5c7e30e951b263ea86c91f9b1dc41f24fcb8d9e1f443474fc985ee0f927e3c1f707b6032c2cb4fc58c8a0cb27e1c6670d1d3f06367876c9f7f1e5c2864fbd8f761b2c3b983e69f7713c42a24fb98ce61ab27dbc20d07cd3ed63678fb38eda0f9a7d8c76d0ea71f9c3a94faf8f2a1f8c3db4fad84120f9a7d5c4f30a891d363a683e70d921dc27d4c7e51f4f1f9c3a44fa586120cb27d1c07f08e53e862b086a69f3f053c1a447cb8f96191a7cec7130f2f1f5c3cb4f9b8f4a1f9c38747038d961c0a7ccc7931f2f1f9c3d24f958f4a3e4e3f387d09f231b243ab83489f1f1e4c3cec7e70f393e363898f8b8fae1d327c4c6791f0f053c2964f858ca2192c35886989f071584242849e9f031a2c7bfc59f09d71f543eb87b889c3138405c84ea9efb19cc1de83469ef713bc2854f79847e08f41d14f77847a0ae41594f758302041409c4f73983e17e460e4f719ab211446a94f6f87560e8a7b6c0b5017216527b5c3af0d4d063603180ed031a02027b4c7c30df13d9e0f585949ecb02fc062802c848308fc120865c9ec703b40f3818704453d8626380cc9ebf15942504f5d8ca2195c29a47af8fbe1eba7adc565094908b605980c10451089e11680b5044d2a9e55383ab17293d6625f84e89eaf031c11443f787ee3d5607883049ea70ba431345398a72194c2994f518b6616c43534f4b8b5616a435345938126102c7a5458f8b2603242c74f4f83d616b425f85949e9b018c077846701013d2e24784bd09193d2612182b29e8f19347a2c5650d4d135e26b84df01993d0e3468f418d563cfe3e88f3d8fce1f9279dc66b0d1d3ce608981b49e6f19b43474f3589f613f40164f338c820caa798c311076e0e1a797c24305d609f2796c56b1e5713cc2a14c19899e3062794c43b08bd) (ReplayFast.packedGroup 6 0x19bc355519581e207a4066519381e207ac0665189847a0aca764ce7b1dc63b4476481e923113b261fc83f11d911f963f287d0a323019429c518f9e5e0a728c6d12f1e6d0d367da8544868b0d14320834c9b1b0b3c1688d8ca3171ac435341a583b203fc0d2518985ce0f5284ac0ff03b242540aa518781ba12a480242ed81220bb4066518581b601ba8c1c2e707b9460620186bd0da5401602e9004a2ff07640d2905d02a945f602a802c86070c0c1d780a1058d1cde16782fb0e6e412a8bdc2cf04660a8a8bcc4b90ba2110a803c1ed021a05b20abc1d3200e055a8bbcf8b0ee13f2e1e08fcaa2eb13bc28651738ae245c681a916f8b4245b63d887eca2d71acc35351698ac614628b3c4ff0aad050e08381b2827b050c00a813ca2cb13e43ac516385da0f728b0c4f90a3110c607584e6884f109c00c8430815303ac054515f8ade16828aec55f09f2146a8adc48521f9456618b83a28a9715dc2a5515789de1e54285515589f2147a8a9c3bb07154546342853aa29f13dc28e514d86120ef41a4514b89ee146a8a4c3ad0d4d451e3af8f8b207545161568f6ea2870ed41cf51418ac212142aa513f8d0a057c29a513d8ade151a7dfcfbf0f5144ee17683daa2731edc3dc87950faa143431f868ea26f08342d35135865a190434751338c6a169a898c3ab0d4d44be82283e6a25b04ac0e5512ba03e1c3a894c2ad0c25449e156839c871b0c2c1c65125a23a1c4a891c087010a448610481c8a23f413c3d4911d8faa1a3a1c7c31107820e3a88dc4f10a91446604680e70199445e2b0855aa22b013c053509f81e6427a889c40508aa44462219075a0ea01ca83cc1eb01e641e2887c6f30db544362e28610a2173b44884c44f1d9d441e02280a68b17162c27f8554a20b07b408681b2a207154479c45bb8b761a742db5101830a059282ac3e303aa415287fc1df0682054a87ec4ff0aba16042aa50fb820e07940d950f9836606dc0898554a1ef032c27250f59ea2089a879c1e90455423e2e6908ea1e3031c1114fe786823f9a877c4f70a311eee3dd87a90a853fb6118900f1fda099a876c231006a403c36990eb8e4a094a874c0e91fc1439e2d6822aa1cb0fcc35350e3830a04e2870c1f502c9437e17483049fe71bcc7f94fe780be1f1c37d8feb1fcd3d360328f4ca1bb03447f8c0311fe1436e06890d9806201ba86bc0cb09c543562b386a6a1a70e140ed81a4a1a30f7418e83a2879f0f3c0664f6183ee3d82867c627219b171430b50cb89ee1d62864c4010881431e082816ca18b0cf47f350c38426026436e871aa18341ac21650bf898e42827b0c2f51ec142f62e285f0a17740941094ff19fe201ba85cc30b070d410e82186de8df3159c28d426d8df209b285bcf690d8542d607387e0a16702dc05a83daa16307ec0ca50af805610aa856c02704c142ae18b8325027142a60fb9066a14f063c11150a584820982851c6630cbe0e02850c2f50c4d427e2d68228a13b07cc0828164a137042c3ac5099a04601ba84bc0eb093602a239cc233007e1ce284acfef00dd422e11987398e720a8a840c77507cd41ae207840d0cb941a60378fef1ff5419e17a83dca0cb07a411150638ea61d22809c7b10b3d1f5e06a803b0fad40363928fff8462094a7f8c6d30dba026239fc0d505a208c41338ff90e7e0bec1f08f628fcf05d47fd46d98db21d1c3a047e386c608aa3f0cf5109d11f7e80984428aeb078c2ba47d7810a4032395c0850e551f3e02f90628f07034c3c146bb80c21aea3e6c1d31ffd11e604584788f970b7483547c783a642023e2c1d320cd1f0e0e98ff08f83021483446bf85ae1afa039c05b00e501be02d806e80e3016c03841a5810e0692133c05f04cd026e042809a8547022415141a7810e069a0d4c0870351110e030844288f7022c23d444180c21102223c061088d1116030844484db017c136426b80be09aa0acc05d02b1055602e815482af01740ab415380ba054a04cc08501310276042809c8f7b197c84547bb8fae1f2a3d9c7d70f811e863eb87a08eaf1f5c3ab47018fae1c02388c7e30e211b063e786c08e4f1f3c39346f18f9e1bc23bbc7df20c91ae63ef86b88eeb1ddc3ba47638eee1d8a3a8c7770ea11c5e3bb87168e0b1ddc38247b18f7a1eea3d5c7bd0f551e8e3de87a28f331ef43cc47158f7a1c523c4c7c50f111b163f386c48ed71dac3d947298f621ca238fc7c30e3d1af63f086bc8ef31f843bc47258fc21c92323c7cd0c8d1b163e38646801f1b1400746c38d86003a360c6c1001d1af635e800e8d731ae4007505581b2016c82a4fe780be3f9a7fdc0ff00ba3fea848c1d1212140a60f49028a12719ec7ef4f7781223dda246c093091902a604680a88677198c19d427d80ce09f2159c09105653d260488f488d33197c34c451b8cc2146a0b2c06502c905ae032816a82db01940b6408180c60202053c08d014d029604680a481570234055416980ca05a20b3c06502cd148633085208a3b198428e45198cc2146228fc6610a3d3ce60478f38836b023c0da41b3811e06ca0dcc08f03713cbe0338f2ea0ab4154037473183ce01940c08730a123021c07e81bd0349423e2e5802ca11b126c27247438d6e1a9a36ac6d50f9e1d0c17d501981b640620c3c06503ce061c0b2508b8cfa1a6239cd0430e711d061698740a0a3)) (q (ReplayFast.packedGroup 6 0x176a3f9c5ad0b5616a48f888830fe633f619c801b002233e61bc81389107018c7a583f31a7d1fce1f082f70fe60ebc16547f380c6466c061801d05661fcc4418cf91a6200ec805809a99f3019c03182d1059e34d2441c0632336019c032805919fe33f46808cf91b1a074c2588fe490e708ec2fb844924c6497c914801b00223d2c19b9233075621be09c886f06fe0da4441887324cf19b480d8fa4a4a7018c69f523384761124931925f2452123c7a583370182050c06292650a2a445c2cc925324661822932c01b00220502931c01f00221984216487b89360b2c43d5261803600443318661027d47368e6903aa4bf1b944a85259818202cc0c78224a4971f4c858c74b1f493fc60338eb48eff3c3422e8f12847737646a584490476485c204c4531bbd08ee2248d4b089e114c11d8de1018a03046eb840722ba1662203c01f002210b21a1c0c50166139219fc1bf1fe108ee6f088990b02377c0318065003e00442d68dd71b4a36f40ca842902ea126c6838d671b6206fc4004239847608e4362400b8bb20b7c373877f088e002c204840720420d0c19f868b0d8a1f426a5c0631a151e0e031806521611b962cd84cf24961b92375c44d1a951b9622480c50166018c2748d588bb700ec3c141478cae194429b410390d20824482410185a2016437286eb24221af47f585db0bae040408182670d8a051c3e8868b105d493e21c8268a497493c2fb84cf2496496292ec2dd20d9496e14c8ed49e4709a419e8f22a4b3493c2678449244e0314059806709d23aec14a8ea1006a08c414c8ed501b60b4492b882f00de3fb41bc83690da23c8c7fc8268a4af019470780c1016605bc0ba82251d09495630e86a8a4a71a04916524f899e112406280b3249e13a4786525186e60502927c455099e112406280b309d23c822f9c74b065d17be2f986510bdd49362b3914aa4973dfc34852498892485a6b9cd731c4207046c04d73838606f46b952478c8a1904295524582ea3692921c6670d514906242861082af0d0416e8156a47f0f74771523d87e208aa8e9c2312421467e0ec919e9a0f030400d81b49a0b030c06083ef07b933ee8e9869099ef33ec6838cf7037e341267dccfb19fa07046894cfb838606f467d511182e21682006c74d2075001600680052221051e0a581471fe948ee368877d088148e603284531c1248de0ba8e7aa46b181c23952338cfa48b2915c0631ac217646a94f23818201947078f0d0682176477690671e45489e913922aa44b031406080650b2e48942ca52319bde34c40ba8e44a45f019c03280631a7237d40ba8e50a45b01948d4522b86f6019c75e80651c2648a406180c101660dfc1158e8d02ea0dac407834107ba3bba914c0631ab9489e06280c100ca165c2ca867d244b13fc29b4f278036004409d4f17818a02cc7d084e29d87030405982249d833c5c7608eb70ba23b0a78bcf271e2e174c78c4f278baa1764793522380ce19ec85e52218d5a404e80987eca43f0f9490ec7750fdd486e3a5832ca4330bdc14e48959f161ee2427c84f1129485e06280b309d148560949174800f1b5c3c084530882001c03852138c1a183c2f5521185a21f3a35dc6bb04d13ec67d883e6a41f195c32d824ca41b0eac1cf520b84621e3616f8268815b110c0568268808b01140728080804b006400f802500563cd428e477b8ef61e32904c6230b8a17aa903c497240b102c24645518aa206ea901c541035148060ec80ff02b147fe02e81e10dd547f605980b10816014c01641818302059a2c5c05308e610aa23ec56108fa162a8fdc5b52322135a8fcc0f30b7147d68fa91f7130604a453051f7824604ac4eb51f5933a285c0928afea3e70194031822103292256400881f0256202a427c895106e04a44274895824a048c44a4f9b9f3607228f8c3a70d4d47be27b86850cb93dae35a8f6a8c7f18fc32091c4a3db13e42d6855721f645728f5c1e905d947a624284a2a3cf1a1429851e5863604c419d51e38ade150a8f0c3bd07cd433604980912199477e3ce852ca3bb04948ba51db880a3fd28dbc0bf0162024c04691b6a3b313642de51d181260234012801323a1475e30d86aaa3ab181423851d38fa61d2c81d51d18946128426c842ca39f0cb48e6c7510fba1a3a8e5c30902460cb28e4c4f7237b1a0429b48998ac6452a429c3c107b120ee3e9874b2065208e278850c901b024c047855f23792016402883b101a04ac411483b824a048c44c4805900a20ec09488529f3f19e47cf4f8f8cf2053c092852d1f1e14328e3c4f10252471628691c3865a47063a8879aa37f023404882c6a37b13e42ad51bb811a02441645113811a024414682c68bc3178432e4d6f876235ba736c2091cd93e4625891129adf096c1644d639ac635ba1a4c66d069135f66e881c11b29358e6b18db5038235f270ecf910fd535be6b78e1c86930d2434786cd0fb945263319148a37338940e18d78a36f13a425051b58ade15128d9d0530f8146c6365850c9aef070c0de8d76a35f02fc05e8093012236a686786149adf36a40e18d6e9ac706f40df8d62a35b07046c251ab82be46a627b853684971a6c124c249049619728d3c7a70f6e16828d2c089059e1baa8d1c597016a139a8d0c05f04621ae28cfc0ff2009467616e81e30dcd466e06a80df19f946661188250a32f) (ReplayFast.packedGroup 6 0x1ba005d2491a960fcc0a5856900ca018c2ed8d3f1aa6344425b81e10a5233648c8806318fe17dc3fc80671a7201946888d5300b21a9c2d58f510d2e23dc692894112860be41f1800b07b133660a580631aa631fc2b48d4b0bb61a9c3588cfc90f70a5443d45db8d3e34042dc45ab8d6a1a9c1fa85b887e7018c1f98d0b07e6376422a82991bc510266a584091bb10fce0a585ab07e61a7c2b48449018a02cc680907e8b5716ac1f9434384760d0a2d5c14b0bb6112406280b300ca0a6427484e5051a1ac42d98cd919fa1b9422a849b1d1e385475285ab1b4533f60a58569232201940318d111abe14a467e4cd98166112406284e500c633646a94cfd8bfe250266cc06510e6126c74f8e7b1c12366c2d5c0d902ea16aa439cefb08b63c4a2edc5690892031405986a724c2498c0c788730b7213a42ed46e5889e115478245db8bb6114c2278efe8bb7336422c8cd2899715a48c8806500c634946ac8d110b3a14a449b445f80c6354a1f9c2f705320d0c11d8d8c8687018c7b88d5e8477114c22a8f2082971124372823b24be176c22f8453089e0d0c0a5844908a6113c1a18d3508aa132c3538d0107e521be00d8011076204e21f9c0c3018202cc03283f3051a0a647528e8f1c2a00d406c817503a601bc36b871f04260c141d582bf0286368c0df8e3c8b530a64782434399fe3c0c2d48efe8297176c22f823b24be132c805814b1a0216f20a5c23b24be176c22f900b089e019c0328d01029639c47038eb3221203640ba81d30f860b44836833d1a0a3b720a5c23b24be176c22f900b1a021154033806502963a3c75f8e151db203640ba81d30f860b44836833d1a0a3bc20a5c23b24be176c22f900b1a0211540338065003600440a58deb1bf637d419b829505a237bc437806500ce37d411880d90182016400d80110756050c09c8de702de021c0e8900f0da23fe49278776829708ec2ed8d0100ce052c7548e5d052a03640ba90ed1d2d052e11d85db1a021b9403380db02963944917829503a63a5401a806f0dae1c7c109821907c20f8c756834307560e4c67e8e2b037e363a1a1c0c30182019c0a183d51c560cf4834414b8bb6117c1a1848f093640340a5808b1b394036168848f029636146ce829509621f346c5414b85a2036c02c803101361b7c811872f00de05d414a8e450462220c0a58266a01711242278d3509961a9a69ad26319a9117e11d925f0bb6132c22f84491e1a336c22c8efb19fe34d222fd25f0bb63c4426580c100ce01942d485ad1c123ad473d8cdb01b205d40e9845f1e261a9c8058ed105a21f0c836833d1dc60fbc83386311e29402e1468e9f006a019c75a806f1fd340343694ee58ba6482a3c3c2d72021117e2ed80651c12497c78885ad1cf605d406c86e508be3bec01b806f00ca38242d68e7b03a605d406c80671d6a030c06086d70e3e08641f082991da21f0c1f1833d247d117e2fb80651c12497c2ed8f110b5a39ec0ba80d900ce3ad42648415052a117c74f8787006a08c4807874b0da61c9414c8ed10f863e941284ee18d0a46aa2d5d1b3201d132e2658d431b1a16ac7884d8d8efe0a647684d4388a611543fb85ab24b63c823fbcf2505323b5a265c449018a02cc033806500b2036c2658453089e11543fb87ff1e063c7c7098f25052a16cc2728ea31d1a126c01a81d3110636823ffc6b50186030403285af0b563a1470787c3067a0d041ee8eec8fef3af42d58eba89973fc42658f111d3e16ac14a877e899734ec35886b50996363411882d101b61f0c3fb87cd0ffa1ffc2ff903f1e7e3ee269dc0651c11132e35886b5099636346a189050bfe34ea6c6cf110b5e39ea6a1c6b50186030403283e31a860f7419e87c31c11350e77085ab1dc934ee4828907207e199c30f8f3f0d51176e92f823b00c6176c6a980631ee248a42248c7f1ab2357c22584ab1a9a33fc14a8d311a6a019c0318d390462357c0328d110186030402c86b50d6216bc14c8d251a7e074c07082d10fee35141ee833d04ce1cbc37387fd0ffe18cc1ec47f785a2074c02c834107c6099c3fb8fe89a6f1f9481f4d358b7a1a9c680c18f0036004419b813899ff007c00885170fe7159421445db8892031405985db09c90d0e22483428bb7497c11d92290b5a16a406180c100ce01940318059003600442ed87f310e6354c6888d391a4a34c46a681d3008611346af82991a7e0b4406f8f4b066e220c681849319fa355c09c8f6b0756022c25883691fca0f541f18d4491070b44118888299fb02cc00880a491071cac04d84390dbe1cbc134487380c631fa3f9c06318fe16b47a58cfd0672030c060801b002200740a0813922d205bc1b4910304c20ae41d582c107aa019c032806310e5176e92f823b245216b422480c100220074247849b24c63d2c19b87f30bb633fc13082b90756050c4414cff8036004409c488380c6030c060806700ca05bc1b483d510e7344469c8d251a06346c69e8d011a89176e11d925f2452123c24d844924c61fcc7a583370b5a030c06080b30036004443988830286494c18282b50272030c060806700c601640b7836907aa33fc69c8d251aae340c6988d1b0bb6351267fc06700ca018c6878d371a3e33fc68c8d3b1a8634060df905e8bb70b742ed4883818602cc1d5830524a521ce439806700c648622edc08b0962))) (q (q (ReplayFast.packedGroup 6 0x101e00480e307ee114c227811708923bfc2d884070b5f019429c80c5018216ba2d8c3f701c6114c2278eff0012045c22480c50182007c00885b10a523c7c2c8915d085916c600480e302e60fdc22a8453022e01940318937104a1a440ca87db03f61ec42d345afa2ba165221ac37f1281038e00480fb07ee045c224806500c616c40718d25032a074c21a84ab086e12c46ac81551aae1bd421486dd1a9a010440d85b70926340a21ac5b100c6002408b806501c606543f88d2500ce34e41fb8449086a0cf41a08d450fea16bc6af844d1a9a1ca468181c310011fd60318009022e01940ca83f70892356422584cf1a9a20a42048cd90b7916be0e9806700c634e406280b300b20a6469f82d101be02bc38f84e9018603042cd821907c20f7221ac7f103a6018c07d844900b2203c21a900301c2034c06f8d591a0634fc3948d4d089a0a646af443580ce018c69c82d11a7e0a646af836b0bfe20ba071c5b107ee00240318cfd0686356422584ab1a9a34ec3fa80e30b5e077c21a8d448b5f03ec0318059200602140458d031aae125c43d44358892018c1fb8cfd1ab2112c6a68d4b0812076468d84350b5d1fd603183f719fa356400480fb0b6212ac3fa80671a72030c060833d06820f746a24d4b87ee33f40318d59001203ec2d884ab1a9534ee03380631a720b4469d40e380c6038a6a5c0c101661fd411440e381c634ee14c8d3e8feb019c0318d3900b20fe41f88d3f1a8a0b44071834103be400c3f883650fe933f62d883f70012112406280b319fa13a2680c7b10ee533f607d80c10166018c00d80110b3616b48c88d5d03c212dc294845f0dfa1dac42a857d0a7a06d468d81c10a82340c6ab8493014d16c603183f700120304059816f02e234946808d4d0896356411181171d8616c42908cfc9a03018c00481711a4a05bc06080b31a020892682c6530cb60d72680c4490012018c0b88d2518fe102468083fd07ea1a9a680c063001205bc0b88d25018202cc11145af87ee018c6ac84ab1ee20d0c63f80671a72002407d86a705321a5c2d78d3f2322357416880e303c214a43fc8941128618cc810834107b133fe1a088c48e530314059908c8bb71ca4129445f83c214a40aa43f78bb6117c1fb8ed10012117c0198d3b02e6340467f8ff120321b4c39282951ffe3a7a67fc0b3002233fc0534429803e0044247859322ba10a2680cd3b02e6036c0198ff120321b4c36e809b1b351cbe11882d10fae02641f086df0e4e1cbc8cc826706520cf41c04cfd84420dbc42743f787ee0a6467e47e18fc2116422d8f0e8fc33be422e8efc87ef0a641fc8d0105ee07ec22480c3018202cc3bf87e1044605bc1fb83ab06d234123f0c0c501661f82682c06700ca38246cd8ec91d6a03443fd4d0190f60a6467fc77f093621ca67ec44924c6337c669c45b19a521ee0598011014d176e2ed8e7a8ff7077c92e47f3a0320b447f14393818603041c983d48f9b074c037c0d900dd1bae84c871c8bb7002422f8177022e01940318195105516de0e180d30131132e8c88940895b00e40e0812c893b04b43788708886b030400d83930365102600f80110ac61fca1fdc0670d0217c21f9c4510dd50dc61a087c280df05d485d806e867f0fec872414b8462099a005c61d077a465a004c0090892007c00d8011001615942b18429067e05041b9813a8017002c0048449018a02cc271849902960cfe0318d0b1bb2113c6eb414b8012112400580c50166138c34e86a10d4a3c5c683849d0ace1264264814b0ad2464403280630036004492c8f27028205bc1bb8371067e0fcc2948d11089e381a1f9c937124e21544a088f7227208242d3433f80c6354c73d8d9b1c66040606c833e801700240a5856900360044204800b24b2040422f8f0d1cf6116491c859d1df620a428b9250820315a40059259068615a48c8806700ca132c2298ebb1c1e3a140ba82f924b5002e00d80110b76158c8304009829615a48c8806700ca018c1f980090812002c22f84b7068634fc6ac8d111a72038c16885290ff20a548ff8d311fd608c4133833d068235140808cd90b69040606080b30996063c91e400b80161dfc7f8856900ca3c347688e09095a0b4414a8e9f0202496473d859d0ff61f32080c0c1016616d42db86b5214d002e2b4919100ce019425b823b08aa114c75d8e0f1daa0a540f0852901b60be475087f902de01ac1189257242216d421a8697020100261f9814b0ad2112406280b300ca016400592490012113c22a8d3519fa21ec6d28dfb1c0e38542ed80db052a3d446f784e51bd600d424d81d7110635b243dc44902960fcc00592490012113c22a8cfd1a6a15a48c8887b1bc63b642ed82f91ea205d4747487b8296002422483f300164924227845519fa34d42b49191018202cc43d8dcd05f205bc0ba85ab044636f243dc52903c211242278d350ad2464406280b300b2176c272887b2212036c17c806b02ea0a547388e9d216a220c6cc4cfd8ad2464406280b300ce01946e38df51d663afc2ed852919f900260338eb500ca38241f980091da133f643d84e48013052c00592490ad200240ba8dd919b639ec2ed8f5080130b4400580db029607849248569001241b419e8dd919b63b8c2ed86a719b3030c06086b507b90be625b805903c214a43fc80db05a21ddc80286d10006) (ReplayFast.packedGroup 6 0x4340da51258bee1a42884c68f1d931f4c3a587951d91441e8e0850ca20703cc2745101a24a3dc2876c74d1f493eb61da8faca18719bc92a50bb8cfa14c285ac67b0bd5429e149909f852e0b2a84cc12b02522622846c5f30fa541fe27891e28a17142c295844b0b3d41b601683250e5f140c32e47298e5e1ca2834c12b025225da830c56f1a6d417e8bb83eca0ab0fb4822868c9fbb13bc7ee504b824a4102823c65f22d54066063822aa0231f6c3ee87b10eea169c31c83ec8fcb1f94347500d87762eea805c571077608248b8500385fe0b2a7eec12b0cd63f727ffd24b1e6d3f46184812b1fa23cda7f9c6290d553fc63ea903e9fdb18748cb4fe383ca03324c0c129025626027e5c5d50b513ece00488909f1f081c4e04849801221227b8c209038d3d2603f81949e8704ac1048dbc9e4f07941144f2389761caa78bc30105953bf61e090311df3411c3554ec99f8a1432761cca30b3a33aa754c6731f953a9606990c28afb03642be400781ba001a74ac05f2339383e25f91a28e7b132439e44ad81fa12b2439c03b01350fce22a83f28dcb1b9443941dd83ba480a6c6c56123d135f62b191ec9a9719848f74d43806a466269dc2e7232934d62778f8e9a0f03fc8bf454b89e6152a150c2d90541117e0f8845e8b5f22642d74cfd8aca47420c0c1e70301336606d919a98d30ef47dc495581d6029a49bc1eb213d1f1e02e87c68f8303443e0480f862e203a2a8c1f10aa124b60f8910285d70bac7a44919871a239a43dc5d900090e360438089071920a626382ef01991b2e3658f3a904f24648ae89149023479c398480f87520e723ffc105002a00a4216924d08551fe632c85f08fef036c00247f582ee00cc82a47f3862e0ea41cf46bb81d602aa002c0050d751fc626387e783ee16523c6cd7d1c6115d62ba91ad1c491e162b1851a8eff19d4335867118d11dae2fd85ff18c51cf622987e08e5f08ec7b847298476357a37ecaf317f204ac528423b84761dfa35ecc030bf230022a8c1130aa11ae611882dd04cd177e07291068307011c08281830275170e27c85568b6f07c40a145b18cba41ac2d5c5c9005916a63338f430d5115f60ec81751fe61f9a22fc4c30aa61652214c5cb09061842204c03323090fde082835122010e4e15682c285f3187435587eb0eae1ecc1a386430bbd09ae392872c83c3013c0524121844a3dac11140e38bb21e32004c06508920fdc07181e108a6383c90b806500ce038c1fb800903c237d4224806308a6383c2278e0708aa385414c8dfb0e5235b40688c990066045c20481211c2616b41358f4b032a37ac14a81c302ee41546f7845f0afa3804397836b07250486224806503c2113c703806308a6383c3948d6d022e04840ca8deb038605dc400412188920784032844f1c0e102464c85690b560304059822300ca019c0f08df508aa38542278e07052a37bc1188569232211242298e0f053237ec16887291ada034408b84291c1a1014258808b006601640b790190da21ddc09081dd22ba341c6f341e180ca018c688412180b23fe413485cf08760be43fc86b906e604840f045a58ace147a223c4f10a1510d67d986a8880f1b2434843438a7a164218ad04b0e7a469217cc927087624b20f0c89b087622a2071c00907ee045c03380e308a605cc20381e106863aec17c91f305323b5406d901905a21b447fc82951d423fb41188f2285f3112420383f701c6114c22781e11dfe10240338ebb068600240b982f91e3e09ac2de925b00ce3aec0b980fb01b6406416886d10de63fe414a90ff1d423bb47f6823107e23c8a135c3f708a61ffc6a141e1880e0024071817307ee113c01980fb022e019c032806300b207840ca87f105f210d413588251132160440f8831104e13c428587931f2e150c2a284b1080a07640aa86f50dfa1c1c35e8785088e19bc2e182390d8a394418a909084d70024071817307ee018c08b806503c206543f88455089e019c02c843704d63acc2d48e71221203640e987f284d70fdc21b843b080e002407d80e302e6018c08b806503c2065417c84350fe211242278d3508aa019c02c87291e9616946c28e8f1ca2034414c8e5d20320b443688ff90eee054413545a580c6045c032819502e615f4683915d0b4a20441d4884e8b4b030400d8383036515f6031811700ca06544008575838606f46bc445f80c6045c03281950182006c8a491f103662044400884f22ba209c0d091b8886b11241fb844f0012045c78184290e52169217cc5690a52464441241e1880e11241fb80e3001205cc07d81170b5a464417c84290e52078441285290b490be620385ad23220024071817307ee115422780671d663c0c2d482f9221107860048117080e47cc2d6919103f6166c22483f701c605cc22a80fb00b210a439485a503c212dc294845f086a1fe447b86fd0ed61a442be857f0fba1dd41f383ed077a0efc1dd80db0ae916961fb8455001200cc0338f251d7a368478d87f7010a101480c86d123420a5475144358a5210d2203c00901c605cc1fb84070b4a15a42949191086a20922d2c3f7080e16c4071800902e6114c07d811700ce01940319227105e06540fd85a50f7e1dd492483431d760de448282991daa406436886f321fe0f9a2d8c9550b62489a203c449018a02cc27484068b6315a42949191126d)) (q (ReplayFast.packedGroup 6 0x485418591c2a6b708147ce5359808e02029abc6030d314d56095903aa6a70ec435353519fb24d3e7c6903aa25f44bc346534d86164d2e09191ce9f3b13c4092850d1f3a3f628bbd17726494d262b78fb8a4bb346c7188e2b24ba379a9a3c08d0126128a991c08f0126156a372c6e51a9a4c8c6af534582c214da9a1c28106b911e6259854108f14d06141835ca67f09c412653278bd219728b3c5690b7126961dd89a4989712f427141bb89f213f40dd4c4189de4bd261ecc41187a31425f9d32717e51dfe3bf8c4a8ddf16048b3412d8dde04b2794c4c91e514cf62c085b88e5f1a04397533b811e02441d152ef81264bba22fc59508be4ce60fb839e951f0ef41dd8a8ea66f12fc2cb5335876e2b42999c6530be14cc6843855885c70b8c1748612a59f02d4967532f876a0f620f6c1ed02cd4cb60f6810d02c94bbe205802ca48b4bbc6de92451a154cae07d8154a5df4bbc68881771bd54bbe0b881731a491046208848c8e9b1d3419547c9816a4bba29fc75d0f9214fc1c453299c5e0f8c71247c39d1e357c76c8e150f863afa8a6c67322994c9e5e083b717054c961dd83e6a64711346a95063a4b2418c8a653218d060c8432e4b4b966e2d2a594c3bb1651425e18c831b00590c8618f83209e83013c84b4321864200b277cc4bf09c52e563338f40886b199c21a4b4b972a0f045a54c3d8ae230f24abc957129a15ac4a1438b87763be41c5531f87760ef4597531d87760e1a98dc3b71375277e4ef89e70aee278298cc9ed13cb15ac4f253178d0e197298acb8907822cfa59bc3bd07762cda8a8c16322a14c4e5f0856f17cd4c46084810b0cb92dae3338b6aa61f02e4064822aa61b07a41ed530b86160c245985309907640fa983c3bb1fd9312e3348c4a879f2b141e08ad2879b0f341e753058022007c031842f08e14c0e29b90e10a614c063298518a5ff02dc05a83dc9f0f15dc7c352fda5661a2a97dc6b522914be62b48c68a5ef0ef41f24f8789e63e1a97ac671207a1aa25b5c6710ce62daa979c3bd210246727efc67b0d623f7a1a6c6710aee13cc1a686a8a5e31ac48ec52ef81721662976c4dd09aa0332975c1fb09d54af6340865d0b57171c2d545c98b924af2974c41d0a3d4b9e338814f18d240f681e852ca2871f4c3e887a71e7a450c2a251118fa61f443ed87950f3a1ec488847e58cce1f928e8d03523a21faa8efd1df0fa14b9612b825f00590c561678314a58f4b1c3a4479f865a1e7c29652e38ce213cc2bb834d0d59306e606857718354b86184812906594b7e30087bca2df45bc35649df8ade15c44ef52dd9f6e45de8bb832ca5b71d2c37f51a389a6468a96cc6070f794b5e2b585a0a38704a48e152d5809604fa969c309238d4b4605c85969e833d04347511f8cd6447a967c0c909c54b360888168a59703cc11592c98192139a888d175222214b2963cf970a894b162b890c2a2c70e8c8b1839ea4c704a493152c3876a3fb2960c4c90ad2167a95fc12910454af613985f0a5771a0c2f852b9841a0fb27bfcf7f0d1d46d627891b485f319cc17c52b7861219b41a347318e6214ca40cc00910314ad6956839ca567199c336866917012bc62678af0a5630e7c1d0809125594abe04780910741164605c85908b3b399c776859d1ddd4ab619183250059461e0459186a557032c2c852a98cce473a7e2cfc50a894a9e2b8901324854a963298698a43f487c35552a3a33a0ef490f52a1822e473a94fc5710b5116c601683230b6145862af9160a53b15c43d2479f8e961e7a85dc4f721754a6e3ee8f36a53308242d05297840e071a8f6c56f23d94a561de9034a527048c10290eca5232dc45f083bd18b131062bb856f18814a3e1069288a0ab082482a528d8aee30fa945c65907394a26275868ea50f157c27c851922ba4a16205928380a610aa940c6810cb949fe10491e0a4fb157c27c927b80aa014428f51439fa6065c8a146c98d921a3293cc3dd073949de7bf903ea4eb04a4286527382524422938c20921d949be33e865ca4db04944d150d1836a43441d045f38fa6048c2f9526ba3861442934c5710d513f263348ace8f470ed47e4450b8f621e8c3cc867109de15c4285510789de441c7d251218d06448281bd0371e6d498e8e19214a4c31e6c3828178a4bf186c8ce525b844216e292cc30906550f2e1d3831d07960e7a92bc12b2211013602680a6a4ab0bdc161512184f217c2884c63f221143b61de90ec87d31c5c3ba820907563dbc1ce8197076a44841f4809505ee0b1a929c6810bd5420684087eea1a306d486852518cce19bc631524f873a07bc0da524b8e221dba81bc309206d492604a9120a47f028c1634811902214e291ec4bd09d148e681d832d06122cca919c209245f08144f752198d0217d2801c3af2005485e1048e8ca4070684528508da11a1a3a8ffc62d07c93e3e7c78a48a3df03241ee507d8126146428d840b20f947b62b88c3aa3d31d7c8e8c667223946e61d79046a367041c09c50fba1f616e2441c0d5110546b626785a6a357002448851a58052006409f51a389b603328c5c65f2315415e82b868ea33b19cc1de86aaa3371a042985199848e42e27c9c3bb207e3e4c85c4fcfa0763f3c81f4ff18bf2430c7f887eaa32b195c3288530a30b3e947d486aaa2ff17fc34551718c3a17e41ec516b83da) (ReplayFast.packedGroup 6 0x40c46883091f4a1d2479e8f970d8a1aa479685bf0a17186c8884103a44e0314060859712a2063c1b281031d190f2e1168671022e03040338065003600447888ebd1c26149c8ef8139036a05bc71d8ffb0df63fac3f286b9211908b6338922700ce22ac44f84f31d7a477c4428837113e2544060801b036a38ec0d08889079608b21e3c951018a03042cb806700ca006c0088783244e211433883c711563c4475e8e130a4e477c4428139106e0d94116c22d242e22321e3c4f9027e25441e3922723561d6449043c78ce213e42af8557032e045c060806700ca006c0088f111d7a384c29391df0a16440409c81b302de0e0c8e787e5061e0b740ef90ff0eca0f1a285c06709f2157c2ab80c100ca006c0d9883d063a142c1ae484589f23ada3c1c78312a120567c681c68f0715c427c8009122e37fa265c7151ee10f7e90e9324827f205409f83df0996031429180c10b2e489c4b689510f06019c0328f111d7a384c78087ed0f624a644344815827e0f7c3c184cb244e031406180c100ce2504342868111a225ac4b683dd077a3b8c75685d90c4e3bca265c13f07be1e0c4a880c30182019c2b48815099619fc33d867d07ba0fd449f8943077a3b8c75686950baa3bc240ac3df12a2148c474813f07be1e0c1bf867f12a215c44698523018202cc032822b1c0a08340a78dea8f07254448292270cfa20521efc13f0f060f7c2b489512322205647b8571120d20067bd92650b4d1fde1db8e188f0720544a8820d041220044a883df0fee199440a8209108a0c248e781170f0522de0328063032921164a88569108a15c44354845908a21560328539118921163428854902b19944a890110d1d202e3ed87b10c72169a3fbc3df115a15a44a880650ae214e444d43df87be0da4332868f0fa23cf43fb880b115a31a4442480b8fee2544332868f0fb61ec494c83df027e0194031822d107a065418492a08fef0f7c09f866500ca018c44688b7061208b47ea91ce87bf254409f8665018a0304059806700c608ac1ef880b00122054422868511ee165c3fb4845827e1a241c0481587be0304405813f016608ac33289510d1e1f6c3d887a50012031406085230b2e019c03188450fef1f9421a82e1041a394c73e8d2720ae12e47e587f69017254409f8665102a1a3c3ed87b1253220023efc4b904621f7a1efc13f12a21994483928f106104fe332895107be24444058923027e0de47fe8943129a20c42798f3b223e1f4c3e887db032e1d2c3ce87b11f1214b42d088d302e20f2c81d88eca22311dc308413f87be248c40589511222199409f8ffd128644444188f3b0fb61ec43d2886aa2230d944698309254245727fec13f018a0f7c0608597124624441b180090fca194c41688bb0eb222f2416c06700ca3af41a08e128a170ed43f242118eba386209fc0c507be03042cb8923101625444888ffd04221a0c1b2806700ca018c00d8011027e3af47098d5d1e2237840b98fcb1059084649489390d121a1c2e783e10cca1a3c27787d30fa21f6c88887951e7a1e743d8850b22ea3dec7e992430a56167c2d0812b0802075425c82109ffb4dcc498421181c208447fe8442a6e7495c43553718342413a975c12b1f493ade004890b122f1d6448b4e1986160e22705ce0b10a9248e4a883df124624d440589110cca21541b183f50612382c8e749239222254479d87d30f2a0f7c0048dff0ae224d4405865310d638648ba89310eb2248a70cc117025645744984e0b8256045c8ae8926901724444a883df1136031406080650b2e22b42b88e191c163adc405814f06c6221275bc0671d6e019470587e506820d944424e1992a20f7c44d88ad0ae2031406085971222019c75e866500ce3f2c4548683110a477c2938e190bee17bc30d84349c33019470c86051f653f2e2ec8fcaa3bf1f941a091df1e7540968128070a4cb1054264846e9e03199435686a906821764468868312d5255e2278f00926b25444ab85710ade24d2702c8310ae22092488c37b122137fe4858571122524461ef836306f224444174df380ce01947028df30bb237fa488c95100122444332806712da23a434386050bde186c35487ed0f621e9443448e992da15c44a043f5918a15c446943df87ea0f7a1fec5670a310fd61fa800912190fd6865891c87bf19f4332895100ca018c00d8011232215a41ef88ab07fa0fd440543fd8cca0194031801b002249921efd1910ad21a04332895100ca018c00d801107be0ff4474882d24cb4a240fd8141032923a68c8856906f23fc4418481f86f2207a1fec95107be46442b4866500ca018c00d801102de0fd609f868f25d649121efc0c5018246442ca867d01660194031892f24ca0f7c417822524890f7e33e86850d0225ac8c886490caa0194031819507e20fd41fe886902560f7c1cf854f0d4d0f7e468896d0186030403388e907be40ec1e087491b8a373c79e85d9232d4dbe0328536a6db05c41f3536b845a06529b4c6050be14d9e2af86a6a36346c4345536586220edc1a351278756449a9b1d129055a4a2a399c2310e661ae2003c4ab000d4d7e0b8935ea5e31594978439387560e4a439c0d510e51bbe2ae86ee830304140c0488380c2220a0abc05f02ad4d8615c82608fbf17643ef80e2a6bf074c995519f810e467a82fd05f20754d762b185bca387)))) (q (q (q (ReplayFast.packedGroup 6 0x345e27b914b0a32014c4be4d1589ee44fa686c8990ac633fe029851899f30f04188838697e343ac39640a98926012c0544b93820e042c2ab494d97e22e4c1e08b4890f712e443d46ed81a201ca070c1d501c21bb2488cf31076e3f023a2c5670a411c8690e91e08e3f47e42da45538aa607040de8d7e8aa735c40e18e1e842f085c6b243efa17a189a1afcd671b6206fc6de421b9b5606fc6db42179b7206fc6d641d39b7e35a40df8db2825b070c0e08e26813b00ec82188728003158c3308f6b000101be38f874480032444096835f013a1ad42b181d30cc201bc872800080df07ec0698911025a0d7c04e816f0ac61ad42dc85bd00a6074c1f0859b0b2614f42a983ad03a2452410b81390e3603e438381a68003026435a81fb0b72166c0b7805301a60f848f886a7229216dc09c83ad004e074410b871b0e421c6436e8747012e00041f7806e813337ec0ba8d3e80030acc9b082cd00020262037cd3d006201bc6fc409d81a6074c1f0859b04361c6c36e809c8003021400080310eee34b42588d2e9297009c09c415581fe0552378d31102710d7e2b186b503f604b42dc810500a60614870835f02711bae12482b2825b24440fd86b50ac624c409685b9095b2534922433f83de0e6487c412d81a624440e9894b0a12166c1f0812d0dd607ec49886b504361c7437884ad0ac616e419f894d1a191bae2cd83e101a6252c01c81d302ee1bac10d4a43898648124dfc5630b71252e0fd86b5067e244468583e101a6074c2cd894b1b61253644c856303ea146c27e81669297074410b871b0dba00c404c49358a7a06d21f7c2cf05f5074e0e983ef0ac61ad433086a6875b346c0ba8de6867f158c2dc892d0a35074e2b186b503f616e40e181bf0ac6074c49a851a83a71ad40fd86610ac643941ff83a70b6e014c35a81fb0cc2158c19f8911037e43941ff83ad07c2074c67c493f9a36115471e41d38b3603e40828de703a605d468d41d381a602146f3805d03a6086438e871f20461bdc0aa893f086e38c471782d3015d24fe86c8d18800b1754002433f8ac61ad40fd893f0b72014c48883e10b3619848f885b722920cfc0df816f027204144a5433f8d6a158c06981bf03f624fc2dc866123e216dc8a486a700a60f842cd833f129a1b5c38f821903aa074c1f78de512fb0414871433f8d6a158c0698911037e07ec49f85b90cc247c42db86a707c2166c4be81d504321c843a3833f0e8234524bec3ef1a2d253601880709297034c68d8de70062074c0ba9025043124fe49f8784928702d406484e4927f07ec0e181bf0d6a158c2dc8935925a36c2498c8990d6a158c2dc81950a360d940fa8111822205b2491c015124524be1888388924f07c40d9473784661cda096c0fb0259248e014842a924300ac0148920825b074c0b881c3007204b410c4921864e41aa488c1fb0d6a158c1bc8910922f12fc2724913891e1392488c6e90b79241e35885bc83db04340f6490582d605a405a8015010123de47b820d041225f247bc9bf040e290a474c8e917d2271c1038a4c91d323a453f820513e523a610682091311237e25d84af0b3d227e02e805f0695226e24291168c3f187c2b986a8911b0614444c10502d122160f9816a908b04a490d46cb8d963dea41bc07d08e520c602a8260905b1ac43de482587520cea3fec1170f091f8e09a851c8f07196c32a85348f0318742fc88528ecf0bfc1c9476589161552371c5030a6d10c624984308d871ac434c4003810e00040018ff68b8719cc83145278ce638747dc44458806010c361444180b61b8a1f8c4b1080a11021e5c0eb097a124c053801909190f1e72f8e590a5237a2108c2110edd09b62af85c2845b036c039422b8ad216820b9c0651bd614a473d41538b8a44a2081c6711c3a40d202cc103018a03042cb895100ce019411680590cce3f0c3e88f3d045615c481a92291e223af47098de1105a0b742938fcb01f6077c0b98153047209b2115c059045a040c06280c10b2e226c115893522ba249c705910884570024033806500c63c4475e8e131aba378421a87e51f9612e422280fb03be05cc3c08f6902a901661168103018a03042cb806500c6016444d8941244e24d48ae892706fe20940948da5248a03040598067104a08ac09483f106ce374467f8dc680b32544033806500c601642b88671244e48a47888ebd1c2637843fe80330a4e05cc07d882f032a07ec1e3892f22ba252c2d087b70f6a1e9c79e82391e5a413c81a8405216e1d9a1e3c5270ce215c42d087b70f6a1e5479e82391ef640d420090b721fd08b6081806500c622b4116819503f60f1c1bf896c878f0024489894312a2018c79d87d30fb61e543d885a1126a45744008930845b250c4a880c1016601940318831248a07ec115837b12da3cec3e987db0f2a1ec490a893122ba24d42d04103827e006c0088103115a04e44a1811712a2019c032886b06fe25b433591cf1e760c1c18487dd11a61dd41b2835d1f5a241a081c01b0022050406280c10b2e04fc1e38935244e040c44d8941045a23141e581171fa642c43f443cb845a20b4462422d8cce045c03380650fca0ed41ae831d239a237a081c3c7126a489c06280c10b2e08b41e5894b018a03042cb9229244e02cc0328103105e384c0a7817511a21f8c746410389e625443389227022e) (ReplayFast.packedGroup 6 0x3e4606d8f908eff199c3bf51d98aca4762871c0d321c54f6e09c813d00a645820aac1d902a9353e0c88d4e9e1b013c20584970855244e25e89129ab335647868efaa7b3158c35885b4a7af4c948228fc2a44315c491053d58eae0d1a93bc571279948fe315927687370e6c91f92ac89d713ac79d53d38ade48829e8cf59097e02d42cb53cf8c3616a29e6c2090e414f2e09984230a394f2610685a0a18f0c447cf41118222431c28d53c7883614629e2c20526494f0e2b29130a783180c3de53bf8ac616d29becd15113213dc398525b8ac6496a786d37d1e194ef638f84e50b694eee1788f2f07394ee609581c6a76f130427453b58e5a1b7443953b397ae04ac52653b18c2e18449d7c2ef0c4d409e0449026902320442dd47318e6216e29d6c537020a4c0a9d5c14f06954ea60a792daa74f0ac412642f185e209f29d2c1a1040a0edc7ec912b125d1e962b787a487ef13dc8a5851900a610ac014840f0a6214dc0fa818502ca0fdc6a551d789fe450231ec5bf0c7a475c30953a3a662195c44d417d80ba016c0be483b90763f0a9d0cbd506da26f29cfc7ef0d594e761dd9034848b09e42f485e7048a0c9a8d8c4ef0cd646c29cdc1751a054e66091812914814996819832f024604a451a4fd39fa63f6e3f4875d0f4e3f6a8d2cdd11b9a36946858dbd06e2371a878c1b3037207c42aa4d2b80a646942164b01806200ec01e8d2a93b302dc878499f80a643024c2c98513b20494095899e93b327640918b008157039c055523b809e43025e3c6b523e11cde1db83c1178d0e1606f83e3070a1cda83ad265095648ea1f8d07507e1444604591109bd337a48424955809625529cbc0e7272b012c05352db824605e496d8fa4a727198c84b865c96834c7c5a051a78ade469c2a252078c2e0b2426292068ed730f463046bd8ed61af29c8c02b05660bbc214538f855a0eac164538d876e08147d64fa9a4b23ea48ce538b884a16929c4c69d0949417e102812320bd3f2e34f86a51f954e1e3338c56a70b00a400c8138a70704940948a14a7034e0452e812315f54e06092812914254dfe26c8f5aa6fb356422c8d52a6f71714304537986124d2a9bbc12b1fae14429bac66326a53afe20f874486833afc1a08e14a6e707dc2cb536f855a185a9b3cd8d083a4d8601685cd05624cc299cc13724fa2092998c4850c2d4cae34e849f2002128a4d8c107036926964d289b1077a0f044d9473386821cca993c627098a185a98dc47f2219209618b8824a63300d403986d10e6a45ea932c45324c945e6272856509d140b622a917885d303d417442678682099a2f3c5e7264d0ba6174902ca59f123c96752a183e605b2947c0f11e990b6604482d90dcd45f6835917ca50307d40b3526d806a499606e8072a4ab1754134505da28e38620d2d20120ba06922f0c5e30bc135666ac8d4d08a63bfa6acc44b089e3562806c07908e92efe4fc8a85186e2ef47ce8c56966b40345f64aa997a60eec5d2494d929a2efc1db8b8095432dfc5f783b717792a7654e8b4707822e4254ec3bd07762cca548c94d077a0eec59a4a8f951e2a4454e83c115512a3e5478a9b076e2a824d8c9a52636271a4d2c9a513612fce5a58bf2a4533cdc5bf4b45968a0f045c749a78756269a90ecc7507c631da90bcbd5149604ac57649dda13227728fdcf69088947e666f85d91979404602581409433013c3308a189edf014c0a04a19881640424d3cf6f03de0e724c2c98514c604a450c454f83e2153c0db49a5934a269a84cd09924da28727dfc4f11f7e150a598c3bb077a2cc28acc59522b203326a7c0ef26b12ca61de8b2897b72d945d483b717ad2eae5d58b6d076e2f6a521c4530896353a2a6c4571e19125624a854d1485477e00b802b0859476e1048fd8a39b13dc9404d6f89e204942864575811a02446b7435f8aea0d7a390c72118d145de049808d0941456605f80bb0126023c9985149811a024434f82c8a27f0c2c8bb47e18bee11543f051118962476a880c199033a3fd287fc31d267543ae048808f1ae70c747b742179ae6085a3fcc6550ff1439604980910c2d438e0df8212a1c31a743de50d98122023c1d49158924f00a42829117124e1552173c3ab056e0b9c1d181ef019942c615683ab072642be16480e9014d418e1d8825b058508461dd82112649413e82987c0932326444d5812b12e5411e0928a10a08717e458e501b8cda406c92c473f999232bc648873f197940f6324864d0b1a058c29a4f898d421a6c7c480cca04b0b441345011892e10ba713c47108e6389c7fec49b22293fee0ef932a9fef01fc2374fd58d421a6c7e5c21d0b1216e27e0c1f70b713eb6336912e9f1b197c3308c349f13161c8fd4f8194ca04a450d4f018cc217e46194eb78c92193429884bf08e5397e324864d26dd394e584812b14d9389e07580e508e5387e350869b09be087c2de49df93be4c644f94e1d8d060d72705c5c50c2538162b390469bff0edc79883e5053e49526fcd1171bd316dc2aa4de585523dba6dfc017215d36e606d900e9b6f045c8a54db383e24ce2687c05b1a1d36b6186832c9a1f01740308d0e9b570b3c05746d58daa403a6bfc15f0a6d35c633093669ad315bc9214d658cd615ac7c04d2f8ce240f43564d2d89de19c481a8571207934662ae81b48ef7100c23d877b0831)) (q (ReplayFast.packedGroup 6 0xb3497644a9896239ea1dcc0f7075616240db85690346000c1d883af0d4a1a8c0fd89d90b5a04841ed80cf01da039c07883b911d626ec5d88123077e066c2be88991bbe342c3c68d671b9a2ea401882d31f7e12a4395457d800603dc1d586a30d4a0ebc1d881a30b12048407383b91376048c09e84f71a1a3dd43f287510fba15f479b93f517811f961d58fa50afb0b9459c43bf838e1c4c3878f8b1f2e3f121dcc58913b20f6c2d681fb036e0ee45f189c70342048c9a781c6877307ec1dc93ff26a230b49bb84151eb630521dcc1fb09ee343444c81171eea0ee471881a11fae4fd462c43b99132045c1db935116e60b9634291a88347000c07b852307620eac1d786a50d46068c2b485890b0e06dc5778b151162268c57088af115a08147ce81a1160a3894686889913b216b40908139022e3dd48c983db1c6e033c07c93a51fb2379c7178e310e1e0b4c1dc8f97204212a42a341a3800603dc1d883ab075e1a9434f89db0b7206940fd81e703d21e0c7ae8aef162a268c5708f9d03422c147188d4b2669000e1d883ab075e000c50e8a0914161a941728a1b0346456409e42e58d4a1a7c4d041a391320dac0d141a58e3e41c20d1ca0914160eec1eb91f51ba1000e07b83b107560ebc54394030ad2000c1da83d703461f941b58a3c8347500c1d583b101ee2a1c2b481a327da0ebc1d5800307ae0dac54141a38d4a1a7ca018589075e0eac07b80032166088c2de83db05ea44ec4c1926509ee45a42c9861480070eac07b94030b1206dc2b4869f0d4a0ebc1d88a871306166c93085bd000613dc8b48d0d11321ba408b886f027200840828109034640ec3a487510e963cf480f87dd0ede3f0c0d293f5149506961dd8c6927d24c946a2857d1c01068e2918a330346399c71281a51bd5068e0d18d4502ea38020d1c3e3077a026450f907b0d0a0b941ae40038b1206dc2b48523027a459c0d18a371466210451a87f70402082c278850d1ba236c47df879b077e37643a884b1065a36b4001830f2221068e09e92650776068c6e8884d02ee20b414d8d44a2cf399c6de916707764e62930c3ab01ee500c2c481b70ad21a8c35283af07622a1c4c1852303f616b409080f1280e04f48b39265264a0eec3b68eed1d963cf431986aea2cf28dc51a87f722ce13c4286814524c1501e35284f71a1a22647ba9405a7ea46a43428380a8071a7c35186a50e3e16e4090935b83ce14e2932ca4514824e64581516794661fdc6d28dd11b6206961de81a4950f29e451f830b22ce299c6868899022e04e419681050ea21f748d486650cfa1a3c543453389ee14ca8b3d0991605456627b93f492e70dac4b949a1a7ae4fb40fd9166909b29dc4d08a65160628f20d1c6670d1e1f4c3a592650346456451a41a38cce1a3c3ee87750fa61d743a5830b077640ec8f493d727da41241c38b9502524e040d1820b0af20b54119884d204d44d63ca882293fb27f45e0935b18b13f5e1f3876f0ee21d2c3ea91349f032c549ad89a296073f5c41149db8d4a1a8c34f871f0b7207940904815a076081440a49a193423e040928123160526864ed89870256268287dd0fb113150061de83bb15854cd699a8ae0a7ff048c4ee53fd82460a9204dc0d30135443e887809aa7f703643fd5105876e24ba745c3bb076e28c2731c209264935fe6bf8e5b0c623a2a6bfc63b0c5e398a152c205227d03de152868509fe35fc07b453786a214da07bc3b1054a03dc882836b27f544161d582a50d0a13fc29b9105113547a68f493e8a7f747d460f8c0b22122bda9fbd34f27714fce09589bca7e304ac4bb533d947e2ea492b8bc0a64708341028a38a2b344243fbc7f7146a04a44ba47f78256048c4db44cb8ad20514293447d832e226a152c0f707620eac1d786a50d3e0a9423e8b5714b22f2c57b8c0b025649c48768c1703f64cf223ec47d090a13fc2aa855b21fa15a40cb87f7159a2d7c5168b3309962dd23fbcc690fd21d2c3ae903115b62e949758a3a88fb13fc5e98a4917222d1c574812b1136065c8a39030854b30845f784ff186e2a145de8b2116fe04ac44d9239032e1d2480f87f681ef13fc35283b127ea4fcc9fb847d0d4a0eac24084ff26460ec41d7869f0702452c9f8851921f6345c6f48191031e007412a8497091e14cc2c6915901ee0b1415280cca7f3028c09c53f387624fca9fbc3ab0d4a457408b869f21f60eac5ce93f7075e2f2c52c8c21227e082460b53f787622bda9fac67d1a2e14da9f9d15d09fe1a147708537020a4f6a133c231276a099a8acc2fd060245629f8c4ff2646452c87d9269245b04fc91653ef837a4c929f6c3bb0fc94fae524812b17a52a8661b925715092a7654e8aa0a2573dc489593e889974fa409584cb0ec143ee377858121f54fa61dd8e18a7cf2b6c5d28a3b24ae2eea8c2c3c123094f96878855aa7c70f0481a53e187823ee29efc66d0cce2db29becb6b0cf22e0a999cc3d18b149a609781330059438e0e890e2a39b158c9be42dd841a4f5a133c2dd04cd439e33892689487114452149278cc24732240c481124d24c60f590e68443088449852e98cae4cca936c45d24d9496e35a925aa1bf03d486f4f8d8ace4ba2780cf011f191bb601886ec886312f4218477f8d121dfa686c4f71a193ff60758ffca7bb158c290445f8986117a7c3c6711f0d) (ReplayFast.packedGroup 6 0x25e2cd80030b12161c2d6803900ba01c40b7852303a2036404b80ff1ada055437d86f71ed23fac38e86d70432047c6c982bd201e362a08fc3ab075e36e41f18d8b1b2a0ae414083d71b2243146c740ff8b5a000c02e80690072166c2c4858700e2025c0ca805b020205bc07b852307620eac1d7808d07960aec16082bf20223ff4075801b01f20334166811f01fe407402d80871c023bac7638e991dba05542018233006a42da08fc0871d8a3a5c7698ecf1bf608cc8fd815481ff03640e883e304321b5438e8def0dee055204bc3ab075e057c0c283d71ace374415d82c1057e0e12038c06902de03dc1d583af022e03f4019819500ca057c8d783d701fe06f406c80970e3a1c6c811870700e2424408c8d951dc63ff42278edc82333a2c08c8a4c81ff021c73d8e6703b6361402d83cb05760b0415f8ffd01d603341668e831cae391472e8e71080612c411980db1fe9025e0e881bd01b2084a02ec0390b5a000c0b7859b0a4603fc08f805d1ed2055404b411f8b36000c2d6803901fe03f4043816f01ee148c1d583af0e3a1c6c38c86f70e0e055408f81bd02ae057c0c583d71a06351415d90d31a79055e6888d6d07960b047fe8e0d1bde381c201803f23420a246fa405d8b36000c2d6803901fe05bc02e8097823e07440de821301be025c0c58d6d057e37ea08fcd25031637aa02ec73b01fa045c01c85ad0b12021c001816f0b3603dc29183ab075e01740a281d9032a047c0ab83cb05820afc7fe836905120f5c1dc8d0703323a0c72284451ce10666109821501be3a2c7654157832e0eac1d78d8506be084c06f8d93056a3644150904d1b29047e0ec8117032e05bc2cd811f1b0a0d7c10980df1b260ad415e8d910466362a08fc117028a06540ec816f0b360eac1d783cb05760b0415f8ffd06d20a241eb83b9023e39140fe8e96823f08cc1188ea681ff05bc07b8523023e055437b8f690e3a03fc0ab81911a060aec1608d3d046634c20abcd6705760b046e482331b8503fe0ab811f03b203fc02e808702de068c0c88dbd033207f606f82128347340c1e582c11ffa355c69884451a990666043819706be0f2c1608ffd1bba370c2228dd682af025c0c88d67057e373204bcd03057e34fa01cc00302de166c2918097037e07448718ea50e3a00e401886f702aa047e08f81850322344208fcda50316342a04bc5ad0a46166c04a819702de025c0aa8deb03160614692835f21b9025e04a819702de1bd40ab86dd03220a5c149835f1cba025c7224101800603dc1d883ab075e1a9468b84a90b261a7c8e685ad1132166c0c8810082330f0451041019ffa13dc0b78523023246f477083d7023e055c0aa8d11020237aa0abc6f71ed21c7436b90e321b6349208fc11d1a1e36146b68d9d1a0636546cd815501b212c437b87fb05b2363c7978d9082333ff42db8de71c4a38d46bc8d1b01a600c40458d1b02de148c7708e3307ae12c4718815707e238ac145893e80070ebc1d88119000504760ed81d91c01046635288991a1a04e408284f72809000e0cc800301ee0ec41d586a50d3e04f4a0185890b0e06dc0d18065023236c46ec808700c204742de835f1b7a0f2c15d82c1057e3ff40e88ddd1b92370c6e68dd70962101416782330086037c8808314823b01841d581b71b6201941d786a50d4627642d681211ec644641ed8ddf019e03c4685878d1ace12ac6e6803103b60b4c3954119875606dc1d8813d075e06741d681a11c6604640fd89d9223215f41ed878c823301841d583b1033a0eb40d08805036e04f41d786a50d3e16f41af83cb05760b0415f80eb019a0b347128e351c5e38b471480df007e08cc08e81fd0232444208ec061023a26544cb81ff023e444208ec061025604744de81ff22210eb69c089d3025626620d1c3ab01ee500c2c481b7076204f400183af0d4a1a7c0d190b307b644ec11182f50b7a0d7c1e5861483470eac07b94030b1206dc2c383b1027a066400183af0d4a1a8c34f81a30b7a07ec09080cf01da039c078878d075a15f60ce83bb0afa048c9f9457d95ca26547ce8ae2833b06743fb8992875b36c46d28dcd1bbe342c6b381db00ba0b4c018872b095637620d1c3ab01ee06dc1d8813d1e9e0d7c04683cb05760b0415f8ffd01d6068c06683ad05e618521d6c3ad077238946f38e311c5a3f9c71543b9810e06f407e8deb1cce3a0c7228e711ca20174201803f0e650eb66de8db11ba20e166e18dc9070a37320d1c13d00c6019c42791a4833b048c0928ad483330ebc352869f033216e49ad81a48333068c00180f70a460ec41d583af0d4a1a7c2c481b7077216f42be8199033a27b40d083ad095204f49ff8db0895313dc8b443ad8dd23ff468d835f1af2014c09c80f9020a379c3e286f50dba1f020cec20502462f8c0d08db1027a13dc8b48d0d0dd204e408283ac833315f4352869f077216f41d580f70b1206dc0d180030a460ec41d78e25010e06840ce819917c627b40918dbd207604f43a784f722d2345c38185931ffa37ac0bf8e831b0a0344254905f0fca408419e83b7108115f6352869f077216f407b83ab0b1206dc0d1800307620ebc5cb89bb176208140918e251b7a066c09e84f722d2164c3748ffd1d0634946c280d1006212a42be484187ae399a3f2c2cd05a60f6c733457d91e223b44758b9f0e56))) (q (q (ReplayFast.packedGroup 6 0x2e4407b83ab0006069c07f82c1146e0b3c991897505b61f4c3a5832d06123b8450f42db9f8628fa167c2cf239e199c51f42cf8c821a3c3ed87b122be28fa160c1a701fe083e104820f046f0fb482b876f0c82486a107c6370412202c34841b796522e6a0d3c0ff000603dc1d883ab075e069c0db820f15b22b4c56b823715aa082416783e7231a1dcc56187b105823452167cee115860ef457042c18ad24a6211bc209227208da107c00307622c5c0d380f707620ebc1078ae504124f5c58a420f836e069c00180f707620ebc07f81a1041e082416082cf15c6208c7cc8fba859f0ebc1d880ff0006069c0db80f7041e0b0410482cf1dc22b141e08aee859f0ebc1d881a7012e2bba160c2090581083e7ec87130e2e1c543cb87bf0ee6208c10785a1058315bc577420f9cc60f9c1f683b7058215a410742c185823454568420f8c72168a0dbc1a7000603dc1d883af01fe0eac0db89931332266c4ca81a11ee21c543b98e63134506de1d883af000603dc1d581b715b22b4c56b9323041e1ee411b420f8756000c1d881b7075e2b4c99180f715ae03fc3ea87010f2e1a3c0bc88230cd2051456a91c915b906de0d3800301ee0ec41d780ff036e2b9c58682051fb21c543b99325163506de0d380f707620ebc07f81b715ca0b7458a41b7840e3f6438987170faa1efc8998690820304046d341a781ee0ec45098003142a0eac50483af1416148c0d38a07076e0c4479b918d06921f4c3ed87dd041a083c3ae87b10eea3cc449783e5059e467c2b684cd0b3d069e0d383b1075628241d78a0b27ae28720d3c3b1000628541d78a0b041a0da44b841018372044c0db40ff85ae069c07b83b101fe040416d83ad142504061d88003034e0b5c07f82fb02020ebc571899705ba2c1216dc3b10006069c16b80ff05f603dc08083af062a26544b882db1f010c560d383b100060b5c07f82fb02020ebc0928a0b05b6287217dcafd2706266a07fc36901fd0b0658283bb0582025a07fc1a701fe0ec450382d7158e03dc56483af00062b1456582090202068427891a715a106de0db81f122a1080e190802d0b9a352a096c12d1b1206f46bd41a7834e0ebc101850927d5080e16b83af17a6069e0d3811701fe1a948a5812b16be069c08b86a522960da48fb41d18776084a0d3c1010616000c07b81a70406217453f83bb0cce4f5c9f68fc30af220ec8f481d10fa61f743ae853f0eea0e1c11a9049059e037c813420381ee000c08081a705b62a120d3c30b10b2216c5388a7907764f5c9f68fc30ae647a4101820f0fa61f7407e81a70eba1dd438583871b56412216dc56f27d9040608b86a52296040211bd15f15c104061d883ab15b60eac3fb83b101fe0da408040ff81fe08dc28483ab0d120ec49f340ff8d4a0eac11b811701fe452c51a40ff8d4a0ebc1d583b1046e0b643368117000603dc8a58ba31742082416d868d046e0ec41d582fb0ade03fa17dc6a5075e0eac1d8823705b218d42d187bf0eea18dc1f642db846e000c1d583af07621a9416c8ba304121f743ba91e101fd0b6608b8a3315a604ac8a58b88846f0ec41d7823705b20b6c0958ae885b70ebc52442d9800603dc1d78237022e0ec41d586a522960cf45e88bcf148201bc98a856f012d0b5e3528db6846f0c443368523076e3cdc8c683490fa61f449af875d0ea61bd411b8f30859b0edc336876f0fa60f9431b868c846f0d1c80a82d7046e0a8a160cafd0ade2bea15fc6f326bd0af6262848c854343b47d281fb0e9216e479e92f880732b7c01c8a3c8467068410842198b12454210ac1a1185604ac589421387ce411481f41fda132277453381231609068e0108138833f0a7c705419ba70e405a0ccc5b90312079c0d24157834204ac9fb41558c4a443208fc1a1258e40ea08ecb2725d62b4a069c5f708e5025e0d08fd2800f4e845768be1242e2c0a001c00706d2000a01cc12b174d001e00186a50d3e00e42de821f03f616d42c38569075603dc7e581b702de148c1d883af07ae063c0c481931132025c069811d1b62342c6d28ddf02aa3da40038dd8823b03fc39081019586287c0958b2c81ff2b8451f812b1751034e2b4852301a6040407f83b71c623bb47008d4502aa3da40038ee282030eec9928e311dda38046a2876f0eda021c07e811d01ba1d7479e86af0d5a12bc320900505b60e1a07fcad1146204ac5b240d39b62374408c83bb076e06845b94097836e025c03780d314422b145a18b3f02562c0a069c3c11c623bb46e88d45006603741e08311212a149a04bc1b7171228cc46b88db15a62e3409580cd1b62342c6d28ddf1f7e0b340cf819b230d01be5f18aef17ae4ecc581405d823241da01cc00306d20eac07b80031f9606dc01c805d057e35e415e8e29007605bc2cd83af07ae38c40378e2503aa3a94069835f030a0644141925c80df000c1d7806e80bb000c1b48003075603dc7e581b7007238bc2cd83af07ae38c402e932900df24dc037405d8a460b4c0b7805d1c4a063c0c481931b62379c68d84091fde3fea02ec1d500b901c612a825d005900e6001869f0d4a00e42dc806f831214e202ec0df05f601bc10c4039807216b42c38589010e0404001816f0b3603dc1d8805d00b601c404b8d851b7a0f2c15d82c1057e40447fe8e831cae391472e80f91ce208cc01a91811b71) (ReplayFast.packedGroup 6 0x44a2160c5cd0556184a132c3ab055a0b1a10ac1b10a0e0452107c0911051046605a80c909d1017602e8119147d080e9468c5e83ff172c2e6926883c33e0c9609140834f198486a419d874e0e720abcf371e7e467208ec14f142104068408fec81ff15442db854f0a3503de25081e1093d0376127903281370aac2e6933e812b0aac126403d890a443201cc4fd0271001e27e93f8800700e400180ff1505000e00180ff01ee00e4003819d075600f45da86a5012a30c4167811705b5025662881a102564d543a4874f203e1c5410a403d81ee00e407f8c55012a068401e4095833a02540958007041203fc07b803907564ee43898f8b0f2e208c9aa8bae812b001c10480ff01ee00e41d5809518562e9c0d083ab01fe00e40038ba705ba067204ac00701fe03dc01c819d0d4a00f404a8209013606845b8914b076e045c006409ba296045c89582471705025601e800701fe03dc01c819d0d4a3b8404a89eb1b6e0bea04ac209024604041a4403d875600e407f8bba8073001c0ce800301ee0ec41d583af0d4a456401e809500720dfc113813d01360dac06e8101165a4a4c5d4410182460bea06ec13d044e3d0a04dc69f06fe4b64104809b01ba04ac08e89b513520684080411d89e2082428687950f6e46b206ec37f06d626aa04dc2090612026c16089b6813713c409591c48073025401e86a507560ec401c9159000e06741bf80dd13060c2410691c714c628d433b83b701363edc96e874d0eba1dc40938f310eae4d94132908a81bb03741b58a2681bb25cc8e3830b06d6287a04dc20d0ede080a04ac007007a03dc35283ab076245640ce8095146e0c2c52e837f12fe04a496e83b706d628aa04ac6a507560ec48ac8007033a000c07b809517420dfc1b583ad041d02561d886a522b20dfc09e819d025600f40038209075e000c1138dbc807b03dc00183ab0762001c0ce803d189d01be1bf89e6807b1a948ac803d14722e8c095836b26160b5c196403d807a297c581837f130100f60d0803d00de048c1bf89d480df091c5ae836d102a275201ec1a10a4613c4095815726aa07fc3a4874f1f2e407c38a8799223615149f4912d0a1e12cc01e809b0afe1ebc36d4007833a03fc00180f707620eac1d786a5000e2e3c5ee8a4717ce06848ac8bd126aa04ac27887490e9e3e5c38a8799223644b42878477012a10542518bc8800f03dc1d78bdf075e03fc5f680070d4a0ec48ac83af17a5001e0ce80ff01ee0ec41d583af000e01bc55381a1149501be1d783ab07620674352806f06fe41a4581406f8a460b64411879b0f2a1c143db806f13664b4c06e406f86da0472003c5090a461a9403786ff0f6e069c19e80dd02de0db40038aa681bb0c543cd87170ea241a481d832f146603744d94315a57e4fc441141a78a1204741858b03238e069c90b411d94660b6408e82d7a382208a0d3c12b06fe25da037c5090f2a1e9c41191b500de0b620cec00301ee0ec41d583af0d4a069c8ac819d15c62b945058ae715a608ac1bf89948457081c7ce419d8d4a0eac1d881a722b2000c07b83af04560dfc0ce42c183420b020cec227027a267416b8205033a36f216bc99d040a2c3c7ce8afe84570ec450b41898312089a0d3c3b101fe2c7a01cc0ff000603dc1d8822b00722c6458981a70ade2c920d3c3b101fe08ac1d5803915be069c07b8b1303420ebc5768003163208243678adf15da0eec5924039875e03fc1158bed075608ac07f8bbb05ae00e400180ff01ee08ac0d382cf04120c541a4d13f18b10c560d380f7000603fc115803905ae0b3c17dd34f23b50b3e62881a1048e2ddc77082ce848f3e94123910485af00e400180ff01ee08ac0d383ab05f60b5c5da8baf174e082489a87b722be27f217dc039000603fc07b822b034e0eac16b8bb5175e2e9c10491350ede0f9c99e8369166d0b5e81d87490e9e1d2c80f87150ede08540d08c511cc6316210ad3e91ee2318201cc00301fe03dc11581a707620eac352811702560b6c10482d70072085416ec21118710b6e8a58c30859f40ec3a78715245e3f62160c3b70eb64412107c30b13a6309c5ad83b725b9069e07f80f70d3e069c9e08a76834f03fc541836b034d080e51a932514cd069e34f83af07560ec400180ff034e080c10782c114362824503897125be0edc1068a0d07ce1dcc3d891ac85831a7c1d783ab000603fc101820f0d4a069c1158a3d145e261c18583b725a64b746db8a6484571a7c9e0420f8d024d5c53e420381fe0dfc54141a7a782292a07fc1a701fe083c81d87510fba080c2ff86908407069c10780ff000603dc1d886a505820b3c81d874f0f620b7416d82fb062a43bc8a590cb09ee289443282031306083411591e6840748b420d8423025e080a18ad03b0e961dbc51183151f6e3b844bc43158776295217dd03b0e961dbc3a787151cc6476c62b42db834e03fc10782cf20761d3c38a82c101ee0bec8ed82da85f703fc0d3910914c10b7681d875125350b6e884903b0e961dbc52e8e6318590b3e0d380ff075e44245e18bd321960ebc5e542c1834e083c07f800301ee0ebc5f28a7b189e068481d8749203e4fa462f420f8756000c5d982cf058203fc0d383ab2212083c51a42cf85820eac0d380ff075e44245c440dd840e05fc0bc81c7039a169c06e8035221e4802160c3af0756)) (q (ReplayFast.packedGroup 6 0xb2400c0b721ed1fee17e830101991fde05b8f568fcb079c0b547df817203241114099813239722dbc6790b6d1f561db820d1f62431a3e2c66104e616bc12243858cae4482004c0090709083e004820e8833002420c42dd80120b7218ac009062907fe00481fe80e3002403847c1801249a21cdc009073516ae00485aa8f73002495e47af80124e4a3cfc00920111e5e004917c85d3002417442e780120b9a3c6c0091f111d9600493208eb70024836474d80124ad239ec00925dd0f3600483cc8e77002484b473380124bb2190c00906411c7600491a28e370024972471980124ab2383c009256116c600485b08e03002483e46fb801247aa37ac00920dd1bce004919285db002417646eb801234ea36bc00920f119de0048f60819b002406644d78012135a016c009005916be0048f348a9b02cc89444178ad613aa006c205024600321aac35511090fe687c855887131f4c3ae920307110e661d5854c867f0ab4945936e85f700249b384251b19088617180e9060904fe09f8399113504fe24293310c2a171485f40d3a282195c2b0848526620cfc2ac40c580120b743b2802c81830024215889b03624d82059c009211d019e004825725ca172c17d40659f7a169a031c1e504450076004808d202200b479a801b883a0ff2008d3970272426c09e400981820dec00486d70036004433b8139003a1b5c00480c105fe201a02cc401082d007e20087de803b0304032806307f24912004c0090de619dc069801f0166016472f806308e2019c14e80c509ce007424c813e803f018c238801f00221364217806308e2019c14e801d0cc2158c09fc13f106100264b085f70cee030400486d7109e1bac1b18221114603041b1868d0fa61d2c7d288c8801319dc06986d70036004409c85af00b2158c00484650a411b5e1bc80c081a7034c33bc36f0181088633686690c0a233a069c8a301a603041b188c881a7258406986f2827f03047b5813e81a719b406987d30e9621848e592eb1f4a045c1108ebf103619dc09f4221903e0302069c06301a61a32004c89900c6030411085630dea030400488191f66242c36b836311751b5e33586d68deb4bec06046f3a3561bae060800906f20d8c1b788191176224433686d7a6f22122061c0c306751b5632d851a8d9f15cc19d4677a3e603022dbc14f06121e7a2b9c65b0f0910d62af915487f71b0c329878487eb3fe4368822c82e714f424640c38cb6147a060c009121a0fec060860512b503062b980670bde05cc47f80c50186030403283ef24461a0c34083dd07ea20bc4b688d112820ef40a78e0087eb05cc91180c300ce17bc06283ef0d060e0434086830ca6259c06180c107ba019c2f7861b11fe10d40ab8b950ad20fd446283bb12a215dc45988c7101e157430685548ae7256c1fdc3fb0b9e05cc47f80c501860304313882b12ce0dac46483dd077a04046f981750ae50fee1fd89608aff0c24931457d9dee3ac42ea8ee887f717e42e780c50186259c3138ff10c3a0fec2b49191127115ce0338063245634e20b9c36902e50fee2b985a882e70024486891d07f60194031837302e617dc0ca8063003600440a0841f08e105ce1b9837f02e615f408b89610cda1a343e9874b1f4a228a2bec8b707f705cc06080b303f6063c11483fb22ba1e1432d80c1003606d41bf857d12c215fc2fc895a8aff23fc7d683b5076e21f490688e48afb195c329806726d10fee1fd8928827f04fc0328059244a14e22a8c5291bf50fae68083ea87f70dcc0b983fb0a12004400d81410cda23fc06080b300ca018c0ca81fb045215442be85f70d1a3eb43e983bd0e963e94456457d80c615f22a8c50900c615442db812b0afe22a22dbc06310ce15fe302857d88e61364982455191fe15442fc8fad077a21aa2a8c8ff025617e47d683bd11590fee0b983fb06fe21a447f8373115604ac7d287491e7a002c4b643fb8a120194031801b00220dfc4b583730c0a4c140a0847309b24daa0b9c57f07f615a442a817300c615421fdc17300c60fec462837f11a215462a8857d08e5154633585f70d1a15442bec4d9117915463e9879500c611bc20a8f7b1182107c45e43fb91a615fc03281470aa23fc446741738afa0fec4a888ff107a08241bf88d102e613aa2bfc37f11a115f61fd88ff12a2019403188c510aa15a40ca9227022e23442be88c122724a6441e457d826a48b21fdc95100ca07ec2be88c510aa051c2b4922711a24a2433485a1119e1ee41fd87d5224915f60c781fb12a2148c2be88d106ee01622bec0631e761f4c3ed87950f624b5c463915d100223022bcd2410cae45022b9c0650adb3c542948e1686bf0d7c700455180ce0fec90c85f7279d153e15883a28a9b0ab48a283a10cb20c740fb9067225114fe27c8f388a1f3d4c30941c18382356c4ab8f0e899b184430b82ef0dd5070639e8a431aa906fe26681c1037e36ea266cd67037a360a257ca7114d615dc53f444580060b0a20cc08f1fc5102662a856f18b9100e226854c87e33c14789844b1e410fb6042808b1ae90f6e0d092e287730eac1ce43ad8dea1de420c43878cd64f7a1c2cf350a3d0d7e77785291dc50d266f68e0307c637f218ad2690a390bee32e82dd8a0e141401641998aba1ac427f867d0b02066429a42db8b7a07ac2da42d982aa4ec2167d36f098a) (ReplayFast.packedGroup 6 0x11c23b5cc3d0ed64ccc2b58c4c960b15ac6084afd8ece300a569cad31b3d2bee77684591db92bd634093ac95db171442a4ae389c2109c57148558e5e215401649278b8a249a157c2af08312b9e014842c95c707045534ae19a7e3b542298ed095bf35b49cd8d8486833bc41a087c295bb482c13482d11db52b6632d84fb10d60cea56bc5af0a392b56343879695a7114c6cd49cf899e273a568c56709452b2e39b85ee93971d9c4e54ac389ca13042f74aa78ece2fda551d3270c251fce05c93b085df0d543f942b385de0aca54ac6130c2a024c0594a939d1e357c0ba8e14952334c475084531d3d2a1e029842c94ff124462543f387e634e2538cd391d6a114c75d4a638052006409d43f39d66113c75a4225816e031c11241c187e6070252fc4bf0b7129566238c550aee319a526c231276a4092523c729034e1382521c7c90b75290616d9038947f01fc26c846e94734fa49f7903a946b40bc05284dd0b79268e1d5933b13461f02519c3b7220a06f47d64a3195d229249758bd2944b0eac4d1c32305520e8c4d389b084b34f744d182590d9d288e8ce8a218c5a4bda50fc207154526f683493991379287654988231529286e6f18d5f02ee3a3a50ac5af0552483a4f3c9e724663e3c5f243198cb60c62509c66b26f921a64068868867f0eac19f44818ac21202498c0f312610fb604383ec941b13ec7c64a09a40e184a1cdc67d07ed0e561ca839a93fb018488842e7811a0b9a441c03b1105001622a800493db114c83a49eb8cda4de217dc80d05f521ee2b08df885bf0b7c43d474da55e1d324f3ca491306083453d49dd935a048c51649c78756271a4edc599034927560508f1693a7006c43549c7934e49e24ddce011bde37ec6fa8d1105a609ae1188d4304d609a24dbca9d1de126d634084f7260526ce4d191688f73198c27b88991a1a04c43dc49ab84ae097c19c881893530c5c33190c1133e097c4124319863221ac9c5873a9347108c20d886b0b5e1e124d0c14f2299266e0b4888909fa1e124ccc5f91501265e0959174932b081c2d34993a35e17dc32985c90b5d26064fc89ad077a27024bcc85d16bd25d60f7906692e70f5c11381f892e316bc4b68139005a106c004496d8a364f1c3e0494d95222532123c117048d25ae3368fc8842b0c9410a4967a75a452a4b0cbcd076e2e7a4adc65b06364c0a4abc1f703e614e21c4c5810711236e46d82c28ecf1a243b347e1919e45721f9c7e107e6352422b8d5092a313dc2b3801b0f82452a4a0cc570ad6312216ec6670d5506b616e81ad222d24fe7ff8b7e927304149404929818e4aaa48ec0b90609243e988813a921b0284250490b8a06239247fc5af0a3123c616e855491db02dc06584e691d70cac57a48e58d0a4d1246dc04d058d235e2b89298845302e4064822890d34574434916091a7231c07b48d18aba1a9a2fec5fd18c9080e1018c4e919f13e42af93e5020e156a464c6570aa9231e05a92d084f74aec13d88bc918b108c02b48c1914600b245ec6610b5e1d9245dd1570fd122de1e883d3019922ce00182c88fe707b43f9470191461c02435c13710d522c62b388ad0a36146420e87c0915b159c27d85af0f82109429048ab8b2e07c42ad45c78ac6195c2e388a3085645a2454c49f24761282451ccff0a352246333856f1efd22160fb80cc90df041c0dc485d86c617e442e836913ea21bc5f58c650cce202a43ec363178521be2fc885d150121ae098802c90170814405486988361f02433c32923ea4422432c3bb10c33f0c3ee8775172a18d631883e48c5318d431492a690bb17dc13c85c5257521661d5936290ab14043dc483b820e04ea3b3c7671082025c55586bd121e0e9c17f8bf5055a0e4c0a985c50c2e0c0c12e862309060f343a64767812e210442a8aab15e620ec3e9874b169e0c24195824f0ecd2156602883b012e2aac3e88f3d055a215440792c31801215615681530c364cbc4074841812e2d3c60288411786212631b8629254521065e183bd07b2186c30e88079802054c55546c987b218b4364473187824d242b781a11fb5000644c84a9022e00021c4c4f70ac61cc444c4001838e00040e542cd8aca16f204bc097180503fe1e08f3d203e03fc7dc4103829e040a07fc569125e065c136409797322d3c60283c10712212452882cd012e2ff427c855f01fe2ffc8e88bfb17ea452c2428de881ff157c27c86b521f6201c92d80ff1082156a04bc3c10cc2025c2b78bff1556213e2b18f6a859b29441c48af3169e30145cc884917864a4c4e482cd09f2157c8ae812f27ca21062429286859b2104818875d059921360de9030833f067c85c484998062e644248c050cce2d3c57986fd230a18a47e7484998060e261c4884d173230143338c05169e0f0442487e91fe521361c48b99180a40fc3e988498eba2d3c8188cf9032e0a7c9d18bf487130dbc1c4483d8aca4dd21c4c389180a20f46014841a4062ff241ec1b70c522e521c4cc03107606dc5cc8b4f17fa0c441c4483b8d1a40fc3368b528e6f188c31280cc836f06dc39b8b3a8f9b00d43e64737836e1cdc5c241b7836e0edc5948b52905f38046a281751ccd20ae10292da90533e6c2a4481f840e4ea240dd15d17f920662d7851a902b2e4c9ed480b8c6e415a403cc0314a22fec4e48af30cd64d32402c1152716))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc2b190d913562092117c36f06ea076442089b706de0c4c13580c506ea21040ec83730cc60ea441289a904b61a0417787291ea249144c740c586de17141ba884103b209ac1b9866306720cd419b822f0ac604dc098892702d20c4c28a865d0e523ff419883d70b56433416482cb1e963d44155828301ea03145b945ab8b561336266829c8b57171413982eb0bd21cf430c4331862607641ba836f10821ca47fe8339271e0cc414184cda1be17ba198c339062607641178663066a04dc28a81310b8a197414e82730bd21cf4308431386de0dd442081d90dc909365db86e4845f0dbc1b981d9176e0dd4372884083b30a2c14a829904d60dbc1ba837306261334367833107622ab43c284fd09f6195c32986cf076222644cd85630a4245744128425037217d4866802d045e093430683d7151e35147568ecb1d3237447008eeb1c623b8c06d803505a203ec0ec89fc899b209404b83d7153a13342138b1a899b20942e383310cb2195432d8097153a0f5c2e78663099a0b2c58d8ffd167d13362d584cc8b8f2094331833b07620f5c04b8a9d0b9e17142d5910d0566178c00b90c1163516ae04b8a9d07ae3ab47658e9905a208c413493b51b2a124c7868afa86270dbc2d5837506e609ac14a828b066a0cdc14c83130e5a171c8728741049a0aac55647418ac6198c56c886b11fe178420586108e5b025c09b85cf0cc60ca42e290d5219a16cc12682ab0e8214542f0910d092e123c396474187fa4cac329860d0be916ae1b7837506e609ac14c829505160c4c19b83350b551b8610287208b672b644e945ab826e479486c85ab0ac60e4c9d3886b11fe10745564313976e0c4c1eb8097153a2c6a189c337066a198c194831307262af2189c5f707260c4c5564347a5fe2e5c2724313872621045db85650d4e356426485b30626012c8004313872621045928bb7022e36341a3883b22c6073c1898b011b1600d46814347872600540178b27039e0c4e18983f3068e442c2278d9911063a721a3cd311a7e220c68143138d221f443a987d90f121f4c3ca8461131e48c456f809910e61b7c3708a1d0e4e1d1c3368d4304a239441898741068d261e4f8898684d70dbc1b9822706ea09ac35e860913ce3a3a4ddd2e90a3509ae1b7837506e609ac14989bb148d26de1eb85ff136d291e11383d7153a2c624ddc6b707520c5c4128047010202d48b18107016a06d46b8883a84d70dbc55389bb06e6089c13586a515e909ae1b78aa706ea09ac4dd80970d6e291a553c3a9137609ac1ba836f0d6e2b8c5238aa695c70ea41ba836f0d6e069a4ddc26b06ea0dbc1b989bb012e2dc41eb8227153a2d746a28e67176e273e0bb8dd093770dd41358ae306de1adc33183a90d4e26ec24c872915f926ee3728afc84d7173c1ba836f06e60a6414a828b137609ac1c986b70cc6173c4e7826b044e20945db83a9062e1a9c7d08b37173e4bfc5cb91791556089c5db89e708b339c474284591a492e7e592839f1a8a38047338107036a05d408c8afb13952cde5db83b516a20e7c08381b502323562135c32907ae2a747568ecb1d323514168826a939f1adc4e783a9034d273e1138567139e2bd619b914b0a36457427e8ac102d249124e7c5670d6e198c35349bb852a0a641b7837509c226ec2138b37139e2b761c98aac939f0f5c54e8afa93772e7c556829505160a641ba836f06e60e4c11391e509c2173c19483d7012e2a7456e8169137635147768e6702ea273a56ec68115ba256c19d4add89ee2bd2396ca9114e208c456e872d0e4a4144569cad31a052ede5318a86976b0124040411183ce04425d8c2db044616f25d7c13713652a562e68a949757231c1fc430585c60c1247fc13711fd2c6e58d8edc975343045d48426970f4c9c137824c967b0f5c4db4b2b96560f041de8b8696572cac1dd8b3c975310b43288b62974f187454248d3a66e234a5d1c22922052e8691e84a295830f5c5604a95952a02ca5cfc3b115592e6e2c080c496e30f5c4d28b711de12e5e06591ee8a0314049374b939866187461b4b8f8ba617447554b8b8c0642d25bbcee31dda11447784b63a72225021dbcbb717d20edc5bc4b41816e02e431347938f262eaa532c6730d564f543f5479396820f0498f8b8a8807100c28887931e7a319c35586a925224c4c2b7919d16ed100e6188a65185615bc61c43f187e2100c77f84511df529966188a6517aa30e49e68b62971b182435e8ef6971342bc1614b2d97b64c541dd83bd16592a5604880bd15290ace30b82b30c212e1660c8bf695731adc55c4b839de23b2c31d8eec95672acc6334973840e08145f3486f911221bc2c78972936716bc4d94b7390de07e4331886b0b962b2c98b49f193e208244e24b718bfe27da5a8c841178a2d441de8c0896bb3b746a2845b1de12d4e2b2918a968718243944b3f9dda35142298ee296771af43048ef0923b032c48e4afb95f6351259bc84117ed2b064d28ac085f70bec5564b29818e02d41824b27836a458a592d32d213a0e7a58dcd45089e3b8a58cc9e71ccd2b062c789df1ddd2ae60d38aac8457263c54f8aaf156a2adc1158a02956717e46324a9995662ae454c8ac10cf2488258ac6590caa4da2589c65115452a562e58a951eca189a4a0c4830c2d130e261861488eb01f423a4203840647b44a04b0d8836) (ReplayFast.packedGroup 6 0x97c12b836f06e60ea418b81f921b20dd4331855d042a019c5cd8686844317e44fa880b17d50256959868f012a08ac55740c5818a2af20fcd32d22c607cc1cf40c58d6e2afc06281f925661a3c3e88f3d044208ae4c78125140508866148b931ad230ba0dcc0c304422ab418b83a906e60dbc0dc4221957e198c1d4837506de1adc08b8033157a07e6959868f018a02520dcc4d901ae20ec8b1839f074602d40648db30df616ea06bc05300964dfa04ac7d11e7a1f4c3ca8094818b3e84556409595762a940058a1c806700cc12d80c30c0a025414182891c4e093204ac03304b602541d8833b162a030a019c0c3012a00cc556860506e60dd41b78663083e159c86593dd086a147c86686b7044e163c32984fd21aa05a41d483d7037207e406286250e6e1c7423a40c58b8a184c17585ec80672ab413b862506de03141eb80950b9e030c224822101ae0a4c1469189151e3ab46e88ecb1a8a3b1c01983f50f0d08862e2860504e60a241598471091e11ca06bc0c3012a03141b7860506e6035c26c84cd0d8e119c6c6822a81af17145b190cd05920dbc1eb860506ea0dcc117873b06761a7c352822100fa0a5c36384a5082a0c4c06b4221853a0884250848504d50b2630283730cc61a044ad872f0b9217c438d802d05121084713805684ef03142e280c30c0a184c17585ee84d70a7459482e31eaa05ac1669245158108be210900c83b30e740c183dc818b03145564183873a07bc1d140c586e6198c2e28317012a209412f90d904ae2154177828d05260ea4061860506de0dd4062813b89b211ca062c6b7044e3e84922858f13be3c9431b8ed6812b030c11780c506ea0ce419a8337012a177c14b813a81af173c7718eed1b2a3a647658ead0956021406b91af046248440e78aca812b0dbc331841f0ace0b2424f84a5219a120c04a86c6818b08bc14b8339018a177c09dc24d15590316061822f00f20dcc09d80210cc6171448786810ca620ec0c1828900fa18141ba836f113609ac26484d90bde2b2c113858f10de186c0fc80c5076a07645ca8a9883b323a40ec426b8cc60dcc2e280c3045e01e448786531076226c09d80210d021994144829700fa0cdc19a860506de0dd413584150bde2b2c30d883b022e09dc1eb8313170509de1cf8db3076a40a42dd8403172a23a462f8c49082e315a135c0c30c0a11b2117c33506721714061860506de198c117827704d604c409b91d50836145432e85ab219a025604a886a8593136435b90d484d709dc19b80c306e60dd41b7866314c609ac02982c886272cb43c986cb17e508be19b83350672030c1b9837506de198c86c826b00a608bc15b8a6304ee0b2621784d909321d0a15bc41b10d508be2e2822e84ef030c302847284d7475406141d998be01945f740c386ea030c35e860906e60dbc194827703b2011414b8293051220941eb824d04d6012454780811dce3a6c6cb8ecd1d5e2d0411893b501c62e32135c3d7151e3a6c6e98d971d9a3abc76f80410462094612887270dbe21ca0ecc36f06ea030c13b81d904b620941eb8a9d167507661b78375018609dc0ec82c906260adc1998257018609ac1ba866321b20c6c213892311322b5218dd0d90aca135424793b1135619444d4431396862bf2164c825056f0f5c16441d981860dcc1ba836f03b20dd406182fa84ef0dd4061860904d60dcc1b7866306720cd419b8277008a0a5c023818d1a9e020405880b525fe076415b8bb70a2a479405985bb0cba1a1c1658581164e2a3c5bb42b78c120fc213bc337066a0ce41ba80c30c120dcc1b7827705063cbc15b804b20c607640529001168207047868614856f3cbc30482c703b21b945db805323ca1ca415b8dbf068e4eec164ca8f16750ade2478a950c2d09de19a833906ea030c35e860906de0a7413b90e9056e0bf44e38b3c84ef0dd4061860906720a7419b837306de09dc9c782c9012e0aac1898bb700a6479454a873d0c224ec4260872886274e3c04b82fb8c121b9213bc60903b21b945db805323ca2a5418280f50e5107664e5876716a22f146048c0714a6081408040c381860a4c14b8373053609ac1ba836f008a0764126c3b1059507660ec8825012e0f5c54e8ef10bfe2af20ecc0450cc6011c0c68335066e353c04080b1016a07640a1824d175214543dc85bb0f92233c44d9286849b0fc404b41d9a2c620ec4d8810705f502562e282730129030e06181d904d60c4c13b8ffd049a096c1d890cd05920b2c155828301ea1b3c2d98ac2862707641ba83130dca025a189c5c504d6030c2b190d9062e14844d588ff045f09cc9d340c5862e43642e2825b072644a41568301134e1cda061c0c506de08bc1eb837501862a7413586630b8a09dc189842709323ff42478617053e0cc412d83b105960cec7a882f70cb60c6c8788d63147a28bc4888a4a866317148ef82b286270dbc11783d706ea030c6018a9d03b22d7213bc3750186300c0ec8728849b0dd40618abc845f0dd406180c5104a096c55e40c586ea0dcc0ec80c3049a300a061c26b018a08bc2b9836f06ea09ac062822f10820c4c0ec856301861ca42b185c50f0a45744dd86530b260a0413b85eb24120cec1d882eb219d030e2e284350a3e194c2f88273050209dc06183b1219a48241758ad70c26433c02b81c109261042189c26b018a)) (q (ReplayFast.packedGroup 6 0x439a12bc31d224d09261248b888137095404d420f8ace095c56841f1a2824904998889b118e07c41074271890a3e0c26993b10cae226c8a081f1266d01de18e827080af01dc02b47599c16185c311841080af028c099842500ad00e63ac80391d7d1e8e2d7896c800f00cc20f87591d7e4dfc51f80068f0f0124216477b8b9a0d8212cc2590c211d96241802c8e8f414c3764741a65a14d2214c4290c260ac4016472d9dce1764757471d8ace22b44b6462587560ab428586250c7e1c72110c22124821d8c30d872c8183283427c84352716030238ec32500e1142e1d582ad07264e3c31f808d01461c643a68b9701d112069c7872701461c62062d19d018a31a20ecc2ad03b105562e2856101a6142c242848102aa443499882ab005a04fc39b871d1219030e15880c28607159467e8f6b0c9e192c181450b814610846c643cd9ad2142c8f140d3890a4dbc19f865701a50c0e1569127059e0c0c1e64625855a054c31281d88e7b15c4534473b8a3e17b602890ad0271160e6df8830842711dc8f141d180662bdc610873b10ba17b45e58a590b06305c10481d1173a0c741098aac8e7717b45e58a590b06305c5ab8c2124ae302c93893cd022e15bc8ae8c128b0700cc57b8c210bda2f2c52c873b16ae217481f872f0b062e7239dc73d077a045c095873b1816303c8ae8c130aee4b8c0de87208e7b2124933473b822e04ac44c8c0a8d730c8c35c472f8fa61f743a5875d0eea28e2396c7ef2339084e10483ab0cce40fc10990550fa60ed417b8711241a0b2c0cb92488b070c74556938f21624514893839301d200540f781b51a320b3c2c1848911911c9e89387a307251c6e2e287648d970a7c98e45ef8d962c5a2f6c0330bda21742f78b21150a2dfc336830926960de44fc424d90ba0932365c9ef14f6472c5ba45ef8cce17b442e8aad075e0bfc1c982c3053e1a3c3e9875d173a33e45ab45ed98422ab417f85ef00661b2c57b83930bd91bee0198af68d9f44244bc46cb8bde178c55645ef86f200cc57b85ef13a11b1e28d88a30a32248c09c46bb95fe3e945af45fd8bfa3012280c65f0a011ae62e693a6827f005409f468b8a46284a31fc5cb1281006e27d801a8c3300cc3e24395941a2012122c033048906b601990a4803b012c00e413f817606b2008c04b0021034e09f80d285cf023c1ca40e981d20b9a2fac55f102a45722f7d273181517b681f87d30f4e1d2c33385ed13a22e749a68a588bdb305c52c8b9d2076045c8ae8c130e624dc45ab8ee1181d0ede15690b1076e09dc00a8019086a123432c8331228912369b782cf091917a651d92571749178e330884e8b8f36cc2cb45b5876a186c42c45b3811e024c2ac45ab8e7a23c22c8c181250216e22bcca5f0b790c5627b831484e309c49d34137898204da0afc4f72296228c4728138828f057c0a3457588ca16d22b9c4cf1121154e095863f1d921a2a266c4151e5112ae08b915c87f31214920856126de4ec426380c907f111d682790da88d31e4c0db843b1299105e14c82ca88071a9416543b7a162013c9c743a9890a49049d88b41098203da071c231276a038a1d1c6b511a10dd62ae855686e702d49644361855628221a3c5671d7e46dc2d7433b816a1642055c0ab0d7616f219bc5c50be90cce020877a8663269c0da431b9c9237c40ba8d32862f3174541820917d90c4e3998f5e816302c4040425f8ac6097c9df42ef966a319a164cc4722ea30d215bc4cf14ad086e2a9821b1acd0ace9da86b884ef42c4025938e84df09bc3e48917176109be9de80c9034909ae234851884bf1f245d8422f841a08ba12dc4f9090a21ec8ae4259898e4ec212bd001093d09362fc8b7a844344141108f3080670d84019422f840a2802115c3b716622d12110c29f032e4e8a10ad2870fc102564b98095041a29f20dccc5d16fa319c5f68a8318aa15bc9e64137897a1842098cd251cba3a447288e7b1ce2336422782de81870e8c0c189b0812b27144b98a4a80cf083403240338066030c1b783750cc602540338abd076204c435b90d5183d04c62ba83b104b6479409b406780ce00cc1b9837506de04c412d83b1037104de12c8335026e2ebc05982c105562e1a0dcd2b3042a06e45f589f516f62ee45408849271904c61b7803300ce2aec9598abf0bf21a343e88f3d151e3fb204ac06700660dbc1ba809504b604c46318c6717e60ec47f687e90fde1d743ba8bed177637fc5be4131812a0ec412d837500ce00cc1b792b3026208565598bef177a1a343ee87750fa61d746ff8b7e826300cc04a83b104b6019c1b78131037317e430e8a9d07b104c64a6813125661a343e987dd0eba1dd45f58b7b1bfe2ee204ac37500ce00cc1b78373012904c64308bea812b2af404a8abf256604c4110899882632ab45478d3707b203162b4861b0af1019e033831706de096c156839305fa271a033c0330186019c062836f06e60ea418b81f921b204c44128435042a106c38d413189f24ce42af8317075243641ba836f0cc60ce409880b30cba1a1c87782b7274e0ac413781d8818b019c1b7837307520c5c0fc90d90066030c1ba80c5104a095c12f89b31571031618b83a921b2198c0988137164e02cc6d98183056216bc32e85390d0d019e1b78373075200cc1ba8663037203140338abd012b025455f4067904a) (ReplayFast.packedGroup 6 0x40ec49781170342206a110c22117fe117c5a7803314a22bcc60293cd24e2201408b915d0df9088622f87671806088455583ab0bbb2d4c5fa445f88be00cc5044221980a2e641dd8221100e1774601480794a20884403836d13921ac432f8c0517320eec0068aab17ea2bcc1d88f44900f117c110cb99169e025c6028aab17ea29444038c010b8a08845fe81a10e62265c5ff8bfb00062d4a22fc03308bd201e60293070fde00cc3e38af288bf2bcc6028aab17ea117c5068b9888bf301418e83ab01a6095c156914503062ff422f83b5100e065c60192e30cfe2fec8b58f390a7528265798aab17ea284c5cc8a0907562d4c6014a13980a28361dd85dd14a2300c006836d1391282618e8a09100f301442e86670d1a1f4479e83b507b23fb430d88069413449c555419f8eba067a148c26505224e3a482c553185d0b9e1da82e71209280645b825693fb4f5c5d941d9875607624cbc3c125c524867d28b2081af107c86584d922d2035c9c484f91fc240bc52141c39bc63b646af8da31de2070c74749178aba462a3fac5fb1501070e0e187f49183320c66f844f19ad22ae4de8a0a8f8339fc73a844f1a51030e28c85210cb613ec06187c090cf0d8c5f647cd9d5226e239bc921250512d633d8916888b363427c8435088a226a002ceeb1d9635147718ead09620012259c4b5096612ec78544b59e1212d478c466f9b0e36042948d6a8b0b19bc33a8c4c8ab316142ac439d8d4e193c1ce472780362302371c6810dc626d2367c73702a5035e8b280d68bd304940918ac6888b012c8d941578e4e00cc0ab8445159a2d7c5b48fdd14591116288844517a630dc2ee83b504ae2aa2222c85d006614442f487c9207e1f4c3ca8e53088a265c52485dd076a0eec12b86ce8bd3217401991090bd1055e01987270cda1a3c3e987dd0e961dd4518815716421f247ff472786f20782367cba5025628ea2f4d1b11611144650180331516495c55741e18b821bec01985c115fe2c843338fc30fa61f6c3ca87b123ea41048ba850d0a222c3c58484ed082a456c0f08b168b830ca42e085e923ea1b3a2e0c8ab10ce30dc3338fc30fba1dd44eb832923ea1f348468363063a093c39385c08d9f3ffc3678cfa9157263c9398aae8bbb217445545c195d22f4c93989c0887b10f42e085dc93e3036c98c49ed8ad214d24efc3bb119122ae464903f0fba1dd48ff458f8aca074224ec8ab0b1d03f607e81bd093a4242052c015064a451405244998932138c2b184268ef314f42c940598da61de402c410b827a04e4085851893a714f4902496b80662bfa4a5c7491f491fc633d8698822b1f7c4ec84191e9a045222fc7f108be1852173c3af224e0ab442c833f0c7e0e842628f5305cd24161d782ad10b20cfc262888596823d4c46d4855840e2152437c48f0b26244c6df8427124647f48ae47cd94c22d7c4f58afe8c532fcc59f444595162ba479d87dd0eea055c566885d088a18b41ec83e3876a0eec1f1444595160f9482483b507c7095c56d41579442055a1abc5710c5221ba1a9c5712026439a1a5c4bf11090d2619e816f029e0d24704829b0fca22346a98e7b02ee37621a4c44902de38243f2888d120a39fc6ed81771aa90c6e3f4919c85e30bc41d2419d833a0c460198b20833b0c44019819d05060a24140828b06960da41a9835715d200cc4ce80330636199c34687dd0eea4c9456d825715150c6e0fd83e3041a081418d83490f9a351a1a5cb1d0cce1a343e88f3d15d2002c5664345802e252a0cec3631e5e0dec1bc82830502098c0198b1f133a2b344b583110d1a1f443a9819d029e2c242228a8a862300cc821419d86960d141838311076a067456d49cb9cf634942298e84938f14f42c749c583ee0bb24dbd19920751eee27985770f7526ce18483bd25b926a63a5879513510f7e1ef939c9357048c103935093530cb4322927493370ed412b49858a5238524bcc37f0c06194c3618226922f180c36140b1802602c23e3c7750ea21d8c51c47b98ca219649a047a18e320e92365c061011612c4373414b85a2052a321c6a5213d098602a826087f3245c226845b1a3d098611e803304c10ea62b083f9075118f68a2865926dd14ae32186cb0c790eb63f7939c808313bc337857121ce1ee497a87e90fd61fb43ca87a10f6245d429585a100821f1c21e83ac800b036c168800492e7493488a449189221a9a4b6d30f16824064313495b91ee27824a0c0290f89245e73784551a39243e7388e7b089e349241ec6b11079243600a8ae687c70d241f181751a8123fe05b90d6837f33dc0df8453042d234616888d091e3159c55648e58982189a468d3b50295233e0e88c1e919321741ec48bb83fa18744c248ad9afe3a2474986331cc121ee63382ef07b62eea0dfc1bf1c4606fc6bb8dae8e7b15bc39e42b7856e293a012d385004921be91f929e8493459443484f9002e090412448618ac246e242ad15f1f5e208a427c0710589210626093b081af13642b293bf05b6035c2cc483b88ee3caa418c571104b167c8b690c2902b2ba4106899c901708145354805980a15bc5fe47c9950a2c840958c3689ab2e8427044878c3600f223fc40513d9104e9c28a0c81370c7c04d42ff85fe2af207bc4870836104a06bc0b908fe135407b40399d7e035c01c47c58df210ac28e47b99176))) (q (q (ReplayFast.packedGroup 6 0x3de2117c523095e15c4117426f8a42011c085425f925a228c8d9851a842b02dc82d41e9899e26520cec4f7033a4c0a0eec99d136e26e20dbc9910bd2289c0948a06833b140c01480150f8906360f8813c822b05bc0a7843b1c1222246ec4109900e248a073c3af044e000c3ef80e7075604843f0811503022764844869f0d4a4dd4001810900a604e401383af07561f8412f8ffd13b6073c3308da905720ad40c6910d06d609f40ce87931d5a3a647658d9511063b8a0ceca9d06bd0636472860b0cf64c42084c3af0d3e0eac00186a526ea04241374121822a063434f86a526ea000c0c083af044e039c1d5812103d207ac16d85f50796164c8b4810b0ca6014434c82990bee12d41b5828b0f820d7c0db894d134a10ec1f983491d3e366c1598ed082430ebc34f82270d4a000c1d58661024203cc12f825b0429045607383af0d3e089c3c2865727ba45744ec800304be164c308897911c903c6623887b18a9039e1d787df13b2039c6d480f105720aec1138f5f119d03c607883af0d3e27641d5930d01ce1f7c11386a526ea000c6be908313b6104c05d81e70212109408a838103ba318c1d5800310ba0c840ee93b10efe195c328868d0f0a0d743e98117033a1d2c81d8bb883bb171413d41158c120e0413c83668213042c0518ad081e3039c1d789d90fbe173c3138615056a0aec15c809127621af49bd86590cae000c2c283ab261a089c0788ad106260d3c21280b503ca07ac2ac86fd022a03e408b81090b9e0a740ce901706160772084c2ef14aa3bd2078c0e7075e27643ef85cf0c4e185415c88ce81cf0ebc1c08273050e0d3c24280f101ce024c1d789d90fbe042419b828482130ebc1d5930d251e1ee4084434f831a03b49c58080850b0a1c04982850cc20a741a7865d0c1e0b147868244866f1a7c1d789d90fbe0a1400186a526ea104c1d5930d044e0974190934303ce276a142c3af13b21f7c00186510d0e042404d828505722a8a143c69f0d4a4dd436342858caa0d641ad829d031a03b420c839484e703c40738093075e1f7c27c84110cae0ebc4ec822715460aac2d7842527ba0634122c6e50441042615a850e81e3039c04983af13b21f7c11383ab0b8a4c34143860d04e603c4379841904da042432984fd070a1d642f88619050a025c54e842516b90426084824484e7039c143860d075e0eac2e28093044e0914139810909f213ec27e85af0eb2028c4274245a5760e02084c6610bce09140848784850f17141d785eb0d060e02073c0e705160ebc30683810c121a0c19b40e7850e0a541d78299058a1a7c07386a51762089a143c29501261a7c1d789d90fbe089c1d586a50b5a03cc6be83cb0b2606947a682c522d207a41438d0507010d9e1908e1d06d61822003c41f27ba001c06b4365a0762eca138c033162d08be2b58a7883e313dc9d6413f827e25bc4c58209131904fe1178a1f13fd01068198bb2807b01042868571007a07c41be900b027e0d943f493e106cd04fe291859b0ac2121413883a90842195c37e9141027e234c4308bea86fb402c01e81f10c0219ec28690cd0b8a0e0c1be815526620bac2f8437d807a07c4300867b06fa4dc439887a70f6e4a7434c86b3168e0da44e0437d8c0219ec34c86b317bd07c601e81f106fa171411084cf06a6131e30d8b8a86fb01042b883650fd24f849ce836797d60d9c5bd436580821e9c9b88c5283e300f432f850d0706148c2cd8561090a07c41d486570cb219448a088c71eb2096c45441f1890a158432f85c50c4619ec0f8865b09f222a42748119175500f6286804106ae148c2cd8c630b8a0df41b28561090a00f40f8861b0c9a194c32d84f9115213241a9436586ae15c4338836486fb1434020835718c615c4338837d06cb131c3db87e9253a1ab49f0838313ee0bbc1b28b7c898f0d5c3d3937118a90df686681551579010628683570706148c2e7861d258a19d43f487ed04421d2c3ae87950f4e1ec49b8929d00820df461a825b18a90df61c1837d185227a475f8117026a40ec587437d8b36158424291650752275c32b9141113612741be88c71e4e131c7e38aa91cda2f4a40dce19037a40ea286c50d20162f2a286c37b06ae307a020c57109de0104286884d0b41201e0138021116224323c7d15d0a7e25040da44799fee18220eece3d1e3a3c9478981dd0f1e11e21c0c033070114a678385291c19201642e868c8217042c290426f8d62085413747c18f262c6c5fd4767a70a4a0a33ac4cf10610fe61fc87c085af0b5c7d2443d8cea10f2334c12510a903de27d80f68607178c18140778b9a01da2acc55d0ab116163348584827f009c09f46238c464c6a1a3c3470df116ce0258a348b2304142c845ab8b6616aa37ec5c51529177609192968207040c32292e68b6b43848a543f5806a0fd40a5445f90ba40fa110c45f169e088443e445f88be0cf43b38c0304422f0c5558bf5075e381222fc33d0ece300c1108bc306de2bcc2da845f1732294437e905d15562fd40d0886117f916d660283c11732117e1108bc3074e117c19e876718062aac5fa85dd10c220145ff445f84422f0c1b78af3180a19cc528845f17f24bac3a48aab1e7a4f847dc86a90b6a2e6222fc22117860cf43b38c0308be2e641d38e0517e9117e1108bc306de2bcc5288c0507824f843f4874b0eba) (ReplayFast.packedGroup 6 0x1eb43d587170ec61fb40e49153040a09dc1d5823d137215dc971836d18d208a213bc963010e02145a98277103a44b41bb8892856b021c045911b0a9609dc001893a84ef258c358865f0d4e2d4c2b18914847b0eac00188e0837f066442f81bf12c61ac4006885b010e022c88d854b10a2215c2b1815a837f1eac4b18761056a0eac5a9884a833300344b181b9010e022c0cc884710da216c89e82770f5a20fc3ba8763056a0c7489383b506da3edc4014199837200344b18087011602140cc894f1212448c104870f10523e5c27884f30a8e24cc4a2856921750666019808701160664891870f1f2e44f400689468333066400681b90106021c0458085111e23ec89e87ad0e2e1d8c89685dd03960e3447a8817022e236447980c591621d14013823d0ef50036062800d11de034c49240c5801a21b400689630cbe031415c855f12b21ac48ae8117037e4d4c45742b9801a021c0428933057a1d8438a912d0571031606291230e1e407c15ec38d001a0ae601988ae818b06e40438085108e00cc062400d837224040438089001a218c891870f203e454c48f80d311cd091e1bf896283330ec41d580030332091c42182b510ae1d8c1d6424792c606e4043808922461c3c38b8f3d203e1efc8a988e1206a4a5494e822906da204a0ccc9630372021c423888f11b223e41c687610ec61c543f785dd206a4f8c40b836d045100364b1865f0372021c042800d108e23f4358855d22624dd446c80c5911e0e343b08715225a031447a400d92c600341d580d3122e246a006c00d11cd031625581ca801b021c042808922a61d8438a82b9001a217c8968c2f04b6246a006c0870112454c3b187ef260e25742e289630372066400688570ce2131c1c5400d810e02248a987630fde1d8438a83bb0a7a258c042800d225a03141b58827048e22fa062c25b018a20841b688c28573021c04491530ec61fbc983895d12c606e413886b10aba06649ba889d0ce20e2c2438892856b06e404380891086454c423428f92c606e446c88f311fa0e3441e888e84f7158c9ae93dd0f0a3ff42c985b9125a0fb213bc3bd010e022c89e8fb5269109060948c2e845322e41dd88b483ff15d41fd41c1824a26720dfd147071906e61bd8962836b0ab419f863d12ea18520d1d11f1e5a065c23b863c8313004c0d14185a24620e2097c99d207626e207bc365162d025e07b8093000a006c8ad8d0d113212a40b0800309ee198404b86810b8a249c12093110eb60c6419340978952001407b848f00423c34049915b1132058400184f70c1220442c489b10732025c39481850702254413d828f06c103de002889902c203dc04680a1025e161c2c480cd05b2061632881ff00660632097c0050952126c44c84f7102103de00280030ac619842508f4b0ac6001468684a9004213dc29987ff0dfa46bc30b82ab0e4d0016002802102c20e040c880f7095245840dc81d104420a5437240f782c200141c0812f030a008400186610a2e4a141fb86550e8613dc8de853901ee00840b0800321fa16240c486090d7a06d47789163153906260018b9725fe255c1769183058d00160e085390042453c491915d09ee058407b8899038209dc0da851b0006059400291950a6219548b18097045202e40c581bf14fe130430840058042453c49184f702c203dc44c915d038209dc0b281b50a3648140c581891b7e000c298919b0caa458c1eb8097037e126447f80f504fa0b2c14a8a9d000a070a0dfc3d7037e017459f42778a7205741c041c181ee058400181c103ea07ac1c090a7032907068ae88990b2a05845cb902b1eda00848a78923036a3be427b851b092a000c0e0842b00aa01240e886110cb2458c31480968383103c30840f781ee05849ca92ff016a25549cb85df0042000c1c0818504ee12a48b089b11eda1e0c1cf80970382116414a81d1062d09de0b08381030a4e5405c802109ee4a0c786840f237a4ec207bc5df0042058400184f711320e048ae914f01ee04247fe80b525fe3db40da85310caa0e7c04b8729167e0a540e88bf2848309043bd415b8006069c010839a81ef25cc8a7402182c2198407b815b084609dc4da86e3004e00840878aec84f74164165427784ee03dc01990cb02c2307c57b8f7316ae2744933812314b109de07b816109ee19f496c869d12cd056e0ad829304930a54238415ba1de1a7496c90cb119d03de0ad914f025e13dc3f1916109524f2c8658161000606444be91bd049207fc13d827717120aac18a832701ee2c3428085391eda139c23c427b82b6453c0c8812f00e20a545864249a37e0a348dd415b89ee4f2c865841b06f209242b1855f0a2e09ec0ad85391e9208a47b3415b82b646bc016427b8b9a0ad2124c41b09ee4f2c865914b025e1bf41248869005a024413d42498836432c001866105560b0430b827b091209243408884856b0aac13d42b3805a1c646f2428581261d9213dc613057a185a0b0c1470d0a13dc29b4147828e0d8c13d88991a96172c2e689270d0a000c27b8661229e1be41728161056646ec0e8802d0846089c270836b012a4dec35e82848567444c3cb4287a48a27420a3c1471a950a165c28e8884f7352c48586fd09ee014c02883fd06d6233a04ac095130d057e09e851702bd09ce2908049103108fe5b5868b189908f611f823d0662)) (q (ReplayFast.packedGroup 6 0x8840b1c45b18fd0576330840b091e10ba03ac28302c617dc03a864b0c92197c0ae416382c60a6467680750442115466d4219806e00d465441f783c23d0446081ef83de334c63d41ef889a115463c41e19922322c22a8c6a82c70a6414b8c8282bb17c435e407580ea1a8c14691bb1101055e324864f20e501d614c86610cc601d409e80cda3ea325a03ac075019202e4065864b1f460ba43cf861080eb0de432580751c3e0c1406680750d361fec10e91d9051a0742066c0751c3e0de434d865f019a1fec10e91d9183d0336325830480eb197c03a87fb157a0334330815680eb0da41bc807f02de0334350864d05060a340ae86eb03ee07bc2ab820303ee11246528c81197632b403a80351fd105760b780cd02ba333405a80c70c9e1a8c54e85c7073e320465d90070832326c9fd8ca482bb02d406380cd0d42197c32685690406155c0d7841902ba2fcc18b8ca082bb45040e840cd819a192c3248299050617c2066c2990cbe078417f85230c9603341a48297190600d4171815d1ea623942628ce919be11fc672415d83c203341418cbd0cbe318c1ad8cf4819b086432f81e118c60d3c324864f0d46193435e8ab3019a0a0c14b90a31d6e3d4c1ac87fb02ba14d46d9858d0fce2d2c65a85d319a1033613d82fd060208641a786490c9e19341b080cd02c640f48a887e726810d8632f86bd052e3ada13dc65f03c22af210cc1e1069e197c3268ced0d7a09ec851821906b20c0417e878c86b3197c55e427b8cbe33b435e864b00fe3f5470f8eb70dea143a0f0c66104f60da40f0427b86b20d84330827b0fa61d2c6198663163a2dec9758a8086c3198c780904324ae26621acc5f90c960b8c55183590c1a33d414191f886b7176466f43598c96192432682590a610d3e32590e486930a346574337a4fe492c7b84331a60e1f1c3f7432795e22c5a0ebc00b03ad02262b780888633406c5ab4315962e241453d43138646153a007c5db001d0bb678e8f250a8238f2172c1d1049e1d2c57b903317390b6659991cb14750b1e0e8824f15ee40dc5ab42bd86be3114070c0e10af908be11784af0e7a29ba13dc08725f901060208b1683af467463484bb077a0c243ba87510d9a0f941f392591efa037c0eb827a857322548e540e1971e1cb2001c00301c10ad60018ff4851f000c220427b8006474a13bc0032341091e0018e94815f000c057423d80061dda114c0030dcd003e001800e844b000c36041cb80061f3a0e1c0031fc9023604681c2839310942d741bf9c16318a0dccb9726e5066e6338a8318ba1cc45dd4199985229cc095819a830b314c7ef8c4e830704a44d4415b8d361a8c1ff90a2828f1914697408b8ce63bf2044d127055a0ed41f4939e810b089436b4083887210fc5fd40038006020c3e98085010f217434840858006066446580830fa619b434685f912ba02143f4887f02a6497c4b4408592d2020c3e98003010a40fc04380890332000c333838b01061dbc3189048810b020c3e98003033222d481f87e9233a1dbc31892f6810700cc43f80830006022c127808502b6060c22f8805063a24cc33581471289060e045824f10fe056c00181d103320f84285415b8eba091a045c08b0e9609da045c0830e96000c22f88051e6622ba042c08b010e1e9c88d850910fe020c0cc83e1000609ec0df823d129e117c2854083806602140418870810b056c04180850fa23cf438881990066060c0c28b1683070ab40cc83e100061a2404b889d115e19ac0e583b5077a095c443415b8066020c3ae8199010e0224114408381061d7448c408390fe066404287dd0eea1d2c04182ad02b618fc24083ab01a6159c0cc8003055a0f840458089049e0cbc1958117060e45148938183076a0f9c1f282f704ca14fc8b5851f092e18546fb81b50c360da40b888c91065056e3a5808500061f4479e808302b60744127927d06560c1c8a2912703620ed42a6861b05ba25a20adc00302b6093c0e8415b8e961e9c1958645010e022c2a48946810b24ac0ad87a70e22021c0458085223607240df8033037244b442d41c9810e1c440428033112644b442541bf81a600cc0e488a482b721e40ad80870e2202140df427b83a2000a114c88b22a622ba0ccc00304521a3c00186670cda066446a41c98eba1c440438085071a072213bc8cb24b22292123c919114908f63d3875d010e022c0dc8247071a08f2123c7a70eba23741c681b8847b446c47141b9810e022c0dc4229920206643e9887f0eba232c4b4823d0452239a0e5c6ab1fda072a11ec08701120e3a114c8630fa61e9c3a587110006021c04580850066229489692591256093c2f181d112a6034c89e89468397186c705895c839344b442141bfa25a20d20dcc897223622820ccc3631201003609e86610de1000e0dc800d000621da006c003001a056e0198870801b00340018963010e02141238809040a048c0e287131f16472c1b58874801b20d4001c00d12c606e4043808b010a000c4a7886d1212056c499911b09e21eb44148717040a44b44198377115d056e4b1819900062564358886d001a253c043808b010a158c0ad894509e6152441487ad03f61c5c0e5811704f5000e0cc8953001a251c0df819912c606e4043808b039223cc5a983ab00060a3c47c87610f56152a0e4c9630372021c0428089056a) (ReplayFast.packedGroup 6 0xc44818a4915d23f445e989eb138222c40d3807f0c36010c1d58aa4808700c419e8bef15d20c245c88a9d0086214a03fc5cd004e005c1608429076501d60188a490cda01d45e9803315d20c2409591ce80eb159c86582210bfe01d403ec03315d101d66db9266806300c403a807d03a2093c2e7833d0d122acc18c831080fb01d401885cf0cda1a24559868d0fa600cc03a833d164201f454280310b9e19b43a5875d24b23e9412781170f92142c75f8a9d177a17f440d912e80fb01d455f403180ea2afc03f833d00ea01f463291af00661894018407f80ea308203ec07d067a406c12781d124ce19b434687d30eba01d45428a33177a142c55f407d862201d633683bd10921b22039c07307562a5a039c667168e2a5c1569145074219641da91290c360f6431b921e80d31d243a58f3d0ede18d4355405b87b23f3c98486210e71010e2fc866700862fac02d86bf217244743af405ba56e29943aa861b033d010e2fc80430d7e4adc53287570c623f32021d0b912221d8c31887ef05b900c654e8b2117de2dfc5de85f90c6e24441f286bf0ee21d5c95b401f81e22a0a008c03100ea33140088cef0c6233b2008c011003e00c41448cb919da192c324865f19b617c412440318536007a008c01f006207ec0c9801100e6198400f80690cc6217461b89f916422dfc094817f0e0a4a6a008c0730086186c5ca801f00620a4c0c986610cc62174851805b00fa0044066407d80ea1a8c16583e100ea198c6628c8d05a61f5c54b898f13d62a2a02dc01f052632aa021c61b172a0ed400f80310526064c07682210102011400a829b0512010c0c385ff00ea32446648caf197a099c64e4043803e01d4324864f067a217439f835c8063198430d8663006215a402d807d0b5207f4021808480fb0214018801f00ea46bc42e807d0cee01fc0ad4085844217fc039c01f053633b202dc05b192d00c6018805b192e016c330801f0cc647d40c58f4880b7007c3308663032204f2018c05b0cc2007c35086490cc61934110803119d6339c0398ec319aa30bc58b8049121a10b47b7802b0a62325c2d5812b045d01ce330866319ce3b0c22b8314806300c400f405b8d421a6c2dc404380fe007a018c0ef276d007e00f8ce70c72086200fc01f0bee016c238815d008600c4670404380ea1a8c50c848f059601ca018c05b089231fc03a8cc502ba32ac01a822d0da21df466d8031003e10147c8902d0b9e010c677407383a20d6202dc01f0bee088402d816f00e6058c66a849b03c211d463f4073803e17dc1108661084e1b9202dc01f0442198433181ef1a5647d464a845518d9010e17988e48063007c2fb815d03a9007e0568085089200c40ae8ced1956119466a8073008600d403a8cc5045a1b443be8cdb0802408c06d805b0c92193416883f5003e09dc19e8cef01f242fc6758531096e4a8411490c902a23262056c0ad0c9604da056c085190611940ae8031089218148508c8505160872042cc7f0cbe057467686090b9e33b411080750cc2021465540318062057406780ad0c0a32ba056c031019e01ce22485cf00ea33b463f8cc519b6119401a80db19aa01cc20086d10efa3fe422184b919de179465c82310159033e01885cf02ba01d43308221195633b463f8085998a336c2278cd5084e126c6468a4d00870a2c65c4031810a070c0188ced0d3619240ae80750d42197c3268609089215d429885b9008631fc66680cf195a331c66e82d301a2073c0ef81db09ae326c64f900703da09d40ab40d180ea331c06d807320460a3c36584b919c633cc30689f1197d033e03a81e3198a336c06d82d3096e0a3a018c08502ba00c427088ed089223941238c7f02ba1384232804311da2394224827b0862333467782e105160342018c15d00ea1a8c01882d5059500c634d808502ba01d4350864f0d4600c40fb839d073e4ebc067844909b6091c2328043047a31d415780de847b01d466280db00e61b4c36e8ccd19de0b4c11e8cad10e6323c16ac43104f5091e03a8c83199232bc6678cf119ea036c01a82d3047b078c25d828e819f02140ae80750cbe13a430480cf01d6320c6648caf199e33c46488cf500b600d416981e31e4507de018864b0cbe4ec424781f70442182446041f78c9600c49d8843102ba01d422481f7190633246578c910e8e21ca0fbc4490c96021401893b10862123c0ae807503ee08f46628cab05c631ac4f88c86847b01d49d78ccb19620b8c64941f78086192c30d861305d607dc10e82d501a1087663c8c7b18e2007c63940d181a201cc3689023199a087466e8cb70976091a10ec05b09720b7c11e81e3197507de03a8cc11986329c00f8cb281a301d406d80d11911075603a829c8063021403a865f094e134c110860903ee320c6648ccf19e200c406a805b05a6078c39541c38c96024405e8aa2810b192c872808519d900460c78010810b087404282e881bf01d40ae8c6f18ee31ec63880df243a0b4c0ea82e300c231ac2498c7d0962070a174c15d0086197c3048449043231fc6668ca301b61b64039421980ea3312021c21918f2010c63840858b5a1b5c04283790fed0b8e32f8609089221cc36f90230dda31fa10ec65f19da1194304415d843a0a0432482950c9601542f8815d04f7192c420861084931754631421d84920a5411088c119aa)))) (q (q (q (ReplayFast.packedGroup 6 0x390201bc037010e1f6c3d887d30e9621742b3841f268e00cc86580390992136c26984d906d211141b180790042026c50080950066107c2b380f70082045c127800904e6028c46240959aca23dc2d34079806e00e426c84c9010e1f6c3d8836313ce169c55b40398072107c02cc56700660da40854039883e01e423740378066107c1b48039088a0dac865836906c6016475f8095044e1dac01b40599d7e0da42b3841f268e432c49489390676016428c847108de0a2c1a58d0480b30da4019841f0ace09ba01bc033083e159c137841f0ace14242248d27006e012c08540379ce600dc6c386ed00b239f2057d0eb04ae0ab45008677098502b63948220811313846ac822080e715840104003800601cc0188b4680e702b454b8003006602bc0188a2d159a2dfc0398b330e5e3f0a039c03116fe199c4668a2d0d120ab40398b69000a13dc04b85670a16034c31f927b16ea008438c808880e700c45bf8f3b0fa61e9c0da807308ee2d5c0cb80d30a960082057c003006600c45168acd24ae2d7a056c031000702b406783790006263c08a87d303062aba001c379015a035c00880030ac603040108379019e02b47e187d30fa21e740578fff022e22645e38ab11f0e15dc3e640af8e9600442b18bc713ba48e2001c0cf152e088405680cf0182008406d81150fb61ec43e887531e7a1f4c3d3866d0612227c55b8abf0ade3aa42b793491ad222448af83c50786237c2688003015e1e443859091227a151427a847a81b704543e9874b127e40ec7ff802116ea2ccc954856f074e1914183914281830de4056822101b604543ed87b101823ffc4d68b7503d228b2060c36f06f2033c06f8117022a1f4c40680c101f104567e1922881f302b41bc874b01ae03e43e88fc281f303e44ee80ff01ad036e05686b50712036c08a87d30e9612ac91c411584420e1c8bf40f985b226e206fc4f90abe07442c1873a81b700442af8bc681a32dfc5ba835716d1033e1b782c7019e02b41b7822106f2035c7e180d10fa61d2c2f740d796fe2a144f589f881a315cc010866701ae13e406840d7a3ea2a8406d8fc30fa61d2c3ca86bb22ea495c4118a6d01ae008206dcb7514f63f4461740d78cce13fc068cfa70ad24502067c0ad044200442ff86b5075e1a9c2c7824f0aca0c62056c01106de0884566866d22fe1f4c3ca80ad075e033c1bc85e30746267450b8aff1ade0082067cacd0cda2c8458b8fa70ad215c42b78b09004213fc8a08af6815b0dbc545406d8bf6088202dc3bb00b63e4a035c61b0c3a06fa010c02118aa0dfc03589e8804302b40688021010e315c539872f156a01bc4cd8bac80432174056806d004229142a98bd280df1f443ee8f3d0eea47fc16e406d80662c3c5398ab501a201ac4f48949182622c418f80870fba00845ef806d175a1f1c62b406d9162009c00b801b13460aa415989a71d7e1e3a035c06f006605bc035822100da033c01c81d1049e03445398b0f0be6021a067c0ad01b601b655a8c5514e600cc010806f00d608847ef8c5700da2b94588820502020ef41b58ac880db0084037806b04421ac462b859b030a2f7c1988bad019a304a035c06b01ae3152035ca73015a048c9c380cf040a42347eb90570d1e27ac9a6934b05a61f4c3e887db061a0c3c388879d0e0605f40bf8179013a01ac03681df038a06a4384870d0e161bdc1128769015e056421983c90af6491a06dd2731851035e53980ad00de035c06d8899096a037a06dc06f015a00cc0b784b501b6037e1b5812316de30ec08a8c5281b719f41b5818c81af00845ef80ad024600cc0b7813d06d601bc10280d7105a0a2c14a82991b8e370c6e6823101b60c245b740db865a1d3c38a809d0399035e01980db015a08140b7813d06d6037c06b8b6681bf060c37f812302fe01ac0bc817d23ba470c9318149029a1e6c1868717277206a438482250866376206dc0ad00422f4c1b58b5b01af4a4c62b40d1804200c45b740cf80422f7a037c02117be01bc056c033161d01be627806f019e28dc62b83bb01a229dc06b8a2b01b60dfc4bf820d1366040408b80ad14ea180c2da40db94d21f541bf897e81af01bc62780cf01a20dac53b40d180de313c0678a3718ae0eec5ca88650c5a101a067cc5704122eb41ef913f022e04ac6098c3b249a30a2037c0d701a2033c0198b1714e600845ee8c57252601ba06bca73019e034406b8c57004200cc57283bd041249dc93f8101160e1db45888f3d0b8a180c8ce861b24a5035e62b80cf01a229cc0108bdf25260dfc4f440cf819e2dba068c0cf16de31540108030819f29cc0108bdf189e2ad400890eb0756082462b831d0042095c8a282ad076a0f441e990d102023ce400a80290e36314a066c011278502b6091812914b900861b1837b18aa2dbc55a8033161e02b42ff8221004230a4939837913d1008662b80210bc630ec1ab8c4e815b0ebc0198b0f0612315c0cc901b24ce093c08b81d10ace452c61d8357189e1ad47a3878480eb035c75f404383a2093c04387d11e7a1f4c3d3874b00862afc55b8c13079a191427988ea80870eac12b82ad091a0f4c1e8802921a100c602180311795010e019833d0062292403a8bd915d23f445e9890313d627044588bef00861a7c0428b91153a096c1ed8bde810b173401382b106460c4c998924e8087) (ReplayFast.packedGroup 6 0x272c2dd89e6830f016c0788149084a1a7c0388007030d055602d8149084a1a7c03880f1000e05540c3c369010105560a9805b000e03c4212885d0d121824110806f00661ca46af8ffd0022368c23a8a1b12fa2a4a0a9c05b06d203c20a4c69f229201c402d80f10136052402d80070442159c344852111624d6417d414980b603c404d91490d3e171400d9121117a028c20b413589f20082089c0f1155901be02d836301e200cc163405b80de17041bc805b006201bc1b49257145904361b4800280b70de402d803116bd016e5e98c3700b62aa418e810c80b7217461b851100de23248b8805b0c3630cc0a98ba4821b30dc28883b5224e2aa2037c06f01b700cc545406f8066285c4b583110cce01bc1d7810d06c6036a086c03302920de4010904b1339036e0198acd000601bc4538b17021a008406d815515ed01be019803115d22b3404383e300dd04363338fc30fa23cf430f87d30f4e1e542b9882320fe0ccc22340dd83a203745ce40ffa09218b44ef401f810e1f6c3d889e701fe058410185a1003d03fe4f38021177e457c00f40f1800e000a074d1d70041036e58e878122e20b9c56d40d3886a0082004c567268e0022057c55500410286136802080ef46bc03b88b081170cf4595896080e327540e8406b87e2088201ec6b70181007e5f289fd18bd0006000818d007a007c038403d80d6311c62e801f1776319c01e8a8280d70da400f8b7d0336008427f806b18c6007c5dd8c67183e187423e808a80d7007c5dd8c6716fa0f040c6830b09fe466c26591bc803f034c0358c670042007c4fb8033163e2a0c0008c5d0cd230d455e816116fa0ae43d24001803e00cc0008b1e803f007c1bc8bec80d72af40198b1f188e007c5f6836316fa0c240698a5500d6178c5418c351a6a0de44fb406b80420ab4633867118ba01ac30d861508ee44a42df87ba80d713cc873834d0fd2065c3d382130c79007e0c68abd00d6007c05782ad1506028401083e118ce31742048317279a0efc5be81971ae501ae63380a1004201ac60f40c5846a0ad2057cbbb014200841f08c67015e2a0c18b8232815f2eec05083e118ce03c455e40a181a60f846338bbb05de028462380af18ba0c5c1ef40af8ce22a0c0198b1f0f8e1fbc3568569018a0dd40cb80ae818b2a0c58f87c70fde0c2c27684f90c8e30d49aa8749203e14aa050c0a1157902be0cc905d0ffa30d2050cc6707c22eec177818d07c2007c82e913f032e1bbc18b409785363a3a00fc3e11506045c0958c350142317404b915d0ac60084057801e81432a0c050812b095630d2050ca83041200840508bbb0342084463340a1950604ac61a812313ee045c4b283ab018a307a000c9f7150602842b180db004200045dd8abd015f04d45f680af183d00060108123207606849a887490e9e08147cb871517da00046238a551f55036e05089f71506048c63380d3177640ec3a4874b01fe1dbc5be93c510cd02864fb8a8302460284633855d01a62eec81d874b0ede4f145f680db1579034e55e80d3183d02864fb802101422eec55e8c1f06062fb4057c06b18cd028661a8a8302462c0a038cbbb061627dc62e8c1f150626ac103812300420cb42b084850e9e1c543cc87b1038e07a40cb8221210a001c164406b87c214f40788bbb07562594156806b0c7e061c07482f705860994127825d014201c47d4874d014a044c08681ab16fa0f440cb86cf015e2a8c1a686510a76311a0c3c3b5077a095c5be40e9855a25941f2921f0ede1904339867124a21d2c1958b7d188e061c311824f063a095c07488b281e30e0c0108a8301e22fb41dd8097186a06840c68199825641720c6c033163d061e311825704ca028445b41858a2a2a1a0bfd06501cd05f66ac846f0441058e3fa822082bb29042de415b83121d9c39982cc82b33f7c6224011802243d20abc0110e6d05460088490829b004438d414980220e8a09bc011035904d60088bc6826700444cf41158022178207cc0110b61037e008913081b700447b540d780223d12067c01120d5030600886a6800f00cc0034095a0ba2eca03ac3d7057a1e4c115894d0ad63b02003c00706fe001c2b3841f04de00da020c679275500de3038470800f00dc865800700820e1c8b280750066008420f856704061a3c3e9874b0f4e0252020c033219600dc0038075008227da03ac0cf006e001c20f8ebf02660304107847700ea159c28c84ed022e459401090cb0406150c3d48f8b2471033e75f8135151603062b3841f268e1c7400390cb006e459420f8ebf026a159c28c865709da045c15582c10c2e186c23b82030042030411f85430f561fb43548c668183008406885430f521eac7c587ed2486248203ad165083e030475f807522d2006c1d5937f144a13f4067801c818700cc1a240c1a2ca00dc20f8567268e030406183811d7e1c745128abc818700cc06140cf8ace4d1c042886a8187159c1d380c1083e030c75f810b00a2012c8018abc8187159c20f934722ca030a060c0110ace459401b90cb018247c40188203145a2dd45b48b47041213aa060c69f006e159c20f934722ca432c042871d070e00842b38203022a1f4c3a587a7006602562f78f7f0992127c23b85431e5619145848a6d2696278a03ccf3b1f2a068a020cb1f16fa3174623881f150500e67238e1b0a82)) (q (ReplayFast.packedGroup 6 0x43e0fc810f02c9066603980ab093d0016002800082bf4a0c28c400586fe057c8a5869d25b219f4002819c82bf0dfc33e800503e1033e7438e810a82388a002c03306d60012012c0cf004900160af85670009057e8a590ef1dc2057a0a3c5b90af20372049c09301360342086c1071269040e0a3852681f303e473c8e89020a348a07cc0f90226052c69440f99a3e043473f40e18ac614842de85b90dd212b206dc0e10016264c000837f01b6000400590930d3a146c070867b083646bc2e287af0019036e08184bf01c217dc000800b0cf61b0c8d7869902321384437869d0b2e036c20e908709ee16d407c8142820717dc000800b0cf61b0c081837b1745040e08180010332068e1bf800083330dec2fb8001001619ec36189e68207000485d81030002068c05087790331068e1bf86e8833306640d181051cee150471041a39a26150469041038bee0004005867b0d86138408c80e1020624d40138107068d066669381051cf9040e2fb8001001619ec36181190a7e21bc99b80ae81f3025407c40e18bee0004005867b0d86108c21284e0815f021c057400b8016066435e406d8ae20ef40814069a5fe2e5c274400b801601a4003836b16ad01a6005806d06d62dea005c00b0992038403684e1083a109462d806d00662c741bd8c6517d619cc1de80691f4a045c3e293d30269038600580e08337045c0c6c135010e146a070c37b000e1bec0708bca830f3a4470b81751ac103860038c1d000e17dc47688e5067a0dcc1bd83dd0612308430e83bd14ca098c070400b830e0634005819a833f00cc575419b800e1bea005c1990bee0fec08b837b0d62158c0cf894b0bee0dec35887bd1e7a066c00590c317b215a42bb837f030a26fa0cdc33d0bee0fec4468c4906fe066c4fc419f97d60a84632419b829e0c243a980410baa38220c6c187031a0dac0ccc007000906360038b56830f1af41bf86bd06f617dc416803307f61b0c33f888d1a9e19940368c450332061c5c0818d13f5061e08b8187133a26bc7d283bd00d1061e6228187029e2dea0ccc9c3169206360a781879c12041468841858b5a03cc03180a082ff12f40b94161897e0d0a0aec6a5072e03420aac4610441054e231822082a310dc110414d889608820a5c4510441052622782208227114c110410d88ba0882082c455044103fe226822081e3133c11040e78876088206ec53d0b31036e29e85948043155c01040d18ab60082055c485004102962448020813b06bc010409b8916008204bc581004102560d8802081271414010408d8a0e0082043c55f004101e62ae802080ef13fc010407181ce0882037c3390bd901ae86686ce80b710340c240598b6602aa02bc5670e4d01362b6804d0ba22612026ceb50ba63c4a021c13d044e279c8fa8dbc807b0fe4110403588da01aa018ce61078e392c2ea8c44803f11c41224011812a2c5a004c04d076d000e1d580850126028c24b802d0012041c052400180060002002cc1f00070014001806f00b6004407880870fa61c443a5801f00622a945018077131e048c102832f1b5a073404e82368063000c06d401f800600cc545824f00b6004407880870fa61d2c1978003003e048c1b4898e803f000c501401180062ab2002c00300b6044c03780870fba1dd40018abf154a03fc54f4003806600440018005010e0b943e9400580de00440188b568007007c02d855f006a172c03780110006016c3448005006200cc02180d0806b0084037801103a2000c15683ab00b61a24002803104ba1d3424683b50b8a093460b807920c2312200fc003075601bc344803c8007000c00881d104ba095402d80330ac646bc3d18971103242ac08391448007007c00180870fa61d2c008803301ba2bda00fc10d0022074412e825500b60eac00190ff0b5e217401980350ac61b1a008c01f00b603c40b0815304ba095442e833d0ace00cc140828d052a0a4c00887c312fa0d5404688188023016c078885d003e001c110815305260a546af806f047603cc0bf8010806b01bc4f38227052a3a3a00fc05b006a03c400f805906d2015a02cc05b01e20cf400382210e522a44145829914e22344570405780b6159c01a805700e203c442e800700de020407685bd13ce025a00fc03500b603c442e80070442054c00f8ad30536368a00fc03300b6015c2b3810b006a01c406f80f1000e01bc0ae8f0d0fc2007a01ac05700b603c404387d90f12217419e80070442132402c84151ffa118c04d8da31b160a2c14c80351b1e364c1188bf10295026e02d8007044203c442e805702c2016420a84c9010e1f643c484630ace11d404d90cd0291026e02b805b003603c4003805902a61ba42b3807101be123c3f0802110ba01bc344809b103216bc0168105020e05343048a93126e0bb202cc05b00b203c202bc05b003601c4078800702c208842b3806f0066004c00a8057084a028c451826f094a128c29086e5097a0544090890f05160a644f3884f09ba16442dc89c51a0905269a3893d22ee13344af407180b603c40aa868302921094019815300e21714006407180b603c4003816122920524212841d0642055413c8153030e1a7c03880870fa61d742b3806f00661f1440c89bb09fa28549078299053e0b2c7fe818d1c3a0ed48329245133a42e44dc418d844201bc940816703ce) (ReplayFast.packedGroup 6 0xa087c11f021d010e08f80428117047c0454075823e01d213dc11f0c4909e608f846880030db40004277823e41920dcc11f037109d65a9800084e7047c965426d823e25b2135c11f12b5098e08f898084bb047c40a41d9823e076212dc11f1795095e08f8aa484ab047c182424f823e2e5a126c11f0f25092608f8bb0848f047c5954241823e26f211fc11f13cd08f608f87de80c7047c031423b87f6000202ec11f00b908de96c8000846b4f640004233823e2762117c11f153908b608f894c8457047c4d24229823e23a2113c11f1261089608f88f68447241c00042218d86000210ec82d0001086e08f92fe84334bc400042179fbe0002109d2a50001084608f9162841f462c0004209823e42a2102c7bd0001080e849800083ff3e1400041f98d3200020fbc697000107c6358800083df1a4c00041ed8cfe00020f4c67d0001079e33d800083c7047c5ec41e1823e2f4a0efc11f1415076e08f83d683ab047c5f241d3823e0f520e8c11f07b9073e08f8222839b047c4e041c7823e2ba20e1c11f15dd06fe08f8ac4835b047c5a341a1823e2d320c2c11f17dd0566000882d02b105ae01d8bf082cb047c48e415f835a29820aec1ad144d04fe0d6897a8243047c113411d823e43ca06bc11f28020f3a065c99d024a04740db40a5835a283a04ac013026a057c0c6408d823e2faa014c029012a023438387a1014a0572051d2350001027e06480b9019612fc09f407f8bee036c056407d96420014584811f15d201fc0008165014601f4358836b0ace027c0d18135133a061412f8205033a034497982cd01ae0484544409f80021ac41a681a115b60334545407f8002047c30d80a30d62059406b91af00fe22c44ce820502d615a42bb809e82d70004390861d096a0dac56740a382ca01f458b81c30ae206fc46b87b70f6a1e9c79e90e7014605ac58e41bf823e15c4078816b06a6167c575861b0f6e44343d381be8387001458441bf88ee3cac05540a38c362c5c2b8910d1076028a0d2c11f0fbe07ac06e4165823e000403e8005037e1ac42b181a30386250c0d2893702c9070e08f8001000a158c35893d9120e0b6c5d8825f0fbe03b406e817d031a04d494280d0837f000403e837f023e2c5c4ce8207044e13841938e8480fb00041b5811f00fa06fc0198acc837f000400283bd037e00cc58b86b11fbe071c2b489bf038607ec0c781850aee040462241c78dc207160d1899c8387000400985210d6207fa0c2c001023e004c35893bf030a16e20dfd3cd0ad215bc050818d032e045c19b41b58002181c26f88368363000435887f0835f1abc31585a2835b00040d6836b16bd06b60d6800106fe275a0d6c11f17a630dc949896a80cf03c4033412d86d6000207fc21b042e03fc09681d28357086c10b814919ed06a6303800082e71ba407784d482d703c4412416984822c5a09fc79f0135047e1bd800082170eac09f4047808e27944f940478aee011a049c07301a1015e76e8ee30292351202ac00106f604fa00fc01311124b3428d401380021a7400986990ca6159c00f8aac808f15bc4f040138002181c00940258c060002009c8f10026158c2b384e1009d004e28980130049007e009801f004b000428b85630ace00141bd837f044e011c303829b004a0a1a023c0010ac60dfc1b585170ace001402386e900020dec113837302d60a1a023c03708e602b201bc5df0526190a00fc5190a3a0ff40238037009e007c2ef8642809f0a6c0be404792aa00dc20182970532007a01bc293052a007a009c0010026108c28e8047006d004e4518563002e004c00a8057009e14740238092809f228c2b180170026005402b84e111460154027840300920a6405640af8d2a0002049c0530111009600085670856248c0b480330cfe0d44012405197662c5c53593fd1885012e000837b0ac61ac405783ab076201c448385b90ad2097c0b9819d028e024c0fa81a90a42042c8b4811700a2012c27686530d860a64162829f023e20bc25a836b0359047e4ce89b903ba047c4c483bb12ed06a600086b10ac60dec05780710b72241c0b9848f0352195c952860304b106a6000856306f601c4483848f0d6216e41d8825f033a051c0638579075606a47bb8da8835300043c283b1022e158c1bd8071120e036c7fe86b10b72097c0ce814703ea024c1d581a90d86180c14c836b058a0a7c0d5882f035b11a470492371aa506ae4d281dc835300040fa867f0d2a2a4c4d28ef0833b04d4068886f07f905ce00080af0762158c1bd807102cb029c09a86c680e30eac03889d9261902be00085632315029e00086b1120e250c0a340a38c46159c00281350156127404fc0ab01350276043813504d5026e09a80ae81273f040a3406b89de19c4362401981260344046802c80130ab41dc8323064a216419f84c507560e848d7800900d6027400c80a305090066053801902e501ae15683b9064a216419f84c507560e8403589351ea602ac46d4009855a0ee419283ab0742026c19f4003855a46bc1d581650cb20c9430b819d07420024001809b816a027c49a809b0e31002615686590c260b3c9c7826504fe00247a9419d855a059432c8613059e185c97f90a100064e3c132827f00130a443fc4003800600220b2c2ad0756076489389a7016e460c17a88db04ca1854001c4830005))) (q (q (ReplayFast.packedGroup 6 0x37846ae8177045606548038e3b037a0172028c005111a0a6c7098d5d02ea00d2027c0130022166c0ed80050a3204d414d89c700ae09342b58d5d1e0605247884049849a068c0128299051608ac1168279013204dc73d8e0906e23ad2008c22f002100d60d1822a8023076c02780510022158c01a85ad0092063429087850ef201ec7758eef0a8238c203dc1e503750126038804880a3013c0ed80510022024c02480db00f63bc2049c5630476024c2904051807a0046002801103c600cc028817e809f0014008800701ee013c01e8c0c809f004c00080a30a32194c02781f881ef076c0d4802d802600040fc86530a32036c778401183b600040028011005a03dc0098157111a148428d84650425055e00380051c1e0d7a07bc063002103b625f9337259e1272031c005005a076c0d1801f27a20d7a016c1db005a018c06d8ef100f6024e2b180d70f0a195c0c68779004a096203dc00508ca00cc05781db022e22346a7882f03460a6414a81dd02ae0a7c24d82c5131d018e0ed800127ba45a432981f9035201266a78056805b16b403d835e8023076c008802d006b03b411d803500c601c2016c01103b6001403d802d01460d7c01388c703262ed2016c013000a146409a89c706bd004601e8271007a076c194802d0022317c2bb8eee802300f4050818d032e045c008403d80024d72016c005138e15a41948c5f0ce21ab43f4874b033603da000c12d0092076c01e8001034600b40498005003e001c0fb817313a206064178297170505ce0968001000e022c024c049052e0a4c000800715b902c611f88ac809300f400081f708e500f6000802d0836108c0d18093000a04b400f8033000e1a7c34e81f703e207bc1b988ed0dd2036c0e88a931de208ac95787070e9a14fc125851b0063041c4b840118b3a0042016c69d034600cc00081f704de11c2005c0311cb1000634e81f10346002c02281730016068c02280b105120014096801f03ee07c40f78035176a012405b80b90436231c00085af07de091c011802d0d3e1a7400d84a10e021c1a016c1f70346002c5da8001016201242d780330d3a1b1a005c00b03e2068c0c081f7047e03e2005c00b034606040fb81f103de1724016823f007900b60f8869d09c246dc00d800502324cdc0fb842501b6123c01688190136041c176400b800a04b40d1801f030207dc0f880ad00d209140058a9304c63bc20c0c1a3044905fe0d1800513c5054610683eb226d04de0738d52812f025c07440f386121fa43f587ef0e961d5c3ba832d26da4532076c1a90536009a068c12d0352463a051c1a30127018c09040858486306a031c0630026146c32981a90441018e0c7808508ce03b40318093014207ac0e7408580e2001c20d818f010a06a42c580f3044e018c050408580e2106c003808502fe028a042c071000e106c0c781a90b160214328823d04824ec2042c22104e501c6029803300e2063c8d94071810a1454009807101560342038c071031e024a06ac235050a0a1a049c0050242069411a4071810a001428a80530302063c009824101e6126c24780db044e018c04982ed015e07dc0608071046609dc11e8299026e189c145804d010712cc0a88083188902160198515031e004c363404d810a099c14785411c1a3b4c75c8d9d1dd6013406a87ca851f38ac71f8e2f1c52038c6bc42679d46384c76b8eef1b42099c75e4085810a3c1a120c025048109ae76885511dad091e0f390bc848715bc58242418346079c0fc822583e20482111c28f1d09087e0668a968423036c23841f383c609ac112880a822b0454313410f83e6043c0ed41d3875608420e0c1830ede06ce3db818ba57218e489b413396c204a4567411d827a04840ed822f23ea08fc6da411396ea441c61f411183fa06dc1de824104fe07040f040e58026146a03cc5690aee01e406bc1f10b7102ce62f81d5077a2dd2042cf110a8238ca03dc013000a044203ac21b0239008e0ed8022809b14a478d4027804e3bb2015c0d7266a070a013cd4502263b8a000c001014e03bc0158787006900060538033000201ec0c64023857a08b4126804d1d81005e07882b6800302e405380ef043e004c11180b5000a0d0c05b802700020a6c0c8829302ce04cc09682890d72189c03a4001817200ac05380ef002602cc6df80e50942087c11180b5000a0d0c01380170f8a194c0d982130d3e021401182430c1a484c0008167025a01d2000c001031601d2011c017004506ce14d80a680f701ec1a240b3814e03bc14d80348047008c01380b3026602dc55140eb9d9e03ac69f41ab83e21c7a053c0a7016e04cc0b6c0170046009c05982b1154505060d18138814f04b405340eb82923b42053c02b043e005c075800500260504215809502fa029c2704141816a087c07580050346009c0b68013006602dc0e980b902820d140c69245068608ac1af89e28283137411140eba3be05f407580b5016e074c02b8033043e009c00b81b3028206ac02e408b8116091c5ac428f9a4a044c73d42879e3e35740898f10850b15ac2bb8c5e843f03cc05c8285000a00cc05a8287046a087c06e834503190a1e0d18120850b03cc07691df02f90a060f381f88267079c01285c8823f34ac19a81328217047c0854071823e01c2034c11f00d109fe08f88aa833f047c0cf4003823e) (ReplayFast.packedGroup 6 0xd14000857909ca200410d827d0681000e0d1800d000e088432a81ed0ac6000400d857901ae0044001800b04124ebc019825f0749000e003801b007a137c006822103da07fc008800304a9002e00d8007007a00648b481a30dd20034110865503da07fc11d856301ae0044019912904be0d14037829d01a20bc2003c019003a001c0c880e4800f002c003801d002a0a5c00940158032353c07786e90b4a138a009c01d000e0a4c02280110002004c02a840301bd004e00e80070526011400d8015002e390c72d8e791b060a240094017800e006c0a5863b1cb1005600e800705260114005801b001a3a2473f8e611c9236240a68e75176a0a2405b8e5501c6189c74940139c9e0b44118816b24a9002e003801d0036006400680110706001428480b90192068c0408bb526b2011400a802f2716034c0b3893501fe138400b81631bbe38e47088e8902e203f2003c00d003a004c00c851b052e011c45180070022064400f80332366001405f81390052271c00081f9051207b4446801b0162131411f800b019e18ec747401f800e004c00c851b003a003414982970322011c00d80b10032004c28c841b0a36228c0088627275e02f417986b90f42203c01840078032004c28c800d000207e40f6824f000e00140dc851b114600740c88033236602844e98651276100760d180050066007400c80131146146c4e391b30026007c00e8019001a1464056807f005a0bb200fc00d08e60064009851b003a007c064810d001a00040fc81ed049e032432a80190026146400881d3074a059413080d0803f007400c80130a321de4000800d03f2194400387f309cd007600c800d0022021c00e80a10136007c003870108e623b40b6401f803a026c0438019003e008c28c802d891e4a12011c01910de147a00fc00d01590076006801d013e02b40068472803b006c0068011000a00741d588c70b2e07d400f802308e6084454981a3131d008e00684e30159007e008801b001a001c08c81a3021603e200ec0870002030200dc0190026146428d80a300e100660068001042500360d48033025a003405e80bb0122023c0d18013002207441d281890da9003614d80330346008c00d8019003a003408391b3126a014c08c817c803b1d9c044400d8032068c00d81210536004c008800101be003400e877900aa088a00ec0010026004406f80050032008c0d1801b004a04b400f829505160a6414d817d02320854054879f00d205f408c8161168200741428266803b04840f98130801b004c01181a300660d1400684fd00b60074251400d803200140d1801b02420a6c016800d044603540f9400d815e009400d80050066008c0d180190002004c00888a3001a14640d3802d006a182c0418391025a007c14a828b05323ff40264035803600140d180190002004c00880df0a3200b4090812d003e0a5414c829b006a088c01c8ffd02422ac4135866f10e61b6c39a917b1cad00d600d81a3047d00b600289c6803300cc01181a3270a0d140098135012a228c8d980ab0031006e00d9169026a0a6c0118035000a068c0098001009601640248277034a263c0029169026a0a640d1812d003e0a54145804f150a00b4536404f806601f400281a3025a007c14a828b05320144027825680a32da40168a9a809f4a4c55f4049800a45a409a82990536009407581a3025a007c00980010af2051c0638627131e18b40c3401b804600d408b80050066068c00980110002016c0388053007a15e406b84e50ad2033400d871904be06740a380c7022a263c00281a3025a007c012829b0066061c024807d156213cc2db8a9680932e9c5024035800a00cc0d18013000202dc05a80b90356037409a916900e2056a011c29b002600140c685210a36008c05a80b9014e072401a80dd035500d60c680b9016a001414d834309c20214143402d8aee099a011c0130a36195c2908025000a068c14d80010046012c1248913005a08cc4728610805b068c00080e1131d008e00281a3025a007c14d8121248a004c008800101be263a008c12d03460044011859b0241008e0118049006a001401180110b3600b44e3818d111a076c0ab81a3009e0734417809d0301013e00881db009e0834733404f802200b4002859b138e063401a81a3022e26e4019812f0e921d2c79e876f273a08a41f3403580460014008859b005a271c0c6888d0002080c00381db03c6093462280350346273201ac82f041a02741448e6b1cca1754726402d804600440ed8035035200b201ac03500260044002824d0ad604d4050809b0e02068c061818c806b008c00881db000a00d40b7801f009e1674023882e809f008c024c007011500d60ed80351ddd00b6016859c808f004c000846b08ce4c040fc40238022166c00080050026011c0fc865303ce146c4468049015a06441449359016e02e4463862700450126000804703f2079c00986530a32076c00280db1de209e47894047800a00442cd81db009e012402889c70b3a018c02381a3000a007c374924513c5011e02780110b3601240ed800500a2271c2ce8063111a0a6c41789c700660174084804703e639a202ec0530281014600980110b36076c0028135031a0a6c01380ed0142026c967814280930014028818d111a0a6c024405185360044002824d0ad6166c4e38e8d00a2)) (q (ReplayFast.packedGroup 6 0x23401280028003000c09681a3000226b400080090c3a17dc09681a3000e073413180048003002c00680011815003600580090c3a001c12d812d03060c6c5ab400b8002057c00380090c3a07dc005812d03061dbc3f48013260e3fb48ce8b33043e02ca005c001025a07840d6812925c20b5c039800103c204a409681a30e921d3c79e87992186485493a88230ad2078c276800a801306140008c37025a001c006800916fe04a42bf82d71842025c624400d8002001c61b80110013068c4fc4005820200147d44007800600940068a8d00020024188812d0056000c14d81db1a8a068c4ce81c7015e001c30e91970fde1dd402b83e7023e273a006c009062204b401580030516076c75682951d3208c414c8ecb05a20a6c6a28025000e350c39187351ff209a430e8ef3004e0a8c47282a71d8d00260e2816f001200040214009800607dc54580cd15ed001e0d48002800b0ef430e82f91fda017c11887e90fd61d2c3ab87b31f4a453401f80fb04a6003c391843d057d000e0d180050066001c0968003133a04ac4fc81cd135a49c488389ef043a278a003c983000b00cc0968001000a05bc0fe80010012001c002812903c2046c0938123001a005410e801702e205dc100820b00320c24079919d0ce645347dc85c303ae188425d87570f161dc41f286310c6605540a9801b00c2149420080c50c8d006e0008a5a802f0004002800702520784004800d002a087408083e70ee21d5c0d880010252078409989a118890056000806702d10036000800902de001c002812903c200540b48fb7041a1db43b98f3d0f6206bc2b4856f001a006a00ac001001205bc00380050252078410b801901e622ec8ce4009800205bc0888004800f0004003800502de04b4088400782de001c00481b5003a09dc003800902de007400b833d00421f940fd8e01029e0054585810102b100260b7801d002e0cf40108241000a2c5c03a826d003e3bc40048ef2804300740b78225040900760038021043a2c5c00b8005000205bc19e81fd003a19cc8b785690ade0032010c001002e00140b78021162e007c0fe80a500da411a00fc00103c2070c00f81e28043001c00b833d000a085c000816f03fa029406588bb024a284403c8c40800f00040b7800503fa005c011814f0042001c03c810280470004010821d000a411c57c400782de008410e8017067a1f9412080231646001c58540238002005c010821d048205bc00288bb048207ec01192f3033d008e0b7833d0fca07ec003810103c5001e0a7800680432c5c0b7825d000a000458b816f014a0494078806504fd007e696817122e5005e000800502de04b40db40098c6218bc0a84005800a00cc096800903b600ac00b8001162e05bc09e81211b6a0076106820703bd005e000812d00660014004802b03b605bc09e8dd315ee005c14480211a11005e0008017025a00240ed8033000a00ac0b7813d15ee008c00e829d003e0a9c11982c504320112011c2931a12374c010c13b020a373a00fc001025a00cc0028009005605bc00b813d03b6371400e8dcb1b820a74118801f0042359c15d8045042e2c4c11040218076094200fc275006e083a00ec001025a00cc00280090056076c00b816f052e0bf4141828d003a07c409e8dc11a12374c6e28d430e461c947fc86d31dca49b46ea8ddf0502239200ec033025a00240b78001023900260008017006604b40b783ab055a007414b82fd051a07649c78659064a2a8c96a82410012043c922401d802e0ab41d5812d04ca007413a88db0436002200ec01707260a4c019812d003a099415683ab235e04b4004821b049e236c13d90a0803b00041d5816f10b2043c03a813d2489006e00081e116be01b46114017806600145454015806604b40df814f03c5001e0738e08800b001c002812d0359001e00b80150036001c0968112800f001c002812d152d001e0f88017000e001400e801f019a04b45aa401f825a2cbc1528a28803b006c002812d03e2470c5ab856501be2cca00dc005025a0066000815c802f087400a8005025a2dd200ac005000204b400a876f0306057200ac001025a0574009c1830365001e000800500260874003812d16ca07045bc401380020014009812d16c9004e00380050022004c0968b5903e2470c54d80cd1671004e002812d16d900460c187b70ede062c62f4007800a04b40d04005800a0614000800503c2001c3a492e0801b01dc11b869d0015001e0008673000a078418487530f3a001c10e81e300d6053c7cf804109de211429683c5078608e429786ff0af6175c0bc817b01b2072a003c001000a0784184818305ae498c93587b703c6105412d80e9033215a4264859f03a900167d2874b0ede1d2479e8a23000200140038fa50e961dbc3a787b1184a08740c58c2e800f00047d287490ea6053c8a6882b14cd00167d2874f0f321d2c3b787491e7a48540028fa50e923cf43a787b10f32208c93a84ed0ea605bc19e81e9043a07e434e8007001615a49e48c5e801707a43a08020800f07a48a68c69028a27b2002ca231891000e09f80018002003414080030002001c2b1801b0af200f400584e501ea0012005c01b000e00f400c9169001a158c0ff80010af2123c9d84005801a006c003822103da001411d888d007a00648b480db03461ba400180330ac6) (ReplayFast.packedGroup 0 0x198003004a00140008007150204b40d18b7b13ea4a4c00440058002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30022 : (runProg 6 (evenMask 217) (s30022,get4 s30022 0) p30022).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30022 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3974 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z764,(R (R Z4930 u22 22) u78 78),Z764,Z764⟩,⟨(R u1 Z1663 1),(R (R Z5693 u50 50) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2700,(R (R Z7261 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z189,(R (R (R Z4232 u22 22) u50 50) u114 114),Z189,Z189⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R (R Z5042 u50 50) u78 78) u114 114),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1902,Z6018,Z1902,Z1902⟩,⟨(R u121 Z3058 121),Z7474,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4447 u50 50) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),Z5377,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2123 121),Z6725,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3434,Z7810,Z3434,Z3434⟩⟩,⟨⟨Z573,(R Z4744 u78 78),Z573,Z573⟩,⟨(R u92 Z1443 92),(R Z5502 u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2428,(R Z6939 u99 99),Z2428,Z2428⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4011,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z803,(R Z4953 u78 78),Z803,Z803⟩,⟨Z1751,(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),Z1751,Z1751⟩,⟨(R u56 Z2834 56),(R Z7300 u99 99),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z289,Z4283,Z289,Z289⟩,⟨(R Z1044 u22 22),(R (R Z5234 u22 22) u127 127),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1974 u118 118),Z6314,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3205 126),(R (R Z7557 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z450,(R Z4546 u38 38),Z450,Z450⟩,⟨(R u121 Z1277 121),(R (R (R Z5407 u50 50) u114 114) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2188 u108 108),Z6787,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3473,(R (R Z7844 u44 44) u108 108),Z3473,Z3473⟩⟩,⟨⟨Z609,Z4797,Z609,Z609⟩,⟨(R Z1497 u125 125),Z5543,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7031 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4065 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z847 65),(R Z4981 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z5800,Z1787,Z1787⟩,⟨(R u57 Z2941 57),Z7405,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4330,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1119,(R (R Z5312 u22 22) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2013 71),Z6502,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3321,Z7630,Z3321,Z3321⟩⟩,⟨⟨(R Z491 u78 78),Z4614,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1358,Z5434,Z1358,Z1358⟩,⟨Z2310,Z6837,Z2310,Z2310⟩,Z3546⟩,⟨⟨Z657,(R (R Z4832 u50 50) u114 114),Z657,Z657⟩,⟨Z1566,(R Z5586 u127 127),Z1566,Z1566⟩,⟨(R u57 Z2521 57),Z7086,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4098 u50 50) u78 78) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z915 u114 114),(R (R (R Z5015 u50 50) u78 78) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1843 u44 44),(R Z5852 u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7442,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4387,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5339 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),(R (R Z6658 u44 44) u108 108),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3378,(R Z7777 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z535,(R (R Z4686 u50 50) u114 114),Z535,Z535⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5468,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u126 Z2382 126),(R (R Z6880 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3595⟩,⟨⟨(R u7 Z723 7),Z4869,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z5630,Z1606,Z1606⟩,⟨Z2640,(R (R Z7167 u44 44) u108 108),Z2640,Z2640⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3983 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z774,(R Z4938 u78 78),Z774,Z774⟩,⟨(R u1 Z1675 1),(R Z5707 u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R (R Z7274 u44 44) u99 99) u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4258,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5193 u22 22),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u117 Z1911 117),Z6058,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3071,Z7481,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),(R Z4467 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R (R Z5384 u50 50) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z6739,Z2136,Z2136⟩,⟨Z3445,(R Z7820 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4750 u78 78) u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5511,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2434,Z6944,Z2434,Z2434⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4022,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z808 u78 78),(R Z4957 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1760,(R (R Z5762 u50 50) u114 114),Z1760,Z1760⟩,⟨(R u56 (R u54 Z2879 54) 56),(R (R Z7316 u44 44) u108 108),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨Z296,Z4294,Z296,Z296⟩,⟨Z1054,(R (R Z5246 u22 22) u127 127),Z1054,Z1054⟩,⟨(R u7 Z1981 7),Z6370,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7584 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4566 u50 50) u114 114),Z456,Z456⟩,⟨Z1288,Z5419,Z1288,Z1288⟩,⟨Z2207,Z6791,Z2207,Z2207⟩,Z3495⟩,⟨⟨Z625,Z4801,Z625,Z625⟩,⟨(R u126 Z1533 126),(R Z5550 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2482,Z7059,Z2482,Z2482⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4074 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4985 u50 50) u78 78) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R (R Z5806 u50 50) u114 114) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2949 121),Z7409,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4346 u50 50) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u118 118),Z5319,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2030,Z6526,Z2030,Z2030⟩,⟨Z3333,(R Z7698 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z497,(R (R Z4628 u50 50) u114 114),Z497,Z497⟩,⟨(R Z1364 u28 28),Z5438,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6856 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4843 u50 50) u114 114),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1579,(R Z5601 u38 38),Z1579,Z1579⟩,⟨(R u121 Z2548 121),(R (R Z7114 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3835⟩⟩,⟨⟨⟨Z141,(R Z4114 u78 78),Z141,Z141⟩,⟨(R Z940 u20 20),(R Z5021 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1860,(R Z5868 u127 127),Z1860,Z1860⟩,⟨(R u57 Z3020 57),Z7458,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4414,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R (R Z5346 u50 50) u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),Z6682,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3386,(R Z7781 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z543,(R (R (R Z4691 u50 50) u114 114) u127 127),Z543,Z543⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5475 u50 50) u114 114),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2401,Z6899,Z2401,Z2401⟩,Z3611⟩,⟨⟨(R u71 Z739 71),(R (R Z4877 u50 50) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5637 u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2657,Z7191,Z2657,Z2657⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z779,(R Z4943 u78 78),Z779,Z779⟩,⟨(R u65 Z1703 65),(R (R Z5724 u38 38) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7285,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4266,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1009 84),(R Z5209 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1952,Z6094,Z1952,Z1952⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7485 u44 44) u108 108),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4506,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5392,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6760 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3452,(R (R (R Z7827 u44 44) u99 99) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u92 Z586 92),Z4784,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1475,(R (R Z5515 u50 50) u114 114),Z1475,Z1475⟩,⟨Z2449,(R (R Z6978 u44 44) u108 108),Z2449,Z2449⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),(R (R Z4965 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u114 114),Z5772,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2885 56),(R (R Z7366 u44 44) u108 108),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4312 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1067 117),(R (R (R Z5279 u22 22) u50 50) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),Z6398,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),Z7604,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z476,(R Z4586 u127 127),Z476,Z476⟩,⟨(R u92 Z1315 92),Z5424,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z6802 u44 44) u108 108),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3503⟩,⟨⟨Z644,(R Z4812 u127 127),Z644,Z644⟩,⟨(R u126 Z1544 126),(R Z5565 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2495,(R (R Z7064 u44 44) u108 108),Z2495,Z2495⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4083 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z4996 u50 50) u78 78) u114 114),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1824,Z5821,Z1824,Z1824⟩,⟨(R u121 Z2955 121),(R (R Z7419 u44 44) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4362,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5326 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2048,Z6598,Z2048,Z2048⟩,⟨Z3351,(R (R (R Z7714 u44 44) u99 99) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z512,(R (R Z4650 u50 50) u114 114),Z512,Z512⟩,⟨(R u92 Z1370 92),Z5452,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2334,(R Z6864 u99 99),Z2334,Z2334⟩,Z3570⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4853 u38 38) u50 50) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1590,Z5610,Z1590,Z1590⟩,⟨Z2619,(R (R Z7141 u44 44) u108 108),Z2619,Z2619⟩,Z3858⟩⟩,⟨⟨⟨Z163,(R Z4191 u22 22),Z163,Z163⟩,⟨(R u84 Z945 84),(R Z5029 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1868 u99 99) u108 108),Z5974,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u57 Z3030 57),(R (R Z7464 u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4420 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5352 u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6702,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R (R Z7792 u44 44) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z547,(R Z4735 u78 78),Z547,Z547⟩,⟨(R u92 Z1432 92),Z5486,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2407,Z6924,Z2407,Z2407⟩,Z3616⟩,⟨⟨(R u71 Z746 71),Z4887,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u92 Z1638 92),(R Z5646 u127 127),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2663 u99 99),Z7213,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z783,(R Z4947 u78 78),Z783,Z783⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z5736 u38 38),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7290,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),Z4276,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R Z5220 u22 22),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1961,(R (R Z6218 u44 44) u108 108),Z1961,Z1961⟩,⟨(R Z3118 u108 108),(R (R Z7535 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z441,(R Z4523 u38 38),Z441,Z441⟩,⟨(R u121 Z1270 121),Z5401,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2183 u108 108),(R Z6772 u99 99),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3469,(R Z7831 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z602,Z4791,Z602,Z602⟩,⟨Z1487,(R (R Z5526 u50 50) u114 114),Z1487,Z1487⟩,⟨(R Z2453 u127 127),(R (R Z7012 u44 44) u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4059 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z825 1),(R Z4972 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1771,(R Z5788 u127 127),Z1771,Z1771⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7390,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4319,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1107,(R Z5296 u22 22),Z1107,Z1107⟩,⟨(R u7 Z1996 7),(R (R Z6434 u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3317,(R (R Z7619 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4598 u50 50) u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1328 92),(R Z5430 u127 127),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z2240 u99 99) u108 108),(R (R Z6814 u44 44) u108 108),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3521⟩,⟨⟨(R Z650 u78 78),(R (R Z4820 u50 50) u114 114),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1556,(R (R Z5572 u50 50) u114 114),Z1556,Z1556⟩,⟨(R Z2503 u108 108),(R Z7075 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3760⟩⟩,⟨⟨⟨Z88,(R Z4089 u78 78),Z88,Z88⟩,⟨Z895,(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),Z895,Z895⟩,⟨Z1831,(R Z5837 u127 127),Z1831,Z1831⟩,⟨(R u121 Z2962 121),(R Z7437 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4371,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5333,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2067,(R Z6634 u99 99),Z2067,Z2067⟩,⟨Z3357,(R (R Z7728 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z519,(R Z4671 u127 127),Z519,Z519⟩,⟨(R u92 Z1376 92),(R (R Z5463 u38 38) u127 127),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R Z2345 u125 125),(R (R Z6874 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3579⟩,⟨⟨(R u7 Z716 7),Z4863,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1602 u127 127),(R (R Z5619 u50 50) u114 114),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2632,(R (R (R Z7154 u44 44) u99 99) u108 108),Z2632,Z2632⟩,Z3862⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4215 u22 22),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z952 84),(R (R Z5035 u78 78) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1893 u38 38),Z5998,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3034 57),(R Z7469 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4435,Z387,Z387⟩,⟨(R u56 Z1202 56),Z5373,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2115 121),Z6714,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3427,(R Z7798 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4739 u78 78),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5493 u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2415,(R (R Z6928 u44 44) u108 108),Z2415,Z2415⟩,Z3633⟩,⟨⟨Z754,(R (R (R Z4893 u50 50) u114 114) u127 127),Z754,Z754⟩,⟨(R u92 Z1649 92),(R (R Z5666 u50 50) u114 114),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u56 Z2671 56),(R (R Z7234 u44 44) u108 108),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3975 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z768,(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),Z768,Z768⟩,⟨(R u1 Z1666 1),(R (R Z5696 u50 50) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2701 84),Z7263,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z194,(R Z4246 u22 22),Z194,Z194⟩,⟨(R u92 (R u84 Z1001 84) 92),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u117 Z1903 117),Z6022,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3059 121),(R (R Z7475 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4448 u50 50) u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1222,Z5380,Z1222,Z1222⟩,⟨(R u121 Z2125 121),(R (R Z6727 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3437,(R (R Z7812 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨Z574,(R (R (R Z4745 u50 50) u78 78) u114 114),Z574,Z574⟩,⟨Z1447,(R Z5508 u127 127),Z1447,Z1447⟩,⟨Z2429,Z6941,Z2429,Z2429⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4012,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z805 u78 78),(R Z4954 u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1753,(R (R Z5755 u50 50) u114 114),Z1753,Z1753⟩,⟨(R u117 Z2863 117),Z7302,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z292,(R (R Z4290 u50 50) u114 114),Z292,Z292⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5240 u22 22),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1975 u118 118),(R (R Z6334 u44 44) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3206 126),(R (R Z7561 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z452,(R (R Z4550 u38 38) u127 127),Z452,Z452⟩,⟨(R u121 Z1279 121),(R Z5411 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2189,Z6788,Z2189,Z2189⟩,⟨Z3488,(R (R Z7845 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z615,(R Z4798 u127 127),Z615,Z615⟩,⟨(R Z1498 u125 125),Z5544,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7032 u44 44) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4067 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z849 65),(R Z4982 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5801 u127 127),Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z7406,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4331,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1124 u118 118),Z5313,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2018 71),(R Z6506 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,Z7631,Z3323,Z3323⟩⟩,⟨⟨(R Z492 u78 78),(R Z4618 u127 127),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1361,Z5435,Z1361,Z1361⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6849 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3547⟩,⟨⟨Z663,Z4833,Z663,Z663⟩,⟨Z1571,(R (R Z5592 u50 50) u114 114),Z1571,Z1571⟩,⟨(R u57 Z2522 57),(R (R Z7091 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4099 u50 50) u78 78) u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z917,(R Z5016 u78 78),Z917,Z917⟩,⟨(R Z1844 u44 44),(R (R Z5855 u50 50) u114 114),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7443,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4391,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),Z5342,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,Z6662,Z2078,Z2078⟩,⟨Z3382,(R (R (R Z7778 u44 44) u99 99) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z538,(R (R Z4687 u50 50) u114 114),Z538,Z538⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5471,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u126 Z2386 126),Z6892,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3596⟩,⟨⟨(R u7 Z725 7),(R (R Z4870 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1614,(R Z5631 u127 127),Z1614,Z1614⟩,⟨Z2644,(R (R Z7168 u44 44) u108 108),Z2644,Z2644⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3986,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z775,(R Z4939 u78 78),Z775,Z775⟩,⟨(R u65 Z1692 65),(R (R (R Z5711 u38 38) u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2758 117),(R Z7275 u99 99),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4259,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R (R Z5202 u22 22) u50 50) u114 114),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u117 Z1914 117),(R Z6074 u99 99),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7482,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4478,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),(R Z5389 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z6744 u44 44) u108 108),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3446,(R Z7822 u99 99),Z3446,Z3446⟩⟩,⟨⟨(R u92 Z580 92),(R Z4771 u22 22),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5512,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2438,(R (R Z6955 u44 44) u108 108),Z2438,Z2438⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4026 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z809,(R Z4958 u78 78),Z809,Z809⟩,⟨(R Z1761 u114 114),Z5766,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 (R u54 Z2881 54) 56),(R (R Z7328 u44 44) u108 108),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R Z297 u78 78),Z4306,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u117 Z1056 117),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1984 7),(R (R Z6386 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7598 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4567 u50 50) u114 114),Z459,Z459⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5420 u38 38),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),Z6798,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3498⟩,⟨⟨Z637,Z4803,Z637,Z637⟩,⟨(R u126 Z1535 126),(R Z5558 u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2488,Z7060,Z2488,Z2488⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4079 u38 38) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),(R Z4989 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R Z5810 u127 127),Z1819,Z1819⟩,⟨(R u121 Z2951 121),Z7412,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4347 u50 50) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u118 118),Z5320,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u56 Z2036 56),Z6530,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3337,(R (R Z7701 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z499,Z4642,Z499,Z499⟩,⟨(R Z1365 u28 28),Z5441,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2321 u61 61),Z6858,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3564⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4847,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1580,(R (R (R Z5602 u38 38) u50 50) u114 114),Z1580,Z1580⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7119,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3837⟩⟩,⟨⟨⟨Z156,(R (R Z4118 u78 78) u127 127),Z156,Z156⟩,⟨(R Z942 u20 20),(R Z5022 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1863,Z5954,Z1863,Z1863⟩,⟨(R u57 Z3021 57),Z7459,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4417 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5347,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),(R (R Z6690 u44 44) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3388,(R (R Z7783 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z544,Z4702,Z544,Z544⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5479,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2402,Z6902,Z2402,Z2402⟩,Z3613⟩,⟨⟨(R u71 Z740 71),Z4881,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5638 u50 50) u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2660 u99 99),(R (R Z7198 u44 44) u108 108),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3995,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z780,(R Z4944 u78 78),Z780,Z780⟩,⟨(R Z1706 u99 99),(R (R (R Z5726 u38 38) u50 50) u114 114),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7287 u44 44) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4271 u38 38),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5212 u22 22),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1954,Z6098,Z1954,Z1954⟩,⟨(R u92 Z3104 92),Z7488,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4510 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1250 57),Z5395,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2167,Z6764,Z2167,Z2167⟩,⟨Z3454,(R (R (R Z7828 u44 44) u99 99) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u92 Z589 92),Z4785,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1476,Z5516,Z1476,Z1476⟩,⟨(R Z2450 u127 127),(R (R Z6988 u44 44) u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4047 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R Z4966 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R (R Z5774 u50 50) u114 114),Z1767,Z1767⟩,⟨(R u56 Z2888 56),(R (R (R Z7379 u44 44) u99 99) u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z319 71),Z4314,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1070,(R Z5283 u22 22),Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z6406,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R (R Z7608 u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z481,(R Z4587 u127 127),Z481,Z481⟩,⟨(R u92 Z1316 92),(R (R Z5425 u50 50) u114 114),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6804,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3505⟩,⟨⟨(R Z646 u78 78),Z4813,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1547 u78 78),(R (R Z5566 u50 50) u114 114),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2500,Z7066,Z2500,Z2500⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4084 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5000 u78 78),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1825,(R (R Z5823 u50 50) u114 114),Z1825,Z1825⟩,⟨(R u121 Z2956 121),Z7420,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4366 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5327,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2057,(R Z6602 u99 99),Z2057,Z2057⟩,⟨Z3352,(R (R Z7719 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨Z514,(R (R Z4651 u50 50) u114 114),Z514,Z514⟩,⟨(R u92 Z1372 92),(R Z5453 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2336,(R (R (R Z6865 u44 44) u99 99) u108 108),Z2336,Z2336⟩,Z3572⟩,⟨⟨(R u7 Z710 7),Z4860,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1591,(R (R Z5611 u50 50) u114 114),Z1591,Z1591⟩,⟨Z2620,Z7143,Z2620,Z2620⟩,Z3859⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4194 u22 22),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z947 84),(R (R (R Z5030 u50 50) u78 78) u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5978,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u57 Z3031 57),Z7465,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4427 u38 38),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R (R Z5357 u50 50) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6706,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R (R Z7793 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z548,(R Z4736 u78 78),Z548,Z548⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5487 u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2409,(R Z6925 u99 99),Z2409,Z2409⟩,Z3618⟩,⟨⟨(R u71 Z748 71),(R Z4888 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u92 Z1643 92),(R Z5652 u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2664 u99 99),Z7218,(R Z2664 u99 99),(R Z2664 u99 99)⟩,(R Z3907 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4006 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z784,(R Z4950 u78 78),Z784,Z784⟩,⟨Z1740,(R (R Z5737 u38 38) u127 127),Z1740,Z1740⟩,⟨Z2825,Z7293,Z2825,Z2825⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4278,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5221 u22 22) u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1963,Z6222,Z1963,Z1963⟩,⟨(R u126 Z3200 126),Z7537,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z443,(R Z4527 u38 38),Z443,Z443⟩,⟨(R u121 Z1271 121),(R Z5402 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2185 u108 108),(R (R Z6775 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3470,(R (R Z7837 u44 44) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z603,Z4792,Z603,Z603⟩,⟨Z1490,(R Z5531 u127 127),Z1490,Z1490⟩,⟨Z2454,(R (R (R Z7018 u44 44) u99 99) u108 108),Z2454,Z2454⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4060 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4973 u50 50) u78 78) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1773,(R (R Z5790 u50 50) u114 114),Z1773,Z1773⟩,⟨(R u56 Z2897 56),(R (R Z7392 u44 44) u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4322,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1110,(R (R (R Z5298 u22 22) u50 50) u114 114),Z1110,Z1110⟩,⟨(R u7 Z1997 7),Z6438,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,(R (R Z7623 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4599 u50 50) u114 114),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1339,Z5431,Z1339,Z1339⟩,⟨(R Z2241 u99 99),(R Z6822 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3522⟩,⟨⟨Z651,(R Z4825 u127 127),Z651,Z651⟩,⟨Z1557,(R (R Z5575 u50 50) u114 114),Z1557,Z1557⟩,⟨(R Z2505 u108 108),Z7077,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4091 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R Z5012 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R (R Z5838 u50 50) u114 114),Z1834,Z1834⟩,⟨(R u121 Z2963 121),Z7439,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4372,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R (R Z5334 u50 50) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2069,(R (R (R Z6638 u44 44) u99 99) u108 108),Z2069,Z2069⟩,⟨Z3372,(R (R Z7729 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z523,(R (R Z4674 u50 50) u114 114),Z523,Z523⟩,⟨(R u92 Z1377 92),Z5465,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R Z2346 u125 125),Z6876,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),Z4866,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1603 u127 127),(R Z5624 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2633,(R Z7156 u99 99),Z2633,Z2633⟩,Z3863⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4218 u22 22),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z958,(R (R (R Z5036 u50 50) u78 78) u114 114),Z958,Z958⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z6002 u99 99),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z3046 121),(R (R (R Z7470 u44 44) u99 99) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4439,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5374,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2117 121),Z6715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,(R (R (R Z7799 u44 44) u99 99) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4741 u78 78),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5494 u50 50) u114 114),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2418,Z6930,Z2418,Z2418⟩,Z3635⟩,⟨⟨Z758,(R Z4897 u127 127),Z758,Z758⟩,⟨(R u92 Z1650 92),(R (R Z5674 u50 50) u114 114),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u56 Z2672 56),(R (R Z7244 u44 44) u108 108),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3976 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,(R (R Z4932 u22 22) u78 78),Z770,Z770⟩,⟨(R u1 Z1672 1),(R (R (R Z5697 u50 50) u114 114) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u84 Z2702 84),Z7264,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4254,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1002 84),(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1905 117),Z6026,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z3060 121),(R (R Z7479 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4462,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),(R Z5381 u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2126 121),Z6732,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3439,(R (R Z7813 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u92 Z575 92),(R Z4746 u78 78),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1461,Z5509,Z1461,Z1461⟩,⟨Z2431,(R (R Z6942 u44 44) u108 108),Z2431,Z2431⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4014,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z806 u78 78),(R (R Z4955 u38 38) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1756,(R Z5760 u127 127),Z1756,Z1756⟩,⟨(R u117 Z2864 117),(R (R Z7303 u44 44) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4291 u50 50) u114 114),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1050,(R (R (R Z5241 u22 22) u50 50) u114 114),Z1050,Z1050⟩,⟨(R Z1976 u118 118),Z6338,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3209 126),(R (R Z7562 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z453,(R (R Z4551 u38 38) u127 127),Z453,Z453⟩,⟨(R u121 Z1280 121),(R Z5417 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2200,(R (R Z6789 u44 44) u108 108),Z2200,Z2200⟩,⟨Z3489,(R (R Z7849 u44 44) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z620,Z4799,Z620,Z620⟩,⟨(R Z1499 u125 125),(R (R Z5545 u50 50) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z7049 u44 44) u108 108),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4070 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z851 65),(R Z4983 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1790,(R (R Z5802 u50 50) u114 114),Z1790,Z1790⟩,⟨(R u57 Z2947 57),(R (R Z7407 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4334,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1125 u118 118),Z5314,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z6518 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,(R (R Z7639 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨Z493,(R Z4619 u127 127),Z493,Z493⟩,⟨(R Z1362 u28 28),Z5436,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6852 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3548⟩,⟨⟨(R Z673 u30 30),Z4836,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1572,Z5596,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7098,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4100 u50 50) u78 78) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z935,(R Z5019 u78 78),Z935,Z935⟩,⟨Z1856,(R (R (R Z5856 u50 50) u114 114) u127 127),Z1856,Z1856⟩,⟨Z3018,(R Z7454 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4398 u50 50) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5344,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),Z6666,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3384,(R Z7779 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z540,(R (R Z4688 u50 50) u114 114),Z540,Z540⟩,⟨(R u92 Z1426 92),(R Z5472 u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u126 Z2388 126),(R Z6894 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3609⟩,⟨⟨(R u71 Z733 71),(R Z4875 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5632 u50 50) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z7179,Z2646,Z2646⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3988,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z777,(R Z4940 u78 78),Z777,Z777⟩,⟨(R u65 Z1694 65),(R Z5718 u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2761 117),(R (R Z7279 u44 44) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4262,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5203 u22 22),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1919,(R (R Z6086 u44 44) u108 108),Z1919,Z1919⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7483 u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4490 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5390,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6748,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3447,(R (R (R Z7823 u44 44) u99 99) u108 108),Z3447,Z3447⟩⟩,⟨⟨Z583,(R Z4777 u22 22),Z583,Z583⟩,⟨(R (R Z1472 u30 30) u61 61),Z5513,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2440,Z6959,Z2440,Z2440⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4030,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z810 u78 78),(R (R (R Z4960 u50 50) u78 78) u114 114),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1762 u114 114),(R Z5767 u127 127),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R (R Z7339 u44 44) u108 108),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4310 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1986 7),Z6390,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7601 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z462,Z4570,Z462,Z462⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5421,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),(R Z6799 u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3500⟩,⟨⟨Z638,(R (R Z4807 u50 50) u114 114),Z638,Z638⟩,⟨(R u126 Z1539 126),(R (R Z5560 u50 50) u114 114),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2489,(R Z7061 u99 99),Z2489,Z2489⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4081 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,(R (R Z4990 u78 78) u127 127),Z859,Z859⟩,⟨Z1821,(R Z5816 u127 127),Z1821,Z1821⟩,⟨(R u121 Z2952 121),Z7414,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4348 u50 50) u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R (R Z5321 u50 50) u114 114),Z1129,Z1129⟩,⟨(R u56 Z2038 56),(R (R Z6586 u44 44) u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3339,Z7703,Z3339,Z3339⟩⟩,⟨⟨Z500,(R Z4646 u127 127),Z500,Z500⟩,⟨(R Z1366 u28 28),(R Z5442 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2323,(R (R Z6859 u44 44) u108 108),Z2323,Z2323⟩,Z3566⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4850 u38 38),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1581,(R (R Z5607 u38 38) u127 127),Z1581,Z1581⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7124 u44 44) u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3841⟩⟩,⟨⟨⟨Z159,(R (R Z4119 u78 78) u127 127),Z159,Z159⟩,⟨Z943,(R (R (R Z5023 u50 50) u78 78) u114 114),Z943,Z943⟩,⟨(R (R Z1865 u99 99) u108 108),Z5958,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u57 Z3022 57),Z7460,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4418 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5350,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R (R Z6694 u44 44) u108 108),Z2083,Z2083⟩,⟨Z3390,(R (R Z7787 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z545,(R Z4730 u127 127),Z545,Z545⟩,⟨(R u92 Z1430 92),(R Z5480 u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2403,(R (R Z6913 u44 44) u108 108),Z2403,Z2403⟩,Z3614⟩,⟨⟨(R u71 Z742 71),(R Z4882 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5641 u50 50) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2661,Z7200,Z2661,Z2661⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z781,(R Z4945 u78 78),Z781,Z781⟩,⟨Z1712,(R (R Z5731 u38 38) u127 127),Z1712,Z1712⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7288 u44 44) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z247,Z4274,Z247,Z247⟩,⟨(R u92 (R u84 Z1011 84) 92),(R Z5214 u22 22),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1955,(R Z6142 u99 99),Z1955,Z1955⟩,⟨(R u92 Z3106 92),(R (R Z7497 u44 44) u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z436,(R Z4515 u38 38),Z436,Z436⟩,⟨(R u57 Z1253 57),(R Z5396 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2171,Z6768,Z2171,Z2171⟩,⟨Z3456,(R (R (R Z7829 u44 44) u99 99) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z594 u108 108),Z4786,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1479,Z5519,Z1479,Z1479⟩,⟨(R Z2451 u127 127),(R (R Z7005 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4055 u22 22) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z821 1),(R Z4969 u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1768,(R (R Z5777 u50 50) u114 114),Z1768,Z1768⟩,⟨(R u56 (R u54 Z2890 54) 56),(R (R Z7384 u44 44) u108 108),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u71 Z320 71),Z4315,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1104,(R (R (R Z5286 u22 22) u50 50) u114 114),Z1104,Z1104⟩,⟨(R u7 Z1993 7),Z6414,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3306 126),(R (R (R Z7614 u44 44) u99 99) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z482,Z4590,Z482,Z482⟩,⟨(R u92 Z1317 92),Z5426,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2238 u108 108),Z6806,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3517⟩,⟨⟨(R Z647 u78 78),Z4814,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1553,Z5570,Z1553,Z1553⟩,⟨(R Z2501 u108 108),Z7073,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4086 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),(R (R Z5001 u78 78) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1828,(R (R Z5826 u50 50) u114 114),Z1828,Z1828⟩,⟨(R u121 Z2957 121),Z7421,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4367 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5330,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2058,(R (R Z6614 u44 44) u108 108),Z2058,Z2058⟩,⟨Z3353,(R (R Z7723 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨Z515,Z4666,Z515,Z515⟩,⟨(R u92 Z1373 92),(R Z5455 u38 38),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2342 u125 125),(R Z6867 u99 99),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3574⟩,⟨⟨(R u7 Z713 7),Z4861,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,Z5615,Z1600,Z1600⟩,⟨Z2623,Z7144,Z2623,Z2623⟩,Z3860⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4195 u22 22),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z948 84),(R Z5031 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1870 u108 108),Z5986,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u57 Z3032 57),Z7466,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4431,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z5364 u38 38),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z6710,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3424,Z7794,Z3424,Z3424⟩⟩,⟨⟨Z551,(R Z4737 u78 78),Z551,Z551⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5488 u50 50) u114 114),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2412,Z6926,Z2412,Z2412⟩,Z3619⟩,⟨⟨(R u71 Z749 71),(R (R Z4889 u50 50) u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u92 Z1644 92),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R Z2665 u99 99),(R (R Z7223 u44 44) u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4007 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z791,(R (R Z4951 u78 78) u127 127),Z791,Z791⟩,⟨Z1743,(R (R (R Z5738 u38 38) u50 50) u114 114),Z1743,Z1743⟩,⟨(R u56 Z2830 56),Z7298,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4279,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u84 Z1019 84),(R Z5222 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1965,Z6226,Z1965,Z1965⟩,⟨(R u126 Z3202 126),(R (R Z7542 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z446,(R (R (R Z4530 u38 38) u50 50) u114 114),Z446,Z446⟩,⟨(R u121 Z1274 121),(R (R Z5403 u50 50) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2186 u108 108),Z6785,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3471,(R (R Z7838 u44 44) u108 108),Z3471,Z3471⟩⟩,⟨⟨Z605,(R (R Z4793 u50 50) u114 114),Z605,Z605⟩,⟨(R Z1495 u125 125),(R (R (R Z5536 u38 38) u50 50) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2463,(R (R Z7023 u44 44) u108 108),Z2463,Z2463⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4062 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z843 65),(R Z4977 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z5794,Z1779,Z1779⟩,⟨(R u57 Z2939 57),(R (R Z7393 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4326 u38 38),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1113,(R (R (R Z5301 u22 22) u50 50) u114 114),Z1113,Z1113⟩,⟨(R u71 Z2007 71),Z6442,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,(R (R Z7627 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4600 u50 50) u114 114),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1341,(R Z5432 u38 38),Z1341,Z1341⟩,⟨Z2295,(R (R Z6825 u44 44) u108 108),Z2295,Z2295⟩,Z3524⟩,⟨⟨Z653,Z4828,Z653,Z653⟩,⟨Z1560,(R (R (R Z5576 u50 50) u114 114) u127 127),Z1560,Z1560⟩,⟨(R Z2506 u108 108),(R (R Z7078 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4093 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),(R Z5013 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1837,(R (R Z5841 u50 50) u114 114),Z1837,Z1837⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7440 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4383,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),Z5335,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2071,(R Z6642 u99 99),Z2071,Z2071⟩,⟨Z3373,(R (R Z7772 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z526,(R (R Z4675 u50 50) u114 114),Z526,Z526⟩,⟨Z1393,Z5466,Z1393,Z1393⟩,⟨(R u126 Z2377 126),(R (R Z6878 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R Z4867 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1604 u127 127),Z5625,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2634,(R (R Z7159 u44 44) u108 108),Z2634,Z2634⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4230 u22 22) u50 50) u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z969,(R Z5040 u78 78),Z969,Z969⟩,⟨Z1899,Z6006,Z1899,Z1899⟩,⟨(R u121 Z3047 121),(R Z7471 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4443,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1209 84),Z5375,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2119 121),Z6716,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,(R Z7801 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4742 u78 78),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1439 92),(R (R Z5497 u50 50) u114 114),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2423,Z6937,Z2423,Z2423⟩,Z3642⟩,⟨⟨Z759,(R Z4903 u127 127),Z759,Z759⟩,⟨(R u92 Z1651 92),(R (R Z5681 u50 50) u114 114),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2674,Z7246,Z2674,Z2674⟩,Z3967⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3982 u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,(R Z4937 u78 78),Z771,Z771⟩,⟨(R u1 Z1674 1),Z5700,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u84 Z2712 84),(R (R Z7268 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4255,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1003 84),(R (R Z5056 u78 78) u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u117 Z1909 117),Z6054,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z3069 u127 127),Z7480,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4466 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5382,Z1235,Z1235⟩,⟨(R u121 Z2128 121),Z6733,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3443,(R (R (R Z7819 u44 44) u99 99) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z577,(R Z4749 u78 78),Z577,Z577⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5510 u38 38),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2432,Z6943,Z2432,Z2432⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z807 u78 78),(R Z4956 u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1759 u114 114),Z5761,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7305,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4292 u50 50) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u117 Z1053 117),(R Z5245 u22 22),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7574 u44 44) u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z454,Z4554,Z454,Z454⟩,⟨Z1282,Z5418,Z1282,Z1282⟩,⟨Z2204,Z6790,Z2204,Z2204⟩,⟨Z3491,Z7852,Z3491,Z3491⟩⟩,⟨⟨Z621,Z4800,Z621,Z621⟩,⟨(R u126 Z1530 126),Z5549,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7053,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4071 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z853 65),(R Z4984 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R (R Z5805 u50 50) u114 114),Z1791,Z1791⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7408,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z4338,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u118 118),Z5317,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2023 71),Z6522,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3326,(R (R Z7656 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z496,(R (R Z4627 u50 50) u114 114),Z496,Z496⟩,⟨(R Z1363 u28 28),(R (R Z5437 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6854,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4837 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1574,(R Z5597 u127 127),Z1574,Z1574⟩,⟨(R u121 Z2547 121),(R (R Z7103 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4102 u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z938 u20 20),(R (R Z5020 u78 78) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1857,(R (R (R Z5862 u50 50) u114 114) u127 127),Z1857,Z1857⟩,⟨(R u57 Z3019 57),(R (R Z7457 u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4399 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5345,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),(R (R Z6674 u44 44) u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3385,(R Z7780 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z541,(R (R (R Z4690 u50 50) u114 114) u127 127),Z541,Z541⟩,⟨(R u92 Z1427 92),Z5473,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u126 Z2391 126),(R (R Z6897 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3610⟩,⟨⟨(R u71 Z736 71),Z4876,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5636,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2652,(R (R Z7184 u44 44) u108 108),Z2652,Z2652⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3990,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z778,(R Z4942 u78 78),Z778,Z778⟩,⟨(R u65 Z1695 65),(R (R (R Z5719 u38 38) u50 50) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2764 117),(R (R Z7283 u44 44) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4263,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5208 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1951,Z6090,Z1951,Z1951⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7484 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4492 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R (R Z5391 u50 50) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6757 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3451,(R Z7825 u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u92 Z584 92),(R (R (R Z4778 u22 22) u50 50) u114 114),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R Z1473 u61 61),Z5514,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2448 u127 127),(R (R Z6967 u44 44) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3666⟩⟩,⟨⟨⟨Z35,Z4042,Z35,Z35⟩,⟨Z811,(R Z4964 u78 78),Z811,Z811⟩,⟨(R Z1763 u114 114),(R (R Z5768 u50 50) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2884 56),(R (R Z7349 u44 44) u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4311 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1064 117),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1987 7),Z6394,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7603,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z470,Z4582,Z470,Z470⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5422,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2213 u44 44),Z6800,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3501⟩,⟨⟨Z641,Z4808,Z641,Z641⟩,⟨(R u126 Z1541 126),Z5564,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2490,Z7063,Z2490,Z2490⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4082 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z864,(R Z4995 u78 78),Z864,Z864⟩,⟨Z1822,(R (R Z5817 u50 50) u114 114),Z1822,Z1822⟩,⟨(R u121 Z2953 121),Z7418,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z334,Z4350,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5322,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),Z6594,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3341,(R (R Z7708 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z503,(R Z4647 u127 127),Z503,Z503⟩,⟨(R u92 Z1369 92),(R (R Z5448 u50 50) u114 114),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2325,Z6861,Z2325,Z2325⟩,Z3569⟩,⟨⟨Z705,(R Z4852 u38 38),Z705,Z705⟩,⟨Z1582,Z5609,Z1582,Z1582⟩,⟨Z2613,(R Z7138 u99 99),Z2613,Z2613⟩,Z3854⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4190 u22 22),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z944 84),(R (R Z5028 u78 78) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1866 u99 99) u108 108),Z5970,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u57 Z3029 57),(R Z7461 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4419 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R Z5351 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),(R (R Z6698 u44 44) u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R (R Z7791 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z546,(R (R Z4734 u22 22) u78 78),Z546,Z546⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5482 u50 50) u114 114),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2404,Z6923,Z2404,Z2404⟩,Z3615⟩,⟨⟨(R u71 Z745 71),(R (R Z4883 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u92 Z1633 92),(R (R (R Z5642 u50 50) u114 114) u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2662 u99 99),(R (R Z7211 u44 44) u108 108),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3999,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,(R (R (R Z4946 u50 50) u78 78) u114 114),Z782,Z782⟩,⟨(R Z1734 u38 38),(R (R (R Z5732 u38 38) u50 50) u114 114),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z7289 u44 44) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z268 u22 22),Z4275,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R (R Z5216 u22 22) u50 50) u114 114),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1957,(R (R Z6154 u44 44) u108 108),Z1957,Z1957⟩,⟨(R u92 Z3115 92),(R (R Z7518 u44 44) u108 108),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z440,(R Z4518 u38 38),Z440,Z440⟩,⟨(R u121 Z1268 121),(R (R Z5397 u50 50) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2180,Z6770,Z2180,Z2180⟩,⟨Z3458,(R Z7830 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z599,Z4789,Z599,Z599⟩,⟨Z1481,(R Z5520 u127 127),Z1481,Z1481⟩,⟨(R Z2452 u127 127),Z7007,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4058 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z823 1),(R Z4971 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1770,(R (R (R Z5778 u50 50) u114 114) u127 127),Z1770,Z1770⟩,⟨(R u56 (R u54 Z2891 54) 56),(R (R Z7388 u44 44) u108 108),(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u71 Z321 71),Z4318,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1105,(R (R (R Z5292 u22 22) u50 50) u114 114),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z6422 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7615 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z486,Z4594,Z486,Z486⟩,⟨(R u92 Z1326 92),Z5429,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6811 u99 99),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3519⟩,⟨⟨(R Z649 u78 78),Z4816,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1554,(R Z5571 u127 127),Z1554,Z1554⟩,⟨(R Z2502 u108 108),Z7074,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3759⟩⟩,⟨⟨⟨Z87,(R Z4087 u78 78),Z87,Z87⟩,⟨(R u84 Z892 84),(R (R Z5005 u38 38) u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1830,(R (R (R Z5827 u50 50) u114 114) u127 127),Z1830,Z1830⟩,⟨(R u121 Z2961 121),(R (R Z7430 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4370,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5332,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2061,Z6622,Z2061,Z2061⟩,⟨Z3355,(R (R Z7727 u44 44) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z518,(R Z4670 u127 127),Z518,Z518⟩,⟨(R u92 Z1375 92),(R (R (R Z5458 u38 38) u50 50) u114 114),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2344 u125 125),(R (R Z6870 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3575⟩,⟨⟨(R u7 Z714 7),(R (R Z4862 u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1601 u127 127),(R Z5616 u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2629,(R (R Z7148 u44 44) u108 108),Z2629,Z2629⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4203 u22 22),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z950 84),(R Z5034 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z7468 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z386,Z4434,Z386,Z386⟩,⟨Z1182,(R (R (R Z5367 u38 38) u50 50) u114 114),Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z6713,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3425,Z7796,Z3425,Z3425⟩⟩,⟨⟨Z557,(R Z4738 u78 78),Z557,Z557⟩,⟨(R u92 Z1436 92),Z5492,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2413,Z6927,Z2413,Z2413⟩,Z3620⟩,⟨⟨(R u71 Z751 71),(R (R Z4892 u50 50) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1646,(R Z5661 u38 38),Z1646,Z1646⟩,⟨Z2666,Z7232,Z2666,Z2666⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z802,(R Z4952 u78 78),Z802,Z802⟩,⟨Z1749,(R (R (R Z5741 u38 38) u50 50) u114 114),Z1749,Z1749⟩,⟨(R u56 Z2833 56),Z7299,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z285,Z4282,Z285,Z285⟩,⟨Z1023,(R (R (R Z5229 u22 22) u50 50) u114 114),Z1023,Z1023⟩,⟨(R Z1971 u118 118),Z6282,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3203 126),(R (R (R Z7548 u44 44) u99 99) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z447,(R (R (R Z4531 u38 38) u50 50) u114 114),Z447,Z447⟩,⟨(R u121 Z1276 121),(R (R Z5406 u50 50) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2187,(R Z6786 u99 99),Z2187,Z2187⟩,⟨Z3472,(R (R Z7843 u44 44) u108 108),Z3472,Z3472⟩⟩,⟨⟨Z606,Z4794,Z606,Z606⟩,⟨(R Z1496 u125 125),(R (R Z5541 u38 38) u127 127),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7027 u44 44) u108 108),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4063 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z845 65),(R (R Z4978 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R (R Z5796 u50 50) u114 114),Z1782,Z1782⟩,⟨(R u57 Z2940 57),(R (R Z7394 u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4327 u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1116,(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2012 71),Z6482,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3320,(R (R Z7628 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z490,Z4602,Z490,Z490⟩,⟨Z1355,Z5433,Z1355,Z1355⟩,⟨Z2308,(R (R Z6835 u44 44) u108 108),Z2308,Z2308⟩,Z3545⟩,⟨⟨Z654,Z4829,Z654,Z654⟩,⟨Z1562,(R Z5580 u127 127),Z1562,Z1562⟩,⟨Z2507,Z7080,Z2507,Z2507⟩,Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4095 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z5014 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1839 u44 44),(R (R (R Z5842 u50 50) u114 114) u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7441,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4386,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5338,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2074,(R Z6646 u99 99),Z2074,Z2074⟩,⟨Z3375,Z7774,Z3375,Z3375⟩⟩,⟨⟨Z529,(R (R Z4676 u50 50) u114 114),Z529,Z529⟩,⟨(R u92 Z1421 92),(R (R Z5467 u50 50) u114 114),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u126 Z2380 126),(R (R Z6879 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3593⟩,⟨⟨(R u7 Z722 7),Z4868,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1605 u127 127),(R (R Z5626 u50 50) u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2635,(R (R Z7163 u44 44) u108 108),Z2635,Z2635⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z4231 u22 22) u50 50) u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z997 84),(R (R Z5041 u78 78) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1900 117),(R (R Z6014 u44 44) u108 108),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z3048 121),(R Z7472 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4446 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),(R (R Z5376 u50 50) u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),(R Z6724 u99 99),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3433,(R (R Z7808 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4743 u78 78),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R (R Z5498 u50 50) u114 114) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2426,Z6938,Z2426,Z2426⟩,Z3645⟩,⟨⟨Z761,(R (R Z4924 u22 22) u78 78),Z761,Z761⟩,⟨Z1656,(R (R Z5687 u50 50) u114 114),Z1656,Z1656⟩,⟨(R u56 Z2683 56),(R Z7258 u99 99),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z3971 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30022 ok30022)
