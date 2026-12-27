import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38979 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (node (lf 4228112407) (lf 112159515082828) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 864791191529979958) (lf 1564735) (lf 1564735)) (node (lf 1576312652513886286) (lf 1103496269055787046) (lf 1576312652513886286) (lf 1576312652513886286))) (node (node (lf 10268778629) (lf 3391845) (lf 10268778629) (lf 10268778629)) (node (lf 12416508041) (lf 837768496938434612) (lf 12416508041) (lf 12416508041)) (node (lf 112713432342661) (lf 918839884616663104) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 6494019600652427411464) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 109961632866332) (lf 2214731785) (lf 2214731785)) (node (lf 4228259887) (lf 819740900799725596) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 1053958868151599188) (lf 44535388921869) (lf 44535388921869)) (node (lf 7583965233) (lf 909808493555613716) (lf 7583965233) (lf 7583965233))) (node (node (lf 100615985504407) (lf 837769595577647158) (lf 100615985504407) (lf 100615985504407)) (node (lf 65425170161703) (lf 1008900881242652716) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698586323) (lf 1103496267310956556) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 1044936279760633894) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335429) (lf 3408193) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225552) (lf 1035947770391609434) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953575583) (lf 9150566945342316298294) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 134702926594110) (lf 14967070879) (lf 14967070879))) (node (node (lf 42334217805837) (lf 3375481) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044936279761125512) (lf 105563317633088) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512067) (lf 981896882375311436) (lf 13490512067) (lf 13490512067)) (node (lf 15638257865) (lf 7674512144379207122956) (lf 15638257865) (lf 15638257865))) (node (node (lf 5570207763) (lf 810742494416699403) (lf 5570207763) (lf 5570207763)) (node (lf 16040452263) (lf 1008916278163537948) (lf 16040452263) (lf 16040452263)) (node (lf 990906280989769868) (lf 1053962167089184858) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007253) (lf 792718200034033690) (lf 2007253) (lf 2007253))) (node (node (lf 32437673631771) (lf 1116992772475125814) (lf 32437673631771) (lf 32437673631771)) (node (lf 855784546461073558) (lf 7084387492795500675124) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1098995421161226388) (lf 1103473178237517846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227925) (lf 8191291225207982391364) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275619) (lf 9329049700) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691389105) (lf 9150449853951027707962) (lf 106115691389105) (lf 106115691389105)) (node (lf 1153045214564942032) (lf 1103496271069052996) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980976582794) (lf 98966247473159) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 1053958871238656084) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 1053968770064531558) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071985919098699946) (lf 101164465258508) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10182836931262867980292) (lf 94564711235595) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460881) (lf 1035913683048103964) (lf 12953460881) (lf 12953460881)) (node (lf 14966989007) (lf 1117019159479058534) (lf 14966989007) (lf 14966989007)) (node (lf 1810621) (lf 855785094605422618) (lf 1810621) (lf 1810621))) (node (node (lf 8043618172539944263818) (lf 1116994971229945914) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 954873084245606452) (lf 16711688377) (lf 16711688377)) (node (lf 189124053827668) (lf 1103503964831989786) (lf 189124053827668) (lf 189124053827668)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3342681) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 774704908015599644) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624729795) (lf 1008908577824047162) (lf 13624729795) (lf 13624729795)) (node (lf 6778560549) (lf 1103512766159634536) (lf 6778560549) (lf 6778560549))) (node (node (lf 1302673) (lf 10201366539) (lf 1302673) (lf 1302673)) (node (lf 26941055082509) (lf 900814493943431196) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 9150593979034708475980) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 882806691430170636) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670533) (lf 954862086109429812) (lf 117108525670533) (lf 117108525670533)) (node (lf 1482805) (lf 837764096207568940) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 1103496267042521096) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248821441) (lf 828753601907441700) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386137229) (lf 1116998270033264704) (lf 103914386137229) (lf 103914386137229)) (node (lf 855787295844221098) (lf 9150566944242804670516) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867162) (lf 1103478676735262756) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326247)))) (node (node (node (node (lf 548869) (lf 3522871) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 1008922874092453972) (lf 12819095707) (lf 12819095707)) (node (lf 35738356211759) (lf 109963377410102) (lf 35738356211759) (lf 35738356211759)) (node (lf 1576312652513787934) (lf 1103478677137915946) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 13490135177) (lf 3457387) (lf 13490135177) (lf 13490135177)) (node (lf 11879620745) (lf 981883685014552628) (lf 11879620745) (lf 11879620745)) (node (lf 7822338331541218279556) (lf 9150539929242110165056) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071984270166999206) (lf 5534689831825006821388) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 5436088337) (lf 954848888546885643) (lf 5436088337) (lf 5436088337)) (node (lf 7449468971) (lf 7527109337371195686940) (lf 7449468971) (lf 7449468971)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 7453250299084138692628) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 918834384642424843) (lf 12282224791) (lf 12282224791)) (node (lf 11437512780695877238806) (lf 1116987273641754668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 1103472078591655956) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 855785095679164458) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 2886000675) (lf 123154362826848) (lf 2886000675) (lf 2886000675)) (node (lf 12819325103) (lf 9150593966940080570422) (lf 12819325103) (lf 12819325103)) (node (lf 1826975) (lf 134704134553680) (lf 1826975) (lf 1826975))) (node (node (lf 81000834017453136398098442) (lf 3506553) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32438747504683) (lf 123158725328992) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503794375) (lf 116561655136340) (lf 15503794375) (lf 15503794375)) (node (lf 7181459499) (lf 5682272791614206427148) (lf 7181459499) (lf 7181459499))) (node (node (lf 12013707411) (lf 837764092583575563) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446959) (lf 918820092602056732) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436465227) (lf 123152819322976) (lf 5436465227) (lf 5436465227)) (node (lf 7986798647) (lf 828752501724708890) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 918836583665713163) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 8264979113515059462196) (lf 12953526455) (lf 12953526455)) (node (lf 14967005335) (lf 1103489670912180246) (lf 14967005335) (lf 14967005335)) (lf 3211543))) (node (node (node (lf 2483200005) (lf 3211601) (lf 2483200005) (lf 2483200005)) (node (lf 11611185315) (lf 126452897808486) (lf 11611185315) (lf 11611185315)) (node (lf 1153027620231151792) (lf 109963645943866) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6913040483) (lf 1103492972668338246) (lf 6913040483) (lf 6913040483))) (node (node (lf 385041) (lf 102264783069242) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 1035951069798908000) (lf 129205167022243) (lf 129205167022243)) (node (lf 8560226109437932765320) (lf 136352864600176) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 876589) (lf 7010501415318493364236) (lf 876589) (lf 876589))) (node (node (lf 99516071190675) (lf 94567329038380) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959857203) (lf 1035913683719208988) (lf 3959857203) (lf 3959857203)) (node (lf 16040714443) (lf 1103464381204840456) (lf 16040714443) (lf 16040714443)) (node (lf 17248805055) (lf 8191264180520473935898) (lf 17248805055) (lf 17248805055))) (node (node (lf 18143888236565) (lf 918839886428602432) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 109963243290676) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275482) (lf 134701314785312) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178785))) (node (node (node (lf 319495) (lf 3490139) (lf 319495) (lf 319495)) (node (lf 12282355879) (lf 954848893110747164) (lf 12282355879) (lf 12282355879)) (node (lf 15235375299) (lf 1035930175722520634) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 6493884492663606050824) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433739) (lf 136349643497592) (lf 1433739) (lf 1433739)) (node (lf 103915460059301) (lf 900818891990007836) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314784459) (lf 1117004865827799116) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943847) (lf 8560199054298754662412) (lf 16040943847) (lf 16040943847))) (node (node (lf 7822122132367603810436) (lf 981883684142137396) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1387137825643986964) (lf 1008916279237279788) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085556881) (lf 1103463281961631756) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227907) (lf 8560081973902582349860) (lf 3227907) (lf 3227907))) (node (node (lf 990895282651873428) (lf 123158724870151) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 855786745484361882) (lf 1035926877187637300) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305051) (lf 1103490771363348516) (lf 15101305051) (lf 15101305051)) (lf 3309867)))) (node (node (node (node (lf 548875) (lf 3506491) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 1035944471856726100) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893935505438) (lf 918834387058524214) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321435) (lf 134702523875376) (lf 15101321435) (lf 15101321435))) (node (node (lf 221195) (lf 3285391) (lf 221195) (lf 221195)) (node (lf 15637717129) (lf 1116991673835913268) (lf 15637717129) (lf 15637717129)) (node (lf 954875284611965060) (lf 1008911877164236864) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1908841) (lf 6124985642184786214924) (lf 1908841) (lf 1908841))) (node (node (lf 14026940557) (lf 1008892087766876188) (lf 14026940557) (lf 14026940557)) (node (lf 11879702699) (lf 837755300114546716) (lf 11879702699) (lf 11879702699)) (node (lf 114912724082829) (lf 1008926170010091610) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 6272586621870053474326) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462601) (lf 981884783653765174) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 9150638997438796218412) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 134702523645972) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 909831590682116158) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 15235063971) (lf 123154631360608) (lf 15235063971) (lf 15235063971)) (node (lf 7084410014100092207262) (lf 1116992771199893558) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332689952801) (lf 1103489673596534846) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 954875281389813836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 119860190019674) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411962059) (lf 6125012663782550487052) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161207443) (lf 918828887084204043) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 954848889621086236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5302214727) (lf 1053965465624068192) (lf 5302214727) (lf 5302214727)) (node (lf 140754200461496) (lf 6494019610548032061466) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 120407194837147) (lf 981886979388424203) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297241) (lf 900825490670485556) (lf 136901614297241) (lf 136901614297241)) (node (lf 14899888278) (lf 1103473178505953306) (lf 14899888278) (lf 14899888278)) (lf 3326231))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 128651921064042) (lf 12148056197) (lf 12148056197)) (node (lf 4765294659) (lf 918836586081779770) (lf 4765294659) (lf 4765294659)) (node (lf 15772442819) (lf 1103512763877933126) (lf 15772442819) (lf 15772442819))) (node (node (lf 647179) (lf 112160387719244) (lf 647179) (lf 647179)) (node (lf 8633913990596238000266) (lf 128653061865572) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663051) (lf 9150539935839179931724) (lf 1663051) (lf 1663051)) (node (lf 827469) (lf 828753600296828940) (lf 827469) (lf 827469))) (node (node (lf 117110136283283) (lf 837768490630152203) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1116978477548830748) (lf 12148170915) (lf 12148170915)) (node (lf 1712209) (lf 1103473177297993736) (lf 1712209) (lf 1712209)) (node (lf 17181687998) (lf 104465953177632) (lf 17181687998) (lf 17181687998))) (node (node (lf 1279039888305635348) (lf 981890281211904064) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414164371814563866) (lf 918833287546896436) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610379350219) (lf 134703328296992) (lf 122610379350219) (lf 122610379350219)) (lf 3326241))) (node (node (node (lf 1368199) (lf 3244383) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 85772108431388) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953868503918561476612) (lf 1035930176393625658) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808136231) (lf 6272586614173472079880) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695903) (lf 810733698323546123) (lf 1695903) (lf 1695903)) (node (lf 846773498580123812) (lf 810733701544968220) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 129207314768067) (lf 1117004865827897420) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911055) (lf 6272586620770541846548) (lf 16040911055) (lf 16040911055))) (node (node (lf 7822230220957885309060) (lf 98965375451188) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 918828889500385324) (lf 101716973625493) (lf 101716973625493)) (node (lf 941365585509941392) (lf 1103473177566429196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 13422911600) (lf 1302559) (lf 1302559)) (node (lf 12685107357) (lf 1035926877858742324) (lf 12685107357) (lf 12685107357)) (node (lf 15101305045) (lf 1103509463061299236) (lf 15101305045) (lf 15101305045)) (lf 3244337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1117009265149542484) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575611) (lf 954863184077553718) (lf 12953575611) (lf 12953575611)) (node (lf 15101321423) (lf 1103492971191943216) (lf 15101321423) (lf 15101321423))) (node (node (lf 1269899) (lf 3359091) (lf 1269899) (lf 1269899)) (node (lf 15637880969) (lf 918836588766134330) (lf 15637880969) (lf 15637880969)) (node (lf 1468229558381068294) (lf 1116998268758032448) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 66528037642341) (lf 7010429357724455305228) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 936845489248239752) (lf 1053928081825431563) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11745452199) (lf 864776897073512476) (lf 11745452199) (lf 11745452199)) (node (lf 121510062301325) (lf 9150593986731289870426) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 855766396733489174) (lf 1859763) (lf 1859763))) (node (node (lf 828746454143238280) (lf 100064887078966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855785096552530086) (lf 7822239241346715402292) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1531270608053633044) (lf 1103492969312894996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 936859785516154954) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3227975) (lf 1089541) (lf 1089541)) (node (lf 12013887651) (lf 128649974808587) (lf 12013887651) (lf 12013887651)) (node (lf 175926223028256) (lf 900825491073138746) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490641) (lf 1103509464806129726) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552966797) (lf 85772107743243) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 112160387498060) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912455614601) (lf 126457259802724) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857656139978) (lf 7305604284502109274124) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1220629) (lf 981879282806915083) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 981870488190664732) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 1117019159478976612) (lf 7449731143) (lf 7449731143)) (node (lf 2105565) (lf 7453250302382673575962) (lf 2105565) (lf 2105565))) (node (node (lf 120409073901723) (lf 102263910334522) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 864790091213045812) (lf 12416622745) (lf 12416622745)) (node (lf 8120967253) (lf 1103489671180615706) (lf 8120967253) (lf 8120967253)) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3178841) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 136347495825415) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 954865383100809274) (lf 13356277955) (lf 13356277955)) (node (lf 6778806309) (lf 1103503968455868496) (lf 6778806309) (lf 6778806309))) (node (node (lf 647215) (lf 119856968712203) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 1117019161626607718) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 981896876469731404) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 8560054939110678544396) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516071190661) (lf 864790093830291508) (lf 99516071190661) (lf 99516071190661)) (node (lf 12282388627) (lf 810742498443296812) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298487312) (lf 1103486371437723656) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2105569) (lf 127555697704992) (lf 2105569) (lf 2105569))) (node (node (lf 86322065875085) (lf 105559827677195) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276715) (lf 954862084565925940) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066907) (lf 134705073340448) (lf 122610245066907) (lf 122610245066907)) (lf 3211559))) (node (node (node (lf 1188959098322862084) (lf 3440993) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637733541) (lf 1008900884732313644) (lf 15637733541) (lf 15637733541)) (node (lf 112713432342723) (lf 981894682815184960) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407277777095) (lf 936823494652723208) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1140957193) (lf 837755296490422283) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580074636) (lf 900819991501651996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8634058124478159274122) (lf 1008922871475208276) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856913457) (lf 7453178241490100633620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1252030384766599174) (lf 98963563118603) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 9002857884217955877012) (lf 954857686519414828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1103486371706159116) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 112159514984524) (lf 6375612447) (lf 6375612447)) (node (lf 12685058221) (lf 7822257256844736544822) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 1103486373450989606) (lf 14832803997) (lf 14832803997)) (lf 3375413))))) (node (node (node (node (node (lf 90117) (lf 3359031) (lf 90117) (lf 90117)) (node (lf 6375596055) (lf 1117004867103031372) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 954873084379824182) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913153249393756454942) (lf 1103503965637296166) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 13490004101) (lf 3359079) (lf 13490004101) (lf 13490004101)) (node (lf 15637880999) (lf 864790094702706740) (lf 15637880999) (lf 15637880999)) (node (lf 117111478853765) (lf 9150503900445091135552) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 828755799051681800) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 109961632899100) (lf 3288473609) (lf 3288473609)) (node (lf 7449485359) (lf 819740901605031964) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 116555749556308) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 936830091722489876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671562903) (lf 864791188308672523) (lf 10671562903) (lf 10671562903)) (node (lf 65424633159703) (lf 1008900882047959084) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 1103509461450686476) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 1071957877524906022) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597573) (lf 3440961) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 1053962168901124186) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 1008906378800791606) (lf 105015911309487) (lf 105015911309487)) (node (lf 14967070927) (lf 134703329247300) (lf 14967070927) (lf 14967070927))) (node (node (lf 80999653353768227677749252) (lf 3408249) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1044936280432230536) (lf 1116998270905679936) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 127007083520195) (lf 112163608625228) (lf 127007083520195) (lf 127007083520195)) (node (lf 16712016073) (lf 8191020978444014092300) (lf 16712016073) (lf 16712016073))) (node (node (lf 1812127763) (lf 810742500255236140) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 109961632579612) (lf 16040583343) (lf 16040583343)) (node (lf 990904631520952460) (lf 1117012562409291866) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007221) (lf 101165404782618) (lf 2007221) (lf 2007221))) (node (node (lf 50029859676187) (lf 864793387331960843) (lf 50029859676187) (lf 50029859676187)) (node (lf 106115288719541) (lf 900822192135553076) (lf 106115288719541) (lf 106115288719541)) (node (lf 9003002017000365523092) (lf 1103478675795738646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3277077))) (node (node (node (lf 1409392645) (lf 3195211) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 136348502524004) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194305118384) (lf 954873084648259642) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 140752589668560) (lf 1103503967650562116) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7527046286980775231620) (lf 98966247473163) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102816082649251) (lf 116558434009172) (lf 102816082649251) (lf 102816082649251)) (node (lf 128107132035209) (lf 126457259884646) (lf 128107132035209) (lf 128107132035209)) (node (lf 925803) (lf 855760899175350284) (lf 925803) (lf 925803))) (node (node (lf 10182981046450943836164) (lf 94567328940076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864788446912544912) (lf 1053928081826021404) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040730831) (lf 1117021358502314090) (lf 16040730831) (lf 16040730831)) (node (lf 140753864720572) (lf 909828290133966874) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 8043618171440365453450) (lf 1116994971498381370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184537) (lf 981894682009878580) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794139) (lf 1103509462390210586) (lf 1794139) (lf 1794139)) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745419427) (lf 837755302798901276) (lf 11745419427) (lf 11745419427)) (node (lf 14161600707) (lf 8634085135074296856634) (lf 14161600707) (lf 14161600707)) (node (lf 13134550210374361710628) (lf 5460866824533992112136) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1433745) (lf 10201686116) (lf 1433745) (lf 1433745)) (node (lf 3288703013) (lf 774704904525938716) (lf 3288703013) (lf 3288703013)) (node (lf 129206509478091) (lf 1035940071327170636) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143666798638) (lf 909828289194442764) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117110136348821) (lf 954862082686615563) (lf 117110136348821) (lf 117110136348821)) (node (lf 29140480991253) (lf 864785693166534700) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573321) (lf 1103503963624030216) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162371) (lf 828755800930730020) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 116561655005191) (lf 121506572181645) (lf 121506572181645)) (node (lf 855787295844221082) (lf 1008905279289163828) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253801626) (lf 134702523777060) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162411)))) (node (node (node (node (lf 155655) (lf 3359035) (lf 155655) (lf 155655)) (node (lf 14966579355) (lf 116557293060180) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211743) (lf 109963377508406) (lf 35738356211743) (lf 35738356211743)) (node (lf 1576312102422429726) (lf 134702523826218) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 7379382255801213173892) (lf 3162479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15637815461) (lf 1008905282778824756) (lf 15637815461) (lf 15637815461)) (node (lf 918844288368394372) (lf 981890278594658368) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1044962122311188646) (lf 5682263784414951669772) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5436219409) (lf 954848892238331932) (lf 5436219409) (lf 5436219409)) (node (lf 4228243495) (lf 7822257242551085383708) (lf 4228243495) (lf 4228243495)) (node (lf 5436448781) (lf 1053958868554301524) (lf 5436448781) (lf 5436448781)) (node (lf 811059) (lf 7674755343157132083220) (lf 811059) (lf 811059))) (node (node (lf 6715326495144419672198) (lf 918834388870463542) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091763) (lf 1035922479812231212) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728659) (lf 1103473178103300116) (lf 1728659) (lf 1728659)) (node (lf 3260685) (lf 1044936280029069354) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 11208532131) (lf 123152013983755) (lf 11208532131) (lf 11208532131)) (node (lf 12819325087) (lf 1035927976699265078) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 134705074077790) (lf 1843297) (lf 1843297))) (node (node (lf 86321394720901) (lf 3539321) (lf 86321394720901) (lf 86321394720901)) (node (lf 32438613270563) (lf 13423018084) (lf 32438613270563) (lf 32438613270563)) (node (lf 15503777987) (lf 116561655234644) (lf 15503777987) (lf 15503777987)) (node (lf 7181262891) (lf 6272568601973985820684) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161191059) (lf 837764098019508268) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446957) (lf 918820093407363100) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 1117015860944076896) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 7453223280784909303834) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 918836587893719098) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115288719513) (lf 837768493448773684) (lf 106115288719513) (lf 106115288719513)) (node (lf 14161600663) (lf 1103509462121775126) (lf 14161600663) (lf 14161600663)) (lf 3227927))) (node (node (node (lf 4630683653) (lf 3244369) (lf 4630683653) (lf 4630683653)) (node (lf 12148056227) (lf 126451354222603) (lf 12148056227) (lf 12148056227)) (node (lf 1153027620231119024) (lf 1117002671233892410) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772475619) (lf 1103496271203270726) (lf 15772475619) (lf 15772475619))) (node (node (lf 647185) (lf 105563317338119) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 123155503775840) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044945627757707400) (lf 8043735291414593568844) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 925797) (lf 7453223273088327909388) (lf 925797) (lf 925797))) (node (node (lf 117108257235091) (lf 1116987274916986924) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959873587) (lf 9150620974244193681436) (lf 3959873587) (lf 3959873587)) (node (lf 14966972615) (lf 1103466580228128776) (lf 14966972615) (lf 14966972615)) (node (lf 16040845503) (lf 101166210138144) (lf 16040845503) (lf 16040845503))) (node (node (lf 18143888236557) (lf 954868679756480523) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 1117002670831239220) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224209946) (lf 134701985955872) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211553))) (node (node (node (lf 581639) (lf 3539291) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 1008892088639291420) (lf 15503581351) (lf 15503581351)) (node (lf 8338874188302428700867) (lf 1053944574500438074) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 5682272789415183171592) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695883) (lf 136349643530360) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 7527082315773431414812) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439491) (lf 1035940071998275660) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407411994831) (lf 8781559983183671934988) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7822230220957885309074) (lf 1008905281906409524) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 169328347742228) (lf 109962706321452) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709085524113) (lf 1103466580496564236) (lf 123709085524113) (lf 123709085524113)) (node (lf 3252619) (lf 855785095276511268) (lf 3252619) (lf 3252619))) (node (node (lf 990895282651873420) (lf 13422878820) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559227) (lf 1053941275965554740) (lf 12953559227) (lf 12953559227)) (node (lf 14832853205) (lf 1103492970386636836) (lf 14832853205) (lf 14832853205)) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3522875) (lf 286739) (lf 286739)) (node (lf 35736342749213) (lf 1053958868151468043) (lf 35736342749213) (lf 35736342749213)) (node (lf 11732417495893667069982) (lf 9150503894947532996662) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321423) (lf 1103486374122078256) (lf 15101321423) (lf 15101321423))) (node (node (lf 352267) (lf 3309935) (lf 352267) (lf 352267)) (node (lf 12416589961) (lf 109963377836086) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 1035933474257403968) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 6272559594774731063308) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456905) (lf 85768618082315) (lf 11879456905) (lf 11879456905)) (node (lf 11879702695) (lf 9150422815860589019164) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849541) (lf 8486511200076538052698) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007251) (lf 7010456384819777716246) (lf 2007251) (lf 2007251))) (node (node (lf 101715094446217) (lf 1008906381418037302) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107859607) (lf 1116987273641852972) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933445) (lf 1103486372243030036) (lf 5704933445) (lf 5704933445)) (node (lf 3211535) (lf 909834889216999492) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 11476983971) (lf 1117015862219309152) (lf 11476983971) (lf 11476983971)) (node (lf 1581121) (lf 1035927977370370102) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 1103490773108179006) (lf 6510223393) (lf 6510223393))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 1008918476918358092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 119860190117978) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407411962027) (lf 6272586616372495335436) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 12013756563) (lf 918828891312324652) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333661712) (lf 8634031075386093895708) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6375989323) (lf 1117015860944175200) (lf 6375989323) (lf 6375989323)) (node (lf 136905574121656) (lf 828755800259641370) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 102814874558611) (lf 981886982677020730) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 7527136372163099492404) (lf 12953526453) (lf 12953526453)) (node (lf 14094483606) (lf 1103478676064174106) (lf 14094483606) (lf 14094483606)) (lf 3162395))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 128650377510923) (lf 99517413499013) (lf 99517413499013)) (node (lf 5033730115) (lf 9150503897146556252218) (lf 5033730115) (lf 5033730115)) (node (lf 15772442787) (lf 1103496271471706186) (lf 15772442787) (lf 15772442787))) (node (node (lf 385031) (lf 116558434197588) (lf 385031) (lf 385031)) (node (lf 8633913991695749628042) (lf 10201464932) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033081294923) (lf 981896875664425036) (lf 50033081294923) (lf 50033081294923)) (node (lf 827437) (lf 7453232280287582666764) (lf 827437) (lf 827437))) (node (node (lf 86321931657349) (lf 837768496066019380) (lf 86321931657349) (lf 86321931657349)) (node (lf 12148170899) (lf 7084360466799689891884) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192781) (lf 1103475376321282056) (lf 62128917192781) (lf 62128917192781)) (node (lf 140753462083774) (lf 108863999754272) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 1279039888305635340) (lf 1008911876090232839) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1414162721943142426) (lf 9150503893848021368884) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350171) (lf 134703462531104) (lf 122610379350171) (lf 122610379350171)) (lf 3195173))) (node (node (node (lf 1630343) (lf 3277151) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 1116978479696379932) (lf 11879637157) (lf 11879637157)) (node (lf 11953940561512599404548) (lf 1053944574903140410) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 108203214782563847118798886) (lf 828747002958528520) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695919) (lf 810733704162213916) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 810733702350274588) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 981901273710936148) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911023) (lf 6493947549655459119124) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1035926879670681652) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 9150503889449974857772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008921229322190992) (lf 1103475376589717516) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3449251) (lf 8781442903887011250214) (lf 3449251) (lf 3449251))) (node (node (lf 2214846491) (lf 954875276826345483) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 9150620987438333214772) (lf 12953559221) (lf 12953559221)) (node (lf 15101305037) (lf 1103512761596231716) (lf 15101305037) (lf 15101305037)) (lf 3260721)))) (node (node (node (node (lf 1106053) (lf 3326271) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796176) (lf 1008926172627337306) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691372719) (lf 9150539923744552026166) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321375) (lf 1103496269726875696) (lf 15101321375) (lf 15101321375))) (node (node (lf 1400971) (lf 3391859) (lf 1400971) (lf 1400971)) (node (lf 828759099600830600) (lf 954865385785163834) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1468229558850871302) (lf 1035933474928508992) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1621357445551800420) (lf 7231790286609372577804) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1204243) (lf 1053928084040663068) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 864776897878818844) (lf 12819226795) (lf 12819226795)) (node (lf 121509793800333) (lf 119854284439642) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 828753600967917590) (lf 1728691) (lf 1728691))) (node (node (lf 101165338640520) (lf 1053942375476805643) (lf 101165338640520) (lf 101165338640520)) (node (lf 855785096552530070) (lf 8264961099116549947444) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 121510330671253) (lf 1103509461987557396) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326223) (lf 1044946176573243466) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3260743) (lf 872488965) (lf 872488965)) (node (lf 15235113123) (lf 128652189450340) (lf 15235113123) (lf 15235113123)) (node (lf 1441187619047604256) (lf 7527136375461634375738) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214564942032) (lf 1103512763341062206) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 6346382602072256233604) (lf 85772108652572) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 1117004867975446604) (lf 129204361732267) (lf 129204361732267)) (node (lf 128106595147913) (lf 128656283091044) (lf 128106595147913) (lf 128106595147913)) (node (lf 130857656139946) (lf 7453178237092054122508) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 46732801122323) (lf 981879286095626284) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 1008892085149630492) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 128650377511012) (lf 7449862223) (lf 7449862223)) (node (lf 2105533) (lf 7674611231267590848538) (lf 2105533) (lf 2105533))) (node (node (lf 120409073868947) (lf 1053944574500093963) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 8486367063997741006900) (lf 16711622837) (lf 16711622837)) (node (lf 23086235732) (lf 1103490770692259866) (lf 23086235732) (lf 23086235732)) (lf 3326235))) (node (node (node (lf 13221601413) (lf 3211609) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 136348502524016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713411) (lf 9150539925943575281722) (lf 13624713411) (lf 13624713411)) (node (lf 7047258181) (lf 1103509466014089296) (lf 7047258181) (lf 7047258181))) (node (node (lf 81605370723245044590002182) (lf 119856969113690) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703019) (lf 128653061914730) (lf 3288703019) (lf 3288703019)) (node (lf 99740291233317385855918090) (lf 9150566957436944203852) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856897071) (lf 8781415867995595816972) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108257235077) (lf 109963243511860) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824099) (lf 9150395803058917769260) (lf 12550824099) (lf 12550824099)) (node (lf 12396716473473078771728) (lf 1103489669972656136) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2105537) (lf 936856480001851424) (lf 2105537) (lf 2105537))) (node (node (lf 103914386186389) (lf 1053947873035026443) (lf 103914386186389) (lf 103914386186389)) (node (lf 105015911276699) (lf 8265123228703135580212) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 134705744511008) (lf 122610245001371) (lf 122610245001371)) (lf 3227943))) (node (node (node (lf 1188959098322862084) (lf 3490145) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589991) (lf 94568201355308) (lf 12416589991) (lf 12416589991)) (node (lf 117111478853827) (lf 109964048498752) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777063) (lf 6272631650169745866760) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731789) (lf 837755301926486044) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 7527091322972686172188) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1008922872280514644) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 765693303332274196) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1252030385236402182) (lf 98965375549492) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9002857885867424645268) (lf 9150539918246993887276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107603027) (lf 1103489670241091596) (lf 6107603027) (lf 6107603027)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 1053954472319729740) (lf 2080595991) (lf 2080595991)) (node (lf 12685058205) (lf 837769592960401462) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1103489671985922086) (lf 14832738461) (lf 14832738461)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 155653) (lf 155653)) (node (lf 6375858207) (lf 981901273039798283) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244527) (lf 981894682144096310) (lf 35738356244527) (lf 35738356244527)) (node (lf 1576312652513886238) (lf 1103509463195516966) (lf 1576312652513886238) (lf 1576312652513886238))) (node (node (lf 110511187435657) (lf 3228009) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637733513) (lf 109963243618356) (lf 15637733513) (lf 15637733513)) (node (lf 117111747289221) (lf 954868680830386240) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143297191) (lf 1044936277747367944) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5435957257) (lf 918820090991050763) (lf 5435957257) (lf 5435957257)) (node (lf 3154468903) (lf 7084387479601361141788) (lf 3154468903) (lf 3154468903)) (node (lf 5167996941) (lf 1117009263874310228) (lf 5167996941) (lf 5167996941)) (node (lf 974931) (lf 999880487445200916) (lf 974931) (lf 974931))) (node (node (lf 12282175639) (lf 864791193341919286) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578662) (lf 1053936877919043628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 1103512759985618956) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 828759099868315690) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1138823) (lf 3506497) (lf 1138823) (lf 1138823)) (node (lf 2617548835) (lf 119856096477274) (lf 2617548835) (lf 2617548835)) (node (lf 105015911309471) (lf 8486511180285328752694) (lf 105015911309471) (lf 105015911309471)) (node (lf 14967070879) (lf 134703463465030) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000833945388945089052676) (lf 3424633) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1044936280432214152) (lf 116561655562324) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893181639) (lf 112163608723532) (lf 13893181639) (lf 13893181639)) (node (lf 136355080093896) (lf 8559955859918876213260) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10134659219) (lf 819749693805658123) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 109961632677916) (lf 1450033) (lf 1450033)) (node (lf 990906280989720716) (lf 1035951066443448416) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8121147495) (lf 855768595756744730) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437539397651) (lf 864793392365174842) (lf 32437539397651) (lf 32437539397651)) (node (lf 12416639157) (lf 7527109350565335220276) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269653250196) (lf 134702523662358) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326229))) (node (node (node (lf 2483134469) (lf 3342667) (lf 2483134469) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 136347495727115) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 9445602264933595545776) (lf 1008916280176803898) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589652176) (lf 1103509465208782916) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 139275) (lf 98966248185908) (lf 139275) (lf 139275)) (node (lf 129204361715875) (lf 1117009266021957716) (lf 129204361715875) (lf 129204361715875)) (node (lf 1044949476249747652) (lf 1117019164847833190) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 876645) (lf 909804095509102604) (lf 876645) (lf 876645))) (node (node (lf 10182981059645083369476) (lf 1053936880133685292) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 85769423978524) (lf 1466419) (lf 1466419)) (node (lf 13893198023) (lf 1103458883646619656) (lf 13893198023) (lf 13893198023)) (node (lf 17248936159) (lf 1044936278955327514) (lf 17248936159) (lf 17248936159))) (node (node (lf 8043618172539877081226) (lf 109964048203783) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 1008916279774150708) (lf 16711622809) (lf 16711622809)) (node (lf 52232909840411) (lf 1103512760925143066) (lf 52232909840411) (lf 52232909840411)) (lf 3490077))) (node (node (node (lf 73735) (lf 3391835) (lf 73735) (lf 73735)) (node (lf 12282290339) (lf 109961633005596) (lf 12282290339) (lf 12282290339)) (node (lf 15235342531) (lf 1008908578629353530) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 6051162634893771505672) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 10201653360) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 774704905331245084) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1053954470105088076) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143398363182) (lf 936849886958714892) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117110136283269) (lf 954862086377865268) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856932) (lf 864785693971841068) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085556937) (lf 1103509461182251016) (lf 123709085556937) (lf 123709085556937)) (node (lf 3187075) (lf 7453250307880231714852) (lf 3187075) (lf 3187075))) (node (node (lf 846763051944411276) (lf 119860190306394) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 855787295844155546) (lf 1008905280094470196) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 990912328639266970) (lf 1103486373316771876) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195179)))) (node (node (node (node (lf 155659) (lf 3391803) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 116554944118795) (lf 12819095703) (lf 12819095703)) (node (lf 34638576148511) (lf 1117002670965456950) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321435) (lf 1103496269324222506) (lf 15101321435) (lf 15101321435))) (node (node (lf 1138699) (lf 3244399) (lf 1138699) (lf 1138699)) (node (lf 12416491657) (lf 98966247866420) (lf 12416491657) (lf 12416491657)) (node (lf 954873085387358340) (lf 9150566950839874437184) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071984270166769830) (lf 666609712812425228) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 9731940489) (lf 981870486713761803) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 8264979100320919928860) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082885) (lf 9150639019429028773972) (lf 114912724082885) (lf 114912724082885)) (node (lf 679987) (lf 8191291198819703324692) (lf 679987) (lf 679987))) (node (node (lf 84122774184073) (lf 954863185889493046) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107957911) (lf 9150620983040286703660) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 1103475377126588436) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 909828291610361904) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3195205) (lf 1335435) (lf 1335435)) (node (lf 11476967587) (lf 123154362925152) (lf 11476967587) (lf 11476967587)) (node (lf 12819292335) (lf 1053942375477182518) (lf 12819292335) (lf 12819292335)) (node (lf 6510338129) (lf 134705745166440) (lf 6510338129) (lf 6510338129))) (node (node (lf 95117487743109) (lf 3187075) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827831877675) (lf 13423018096) (lf 58827831877675) (lf 58827831877675)) (node (lf 15503843527) (lf 1117009269243183188) (lf 15503843527) (lf 15503843527)) (node (lf 61030076604459) (lf 693631310576697356) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10403111059) (lf 864785690750451723) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 9150503880653881835548) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376005711) (lf 1035951067114553440) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 6272640667264605274138) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897410068490) (lf 954865381221548043) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416639129) (lf 837768494254080052) (lf 12416639129) (lf 12416639129)) (node (lf 14966907031) (lf 134700509429786) (lf 14966907031) (lf 14966907031)) (lf 3277079))) (node (node (node (lf 4630814725) (lf 3260753) (lf 4630814725) (lf 4630814725)) (node (lf 12148121765) (lf 126453166243942) (lf 12148121765) (lf 12148121765)) (node (lf 1153027620096901296) (lf 918836585276473402) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15504007363) (lf 1103503967784779846) (lf 15504007363) (lf 15504007363))) (node (node (lf 253963) (lf 13423018123) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 1117015863091724384) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747592) (lf 954875277900152908) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 925773) (lf 8560027917512914272268) (lf 925773) (lf 925773))) (node (node (lf 99516339626131) (lf 819754091852234763) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 1053928082228723740) (lf 12282405043) (lf 12282405043)) (node (lf 16040714439) (lf 134699301470216) (lf 16040714439) (lf 16040714439)) (node (lf 17181819102) (lf 936839987327189024) (lf 17181819102) (lf 17181819102))) (node (node (lf 15944730714125) (lf 954868683447631936) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 8043699249423435006004) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558295504352788506) (lf 16443179040) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244321))) (node (node (node (lf 1122439) (lf 3162463) (lf 1122439) (lf 1122439)) (node (lf 15503646887) (lf 85772108333084) (lf 15503646887) (lf 15503646887)) (node (lf 1613893) (lf 102262098395194) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 675614713043927048) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695879) (lf 774704900767711243) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 7822230220953321111580) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509461699) (lf 9150621000632472748108) (lf 129206509461699) (lf 129206509461699)) (node (lf 16040943823) (lf 693635708623208468) (lf 16040943823) (lf 16040943823))) (node (node (lf 7822230218758660702340) (lf 98965107015732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 109962706419756) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322191048) (lf 134699569905676) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260675) (lf 1044936279626416164) (lf 3260675) (lf 3260675))) (node (node (lf 8117414155484147122316) (lf 13422911588) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685107381) (lf 98963563511860) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 1103496268921569316) (lf 14832853197) (lf 14832853197)) (lf 3178801)))) (node (node (node (node (lf 548883) (lf 3162431) (lf 548883) (lf 548883)) (node (lf 53330676293663) (lf 116557293158484) (lf 53330676293663) (lf 53330676293663)) (node (lf 11732412989545260630046) (lf 954863183272247350) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1843423) (lf 1103489672657010736) (lf 1843423) (lf 1843423))) (node (node (lf 614411) (lf 3342703) (lf 614411) (lf 614411)) (node (lf 15637881009) (lf 100065759592502) (lf 15637881009) (lf 15637881009)) (node (lf 1468216364241534982) (lf 1053947873035321408) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 66527500755045) (lf 6493920523659648335884) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940553) (lf 85771235917852) (lf 14026940553) (lf 14026940553)) (node (lf 12819243183) (lf 900825489059872796) (lf 12819243183) (lf 12819243183)) (node (lf 112713566560397) (lf 8634085152666482901082) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 7453178242589612261398) (lf 2007219) (lf 2007219))) (node (node (lf 84122707067016) (lf 100064618643510) (lf 84122707067016) (lf 84122707067016)) (node (lf 105015642841239) (lf 6863008549512073887796) (lf 105015642841239) (lf 105015642841239)) (node (lf 5704933397) (lf 1103489670777962516) (lf 5704933397) (lf 5704933397)) (node (lf 3244303) (lf 936856486981271620) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 12013854883) (lf 126450683117579) (lf 12013854883) (lf 12013854883)) (node (lf 35738356162593) (lf 1053942375879884854) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 1103492972131467326) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 95118293049477) (lf 85771235328007) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267570048622602) (lf 112160387399756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 110514274869385) (lf 123158724903008) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411765419) (lf 828747003226963980) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14161240211) (lf 954857684640038923) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 954848890426392604) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 1053968763756265572) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410180968632) (lf 7010528444612839030810) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 120407060603027) (lf 1008908580441292858) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288703129) (lf 7822284277342989189172) (lf 106115288703129) (lf 106115288703129)) (node (lf 14899789974) (lf 134702523695130) (lf 14899789974) (lf 14899789974)) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3490133) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 128652189499498) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5033746499) (lf 8265096210403906191418) (lf 5033746499) (lf 5033746499)) (node (lf 1053968771877191842) (lf 1103509465611436106) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 385055) (lf 116558433779723) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 136349643374692) (lf 1417261) (lf 1417261)) (node (lf 50032947060803) (lf 8486484170782192386124) (lf 50032947060803) (lf 50032947060803)) (node (lf 630829) (lf 828755799320117260) (lf 630829) (lf 630829))) (node (node (lf 99516339658901) (lf 864790093561856052) (lf 99516339658901) (lf 99516339658901)) (node (lf 12550856883) (lf 8264952087519248678956) (lf 12550856883) (lf 12550856883)) (node (lf 12396644407632502292496) (lf 1103478674856214536) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15973728446) (lf 111063023042592) (lf 15973728446) (lf 15973728446))) (node (node (lf 1279038238836817932) (lf 1008911876090232843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 8043735278220454035508) (lf 105016045559979) (lf 105016045559979)) (node (lf 121510733373595) (lf 134703730999328) (lf 121510733373595) (lf 121510733373595)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 810742501127651372) (lf 12416508069) (lf 12416508069)) (node (lf 11953940565910645915652) (lf 9150639005135377612858) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214755541699262988326) (lf 7453178234893030866952) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7600842271574581133446) (lf 819740897712504843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 846773498580123788) (lf 9150395794262824747036) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8634004080183119200394) (lf 981901274516242516) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 828747003763834900) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10256632915856606773254) (lf 98963563118599) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002857885867424759956) (lf 954857685714108460) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229322158224) (lf 1103478675124649996) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 981896874993221643) (lf 2214846487) (lf 2214846487)) (node (lf 12953559213) (lf 1053941276368257076) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1103478676869480486) (lf 15101304989) (lf 15101304989)) (lf 3309873)))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 1138821) (lf 1138821)) (node (lf 10625756950164884652048) (lf 119853479051275) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953575607) (lf 981884781036519478) (lf 12953575607) (lf 12953575607)) (node (lf 14967070927) (lf 1103509463866605616) (lf 14967070927) (lf 14967070927))) (node (node (lf 1663115) (lf 3539315) (lf 1663115) (lf 1663115)) (node (lf 1044936280432230564) (lf 102264782749754) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027736546106338197510) (lf 1053947873438023744) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098150) (lf 7305577262904345001996) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1543675923) (lf 85769423388683) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 9150449837458353291292) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989769924) (lf 1117012562409193562) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 134155586912434) (lf 738675003700281370) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 101165338624136) (lf 100064618741814) (lf 101165338624136) (lf 101165338624136)) (node (lf 828762948696850582) (lf 819754094939258932) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1098999269653364932) (lf 1103512760522489876) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3178773) (lf 1071984267011932264) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3293511) (lf 1409359877) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 9060614244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926222913568) (lf 7822284280641524072506) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709958095056) (lf 1103490773510832196) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7526974222789667537028) (lf 94568200896523) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 1008922874964869204) (lf 102815948431523) (lf 102815948431523)) (node (lf 128107132035269) (lf 13422690404) (lf 128107132035269) (lf 128107132035269)) (node (lf 130857655943338) (lf 8781343810401557757964) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 29139004465157) (lf 1008900880973791243) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 8634085118581622439964) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 1117021358502264932) (lf 14027448523) (lf 14027448523)) (node (lf 2007261) (lf 8191120065332397817882) (lf 2007261) (lf 2007261))) (node (node (lf 6862900449933387776138) (lf 102262098051083) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136901614280857) (lf 864790092018352180) (lf 136901614280857) (lf 136901614280857)) (node (lf 23086432340) (lf 1103492969715548186) (lf 23086432340) (lf 23086432340)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3227993) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 136347495825419) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 981886980865081402) (lf 14161584323) (lf 14161584323)) (node (lf 7047258149) (lf 1103512764549021776) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187979) (lf 123155503997024) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 136349643374704) (lf 24741897609229) (lf 24741897609229)) (node (lf 99740291233317385788735498) (lf 1008918473428697164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 8560081960708442816524) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 117110136316053) (lf 918833285130780683) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824083) (lf 819749697698054188) (lf 12550824083) (lf 12550824083)) (node (lf 12396716473473078755344) (lf 1103490769484300296) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 17249018081) (lf 999906875724562464) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186381) (lf 105560632983563) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911211163) (lf 981883681524891700) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410684874907) (lf 134706147213344) (lf 120410684874907) (lf 120410684874907)) (lf 3260711))) (node (node (node (lf 145136138895364) (lf 3514795) (lf 145136138895364) (lf 145136138895364)) (node (lf 11879637129) (lf 94568201453612) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289283) (lf 109964048597056) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608413863) (lf 6493992579054663139336) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473613) (lf 864776894657298443) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 7822239228152575868956) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921925) (lf 9150593983432754987092) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161873) (lf 101165002129428) (lf 7584161873) (lf 7584161873))) (node (node (lf 100615582834835) (lf 1116991672963498036) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499191) (lf 981879283478380588) (lf 1499191) (lf 1499191)) (node (lf 6107586627) (lf 1103490769752735756) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 936849888703545382) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 112159246647372) (lf 4228112411) (lf 4228112411)) (node (lf 12684992669) (lf 837769593765707830) (lf 12684992669) (lf 12684992669)) (node (lf 8265136760400524181660) (lf 1103490771497566246) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 981901276328181844) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244511) (lf 1008916279908368438) (lf 35738356244511) (lf 35738356244511)) (node (lf 12913153249393756454942) (lf 1103512761730449446) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 13490069641) (lf 3309929) (lf 13490069641) (lf 13490069641)) (node (lf 12416589989) (lf 954862087250280500) (lf 12416589989) (lf 12416589989)) (node (lf 954875284611965122) (lf 954868681635692608) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1071984270166999238) (lf 1071957875511640072) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 3288604689) (lf 918820095219302428) (lf 3288604689) (lf 3288604689)) (node (lf 4228243499) (lf 900822190524940316) (lf 4228243499) (lf 4228243499)) (node (lf 5436448837) (lf 1035944470044786772) (lf 5436448837) (lf 5436448837)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 12282159251) (lf 109963377729590) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 94565517000748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794259) (lf 134700106776596) (lf 1794259) (lf 1794259)) (node (lf 3195149) (lf 8560081977201117233194) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 1117012563684425818) (lf 2885984291) (lf 2885984291)) (node (lf 12819325111) (lf 1008906379606097974) (lf 12819325111) (lf 12819325111)) (node (lf 1827023) (lf 134703731900490) (lf 1827023) (lf 1827023))) (node (node (lf 81000834017446539126980612) (lf 3449251) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 119860190445658) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 1008922878186094676) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 8781316788803793485836) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 819749699509993516) (lf 10403094675) (lf 10403094675)) (node (lf 35737416622125) (lf 1117002669220626460) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 1053965465221365856) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 909811792090497050) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738724379) (lf 109963646165050) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974297) (lf 7822257255745224917044) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967005383) (lf 1103486372377247766) (lf 14967005383) (lf 14967005383)) (lf 3162391))) (node (node (node (lf 4630618117) (lf 3178833) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 136348770959460) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231151800) (lf 109963645845562) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1859683) (lf 1103512763743715396) (lf 1859683) (lf 1859683))) (node (node (lf 253969) (lf 102264782405643) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 123155503677536) (lf 129205167055019) (lf 129205167055019)) (node (lf 936859236700815496) (lf 128656283140202) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 876621) (lf 6272631652368769122316) (lf 876621) (lf 876621))) (node (node (lf 86321931657363) (lf 94565516541963) (lf 86321931657363) (lf 86321931657363)) (node (lf 3691421747) (lf 1116978477548732444) (lf 3691421747) (lf 3691421747)) (node (lf 14966972619) (lf 1103463281693196296) (lf 14966972619) (lf 14966972619)) (node (lf 17248936127) (lf 7453340374375221149722) (lf 17248936127) (lf 17248936127))) (node (node (lf 1286173) (lf 109964048818240) (lf 1286173) (lf 1286173)) (node (lf 9150449853405433594008) (lf 109963243192372) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1558297154224275530) (lf 134701180551200) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522845))) (node (node (node (lf 188423) (lf 3440987) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 918820096091717660) (lf 15503515811) (lf 15503515811)) (node (lf 14161633475) (lf 9150593969139103825978) (lf 14161633475) (lf 14161633475)) (node (lf 57731273482279) (lf 6272523563778688778248) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1302667) (lf 10201464843) (lf 1302667) (lf 1302667)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 112157703045196) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503516619794991923246) (lf 7453376395475658784780) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 6641530511650192507012) (lf 981883680853491723) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 169328347856916) (lf 9150449846254446313516) (lf 169328347856916) (lf 169328347856916)) (node (lf 114912724066449) (lf 1103512759717183496) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195139) (lf 8560054952304818077732) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 119860190339162) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 846779546229620890) (lf 9150593965840568942644) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999919527894007962) (lf 1103489671851704356) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244331)))) (node (node (node (node (lf 286731) (lf 3440955) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 116557561495636) (lf 14966579351) (lf 14966579351)) (node (lf 96111964126363120197550110) (lf 918834386253217846) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 1103509463463952426) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 106507) (lf 3260783) (lf 106507) (lf 106507)) (node (lf 15637880997) (lf 98966247964724) (lf 15637880997) (lf 15637880997)) (node (lf 954875284410613892) (lf 1008911876358930496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071983720075411622) (lf 6051198665889813790732) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879456909) (lf 981870490002604060) (lf 11879456909) (lf 11879456909)) (node (lf 7449600047) (lf 837755299309240348) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301387) (lf 1117009263874408532) (lf 121510062301387) (lf 121510062301387)) (node (lf 1666396739890462770) (lf 693636808134836246) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715094462613) (lf 981884780365135883) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091751) (lf 1053936878321745964) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 1103478675661520916) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 8560199074089963962416) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3227973) (lf 1597579) (lf 1597579)) (node (lf 12013838499) (lf 123152819290123) (lf 12013838499) (lf 12013838499)) (node (lf 12819292319) (lf 100063075139638) (lf 12819292319) (lf 12819292319)) (node (lf 6510338081) (lf 134706147819630) (lf 6510338081) (lf 6510338081))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831894059) (lf 136352864862328) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 1008926176720978010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13355938164155175485482) (lf 6051225687487578062860) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013723795) (lf 109962706640940) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 8043735265026314502172) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449747535) (lf 9150621011627589025888) (lf 7449747535) (lf 7449747535)) (node (lf 140754200461544) (lf 828753601236353050) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 102815008792731) (lf 954865384912748602) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622839) (lf 9150422829054728552500) (lf 16711622839) (lf 16711622839)) (node (lf 14899888326) (lf 1103472078994309146) (lf 14899888326) (lf 14899888326)) (lf 3293463))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 1117019160754192486) (lf 11611185285) (lf 11611185285)) (node (lf 1597507) (lf 8633995063081749282874) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 1103509465343000646) (lf 15504007331) (lf 15504007331))) (node (node (lf 385035) (lf 112160387203083) (lf 385035) (lf 385035)) (node (lf 8633913991695816810634) (lf 126454038577252) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1044949476249731208) (lf 954875278705459276) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 925741) (lf 8781388846397831544844) (lf 925741) (lf 925741))) (node (node (lf 117108525670547) (lf 819754097556504628) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550840499) (lf 9150638988642703196188) (lf 12550840499) (lf 12550840499)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 17181819070) (lf 101166478606368) (lf 17181819070) (lf 17181819070))) (node (node (lf 18143888187405) (lf 981890277923356683) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 918833286741590068) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12765570287405265141786) (lf 134702925594656) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277089))) (node (node (node (lf 1237127) (lf 3211615) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 1053928084913078300) (lf 127005875298467) (lf 127005875298467)) (node (lf 55531042086981) (lf 1116994970223149114) (lf 55531042086981) (lf 55531042086981)) (node (lf 65428391780423) (lf 693629111553441800) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433759) (lf 774704907143184412) (lf 1433759) (lf 1433759)) (node (lf 103915728511117) (lf 8264952078723155656732) (lf 103915728511117) (lf 103915728511117)) (node (lf 129207314800843) (lf 1053954470507790412) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943791) (lf 6051225691885624573972) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230220957683957892) (lf 98962757812235) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 918828888695078956) (lf 99517816152213) (lf 99517816152213)) (node (lf 8265082710607389065360) (lf 1103472078054785036) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651824268) (lf 13422878832) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12685107373) (lf 1116991671688265780) (lf 12685107373) (lf 12685107373)) (node (lf 14832853149) (lf 1103503965503078436) (lf 14832853149) (lf 14832853149)) (lf 3211569)))) (node (node (node (node (lf 548899) (lf 3244351) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 116557561593940) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691405495) (lf 8486457137089800208438) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321375) (lf 1103490772168654896) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155211) (lf 3482023) (lf 1155211) (lf 1155211)) (node (lf 15637815433) (lf 109963646271546) (lf 15637815433) (lf 15637815433)) (node (lf 12027736546106338197510) (lf 105560633278528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 828743704692031500) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027202705) (lf 1035913685531148316) (lf 14027202705) (lf 14027202705)) (node (lf 16040468655) (lf 8265006121918684200988) (lf 16040468655) (lf 16040468655)) (node (lf 114912724033677) (lf 1008926170815397978) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 8559982887014198624278) (lf 1859795) (lf 1859795))) (node (node (lf 101165338640532) (lf 100062269456395) (lf 101165338640532) (lf 101165338640532)) (node (lf 105015642742935) (lf 7084369478396991160372) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704818709) (lf 1103490770289606676) (lf 5704818709) (lf 5704818709)) (node (lf 3260687) (lf 1071965575314260038) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 126453166162020) (lf 15235080355) (lf 15235080355)) (node (lf 175926223028272) (lf 1116992771199991862) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025212113) (lf 1103496270666399806) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552835717) (lf 102263909990407) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 1035940074682630220) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035271) (lf 123158725001312) (lf 128107132035271) (lf 128107132035271)) (node (lf 129207851638955) (lf 7010456379322219577356) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7748434236364146507923) (lf 954857688331354156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 9150539909450900865052) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 126451354222692) (lf 6375989319) (lf 6375989319)) (node (lf 2105589) (lf 7231889373497756303386) (lf 2105589) (lf 2105589))) (node (node (lf 120409073885339) (lf 102261292744715) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184565) (lf 8265006135112823734324) (lf 136902151184565) (lf 136902151184565)) (node (lf 122059885166742) (lf 1103486372645683226) (lf 122059885166742) (lf 122059885166742)) (lf 3244315))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1117021359777448042) (lf 1368103) (lf 1368103)) (node (lf 5570617411) (lf 954865382295502906) (lf 5570617411) (lf 5570617411)) (node (lf 7047258211) (lf 1103512764146368586) (lf 7047258211) (lf 7047258211))) (node (node (lf 647199) (lf 116558434230356) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 126454038659174) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 8634058123372137234508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 864790088797028363) (lf 117108525703317) (lf 117108525703317)) (node (lf 12282388643) (lf 810742497637990444) (lf 12282388643) (lf 12282388643)) (node (lf 12396716465226540220432) (lf 134702523547656) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2105593) (lf 122058139484192) (lf 2105593) (lf 2105593))) (node (node (lf 1279039888305586188) (lf 1008911878976176192) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399583387) (lf 954862083760619572) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245066955) (lf 134704133701664) (lf 122610245066955) (lf 122610245066955)) (lf 3162407))) (node (node (node (lf 1188959098322862084) (lf 3342687) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 954857689203769388) (lf 11208532105) (lf 11208532105)) (node (lf 11953940565911115702276) (lf 1116994970223247418) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 128108608643271) (lf 101164196823048) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187857) (lf 819740903416971292) (lf 1187857) (lf 1187857)) (node (lf 846771849111306380) (lf 6863008536317934354460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8634058124478226456714) (lf 9150566961834990714964) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 62129856913489) (lf 7010456383720266088468) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1252017190627065862) (lf 98965107114036) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9002839869819446395028) (lf 8634031084182186917932) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008921229187940496) (lf 134702523580428) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 112159246549068) (lf 4228128799) (lf 4228128799)) (node (lf 12953559197) (lf 1116991671688364084) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 134702523793446) (lf 14832804045) (lf 14832804045)) (lf 3326257)))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 1035947770123173978) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575599) (lf 8486484158687564480566) (lf 12953575599) (lf 12953575599)) (node (lf 1827035) (lf 1103512762401538096) (lf 1827035) (lf 1827035))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 1044931881714614408) (lf 1116994972370796602) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 113812943986883) (lf 1116998268758130752) (lf 113812943986883) (lf 113812943986883)) (node (lf 16712016103) (lf 7453151215494289850380) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812111379) (lf 1116978478823964700) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 954873082634993692) (lf 12819226791) (lf 12819226791)) (node (lf 936861435992506508) (lf 1035947768579670106) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 765696601867157530) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 100064887177270) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 819754095744565300) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1098999269653364884) (lf 134700240994326) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195157) (lf 8560199081786545356862) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3342663) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 7517011979) (lf 1351717) (lf 1351717)) (node (lf 106115691421881) (lf 864793389747929146) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589668572) (lf 1103492972534120516) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7527046280383705464964) (lf 94568201674796) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 116558433910868) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912455598217) (lf 136352864600164) (lf 114912455598217) (lf 114912455598217)) (node (lf 129207784521898) (lf 765688905285763084) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 46732801187861) (lf 1008900883859898412) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 1008892085954936860) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448519) (lf 136347495825508) (lf 14027448519) (lf 14027448519)) (node (lf 2007229) (lf 7453277323980437848090) (lf 2007229) (lf 2007229))) (node (node (lf 8043492070650799079562) (lf 102263910432826) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 9150449850652492824628) (lf 12953526425) (lf 12953526425)) (node (lf 23086432352) (lf 1103496268250480666) (lf 23086432352) (lf 23086432352)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3277145) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 136348770959472) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235326147) (lf 9150566947541339553850) (lf 15235326147) (lf 15235326147)) (node (lf 57731139018789) (lf 1103509466953613406) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187975) (lf 10201653348) (lf 1187975) (lf 1187975)) (node (lf 3020251149) (lf 6641602571436743295004) (lf 3020251149) (lf 3020251149)) (node (lf 113813212455107) (lf 1008918474234003532) (lf 113813212455107) (lf 113813212455107)) (node (lf 13503521126143666995246) (lf 855785093665898508) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626117) (lf 918833289358835764) (lf 99516339626117) (lf 99516339626117)) (node (lf 6863008549520194945170) (lf 837764095402262572) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858317001) (lf 1103492968507588616) (lf 114912858317001) (lf 114912858317001)) (node (lf 17249018049) (lf 1044946171204288544) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230797) (lf 105562445316160) (lf 121506572230797) (lf 121506572230797)) (node (lf 102816351084699) (lf 981883682330198068) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867210) (lf 1103475378200330276) (lf 999920078253867210) (lf 999920078253867210)) (lf 3309863))) (node (node (node (lf 145136608681990) (lf 3539297) (lf 145136608681990) (lf 145136608681990)) (node (lf 15637815463) (lf 1116987275789402156) (lf 15637815463) (lf 15637815463)) (node (lf 117111747322053) (lf 918839883811356736) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 828753600028393480) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 864776899690758172) (lf 5435957261) (lf 5435957261)) (node (lf 3288719399) (lf 8264961085922410414108) (lf 3288719399) (lf 3288719399)) (node (lf 5436448843) (lf 1035944469373681748) (lf 5436448843) (lf 5436448843)) (node (lf 7584161841) (lf 855765297221861396) (lf 7584161841) (lf 7584161841))) (node (node (lf 10268893331) (lf 837769590141796363) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 981879284283686956) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745107) (lf 1103492968776024076) (lf 1745107) (lf 1745107)) (node (lf 3260681) (lf 999900283486847014) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 112157702848523) (lf 6375596059) (lf 6375596059)) (node (lf 7084401006900703232156) (lf 9150422830154240180278) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1826911) (lf 1103492970520854566) (lf 1826911) (lf 1826911)) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p38979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xada7dac09b1f693f0e02a8fc28f2f423c12ec06904b9036e3cb80daa14314a4850511180d20dfc83c510f822e443629f80f4a217045c884c54101e9441e19c80f48f4722443d151058df6155a881c435043544060499076a1ff20d43bc50fd8f6a20da87dc4fb0ae143e68598220a1ef115486c5079a0f2036a87ac305209543ce08b907aa1db20dc421c8af108541ee04d831101e913de04e84f680f7019406d8791115a1de403d8007209d20e606d907b02ed1e5606d87910f2a22b444f8779107243b424a44f9813a13e2878c071062603d203fc07f21df429411050ed801201ea875c37f0fbd43a61bf9076a1cf00ec05350e58c561822871d0a30fcd438608185310ed5437e29480652111437642385568f371e6c06d50db80ca05da86cc6ad09b9435e3188fcaa1ab428c425476b80ca1daa869c79101b5413e827825c913722c444d870ea197019486550d1a1461fc2867c101219b019403f50cb807e01da864c10105fe1f7a863c06520dd4316032804100f1430e21a8330a0b718c42ad47df80ca421c43a87df04b6004c003905aa10f01943c087af210d41e683c825ea0bb036c82e8220a1831eac3db50638032036c83187668fd321d43f4482f913e20ba85fc22d05e942f609290aa907f207441f47938f26036a7e5c0db0ab63f2c3c850bba14a086a85cc06501f2028c03c90b7a1461e22158c3cb056142d604982b0901b22c440650b38f561f3284bc851103a1e3a3c6c7e910ea1e32814c097021e0bb484b4ac1914a208a537cac1027e29ba432c8b110c9202e814880a914b229c45247998f32036a429c8b110a53f8e1a483668fc71f8c7f1832ca05b10dc816880aa16309cc1cc50af86920d923cfc79f115e1dea856c54301e91dc60868770a08703840739042a15701bc10683910315427e1a4909ea153036c83187e4a14f22b43f147db913e1f6a852c7cd2147227c3be507780ce41da850c10b01b5427e1b29019079d4276459880aa06f40dc396509b8fca42041975099869240e681c872c8f0f22bc3c35047a08e0cba84bc0590175425645787e4a0f341e43ed508b80d2422a83ac1f30396036c0528791115a1e123ebc0fd05c20cba3b8c097009e02ea3b7c83f01b61dc43cd47658fae1f7c3b2876f0ef220f483a50938f2a036a3b5c0db0f221e543b2876b0ef220e483ad07500f5125e06d84970f2a424644f8838a11f1f7c43a883ca11b1fd4197508b84520972844c4550939421e03b800502e94216051832d21071e1c840c8af0fdd41fe04e853d01e941f683d80daa0ef41dc06d47ab913e1eaa83dc7ab20f3227c3ca50778f2e3f6c0ba47f58ede1fd283ac009092d1e9e45687a6a0e7019c01f9071820241be03b904581b641143bc47b991221ee2836cfe50659415e82b87d6a0d707ec0ba5069915a1f5a3dac8af0f6920d64568834a0cf06ac832c0db0f6a418e4578792a0c31d9482fc7c90439417682287c8838302640e047ad8f5a22443ee505b82ea01dc82cc7a720af22b43bc50558f96414e457879ea09b026c8264fd7813a3f5a828c76f0fbd413e3ef80db0ede1e62826c31b059d071604c81c4a09708a412d41c5825a0712824c32d208f036c3f69045915a1e42821c057017541063618b92a04f02640e248098e4211fc2fb859c8eeb1dd44045019a032202a398c7210e613fde11a82370e39218e1fb85fb1fed1dde81387771016218c1e7870d0b9140fe0c2839ca07b02c4292503b834e074281cc367206f228c3fdc8b10ff51dce4528773104610da81ac325086d40ce09c8366a0631c341b3502f845e00da816c777103d40ae2bd85c8a0531ddc813c81f0871409621c83872047207c401c8b31005408638f83c50e61407e38f834f077a0dd280ec2190871406e390857f0bf2055c2cf501787da405a3fec7fd08721dcc411501991661fe280bc3b9202140561a38366a027022426650118e420d3c0ae8374a01f17b43a1500d90c622cc3de500b826a4026099871ca00f22cc431500590c622cc45050038ee6201c1c350019ff61c727ffc7c11ffb229c3fe4ffb806200cc32a4ff984760c741664ff7816207aa7dcc7111f713fd618d82ca90f30c641664577914a229c43c456d8ada03942bb4ff387c60f9c04d822d06360b32174c22d05d20b2a7f8c5ad0b4e04da7e4c4611f913fbe04e854508c213e27f6c72307660fcc1b94ced824a059a671cce319d733ac349869919d933ae678869519d5338e6748ce70d2e338a7f5cc4d18a61a6462847358eba1cd27f4c00700020bfc12e8fe7865e3f963eb8fe3915a1fb27f0c3ef07cd205645688149fbf1d6c1fa87429fbb20ec7edc8910f593f6633b871c84630fb41a7837281db03ac0768036845f08bc118871c9faf151c27c4fd58a9e03d27e9c7170b613106294855890db22b44364b6796ce0fbc6204fd18e3e1cc27e7c5410ae93f362aa88351f9722b44234fc9813a151427946398c7218dc3a14fc1813a116c7e04fc78a7e01cc2588459095d3f16036853f097212ba7e1c06d022a12fc0454fc18a1a14f42794fbf8e263ef62fd83fd0e853eee3898fb987ee3ede2fd87429f6b0c741674fb384660b2a440c8b111013ec638d83ad1f5f09b41ce4fad8d0a3e8a7d5c5630ad603d27d4c135037d3e9e2c18585006d3e961a5840307993e8e119831904e1) (ReplayFast.packedGroup 6 0x103e18084350f32112c20751ed81fa140c02380a6a3d717d40f751e98082479e24e91e5a1fe01e28f1ceeb0ce23b9a8f0c04f0179477e18b85430de9187630e91dd8b0e177a8edc207025a06f28ecc5d91f51190e37b86690dc118f632187390c7945c605191710439475e099834f0379475621a81f700ed474e100837f02e947462c385e90c1a177a8e7c19d0315473607f80470a12029a8e5c1bd038204d42ef51c985ae089c84d51c78ef201e288dc6532235470e8e188aea38b19fc38e51c38d9a15528e0c5f90e85119623284630e3946fe41f8494a37b0fec1b950a981260c1c1e590a8a37717cc28e51b9a0ae09728dbc53f095d46d60b685f903d546ce2bf859ca3630bbc0f087708b8f15ec2e351af8daa02928d6c2252196415c12d51ab869a0dca8d4c4b3095d469e296887ca34b01bc10680f4a3471d6430a8750a34301e48cfd0b701494676428855aa337063c0b35199841e062a8cbc061091d465618b8342a3271afc48d5191888210c282fc7a720bd463e07c803b00f146361849092a317170c0d651898eb61d3a8c3c211086146162fb8742a3070c54108910aa30308447ea517f82d205c40948372a2fb192c35f517b8afe20228bcc6330aa945de2288494a177083403790baa2eb19942575173843a02948b8c7870f9545be01d81cb00ed45b612e8017093945ae25b82a29fab0c8c7ea51698f421e228b3c7ad04bd1c3e2bd870ea2cb43348b1d0d50aa94586319915fa19a4576852821ca2b71eac0bb478d820e073c021878ca2b30d241e65157a15e40641e651558a1202928a9c5f70b3d1e3616c878ca2a318cc10e514f82ee3f6c00c514d8a7e15ba0f1c11103c6146405e514b806a122a8a4c71f0e85050684f8140a28f18bc10e90b3a16605da7f3c2ff0cd61be47f3825ca28b21f482f50dd90fa4372387c8130e1d450e2cb8142a2831d243a150c182ee43040d5513f8d7e194c12a513d845241a4853825b056e0df489dc3c9086144e68518078a26f1c8c38f83c6a26b1db43fc513388620c8c3a6513188a21272897c20d225b04940c54a7b8d9629ea895c3232253153407a51278e8e1af284dc2fd21360aca892c45909661232891c8470aa9448602486cb048d447e3d3906aa21f0f242198430a1ef044428b80bea1cf116424650e3806209523c6c0a30f1a0aca3f1c09305ae089c3f150e1a1c601e286cc45f08ba1c72869c1ff10f9432603c905920d5430e3ab8fd0a1731d6430a874ca11f200c3fc507981fa01141709078a1130b5412a5085a11e1272825c069209501fe032807e8fc70bf43f15079811e4212827c069209d41d60349078a0e703ec83a505b812a43823b2c06b0ec922ce0fa90728563024c15848b1820a1552457c52d20b522b618090c2914f025486c489f812a43da44ec53b0c1522662999088912f023c85c489580e6443a449c1f521b522460fa90c89117023c873407d80ca01f203cc06500f1096e034825a814f023c05342b381260aca0d5c091035506b604881ac893301ac24c40a3811e028a26cc09509b112560358494893b01ac24e449b80d6126a130c06904c1097e034825e82ef019c0bb417980ce05e20bdc06702f505d6033817489af025426b44db812a136a052c08f014902a604780a8856f024c15b44dd812a137215ac0930569201e45388068f7f22c43df4769913e1da2442c89f1109217644f885c8f43227c3d0487d915a434a3b1c8ad0ec52106456888a905322b442048279052209a409c8291025200641488008f8f20a43e3487b90fa21ea434c87d10d1215643e88548f8b21f43e24889912e22223b6c8b30ed9220e4598882903b207444a4877903a21da430c81d10c1214640e885090672074419487590ea224a443c875110d1f5643a87d490e72244439485f9122217a3e7c8910f9d1d9e4578766905b22bc41647d3915e1f4a387c89d0e1d1db644c870e80331db400c47698ed200623b3c76700311d8e3b1801880ef04040328076a1eb01a487a506b8246019c83541a983e606a280fc3ed203d40461f690109ff3026c7fc4879813621e27fac09b1fe91cd638f873485d3026c17444f3813a13ca061c097018502fe04b80be86ef1c8c1bb43798e460de27d6c0711f5913d604e84f484e301c413842d381360b4a165c09b05950b3604d82cc859f026c1674fb381363eca168c09b05a11cbe38f872e8b3f1c842cf44af80e612ba0c5c06f0315022e036808a817b025c05e40bb812e02ea060c0970181169639085a48b431c842d0459d8e4216722d1c7210b450dd6391837486f71c8c1bd43738e460dca399c71f0e653ea604c8fa8837f02640df41bd813206f20e1c099038542f60c790bc84631c8c1184fa380e23e8a88ec7590e8542ee19190ac8fc71f8c1594077a17601da0d4c091023e07240d4407f8c6601fa88dc651006d42863178220a10f145c2b8477d8efa227c3f8832d0d9e0cc2780c2db2101079e3818c7c83cb079c3a081e49d8b3b140e581c91d3d3b1676281cd1e0142061808107086a0cb23f2d0810fc941b622c848a9033421c225c8751031110e225873b0885211640e88448f6722b43d9504ba0960ab48365061811e03f4170804501451e460838095214218cc8308790a23300cc2475117806a123a0bec17d026d44560c185b2a22712a42d950a9a152)) (q (ReplayFast.packedGroup 6 0x26062dc890a881b027401580e70316063c012801d013205bc2bf85e5081a253c47981a30eb62562206c0e70056009400e816f0afe16740c5818d031e04e42058173012e026c47d8a03080610344b283cb1daa3a0c8b78f4e92cb027404b809b01323c8c7a18eb51e6639cc28280fb05be222e01d8079216e222a47dc98708fe262a012c40b0056039c0c58173012e02644c088fb004a26ac4da402591f600ac073818b2036102c0b980eb01d2009404b8099080210c41fb9201138e079409c81551316280c4b285b912d5280e393834b06ce423c1c349df940e16e450d49b5936a26fe1fb8446936b025c04c89b502aa07924dac09d2036025c04d89b507fa0bd417b89c7064a08fc4d789c91dbe3e447108743086e17ec41087fb0a0a42bc4af49b5a03626d44e389c9137e27364c685b9132527264e685b913ad271e04b80990bea07aa4dad01b0e8226d44df89cd0b72275c4e386450aca277c36689c8937f1c9c1a58097013602642018f891dbe0e1c402880703ca1fec4118139086e0d9c16c8922936b1d0480d898d0b72264c4c386450aca262e4cf86cd131526be4d785b9139a100c4c649af93ae100c4c9492b8e4e0d2c201902491f700ac073818b1302102c07488fb0e760ff41fb83fb086224aa4c0c0970132063c0f2492b813a025c00e809b1fa226844f0894b08063e2476f82ad05ba295c89f8f6a91f7102c01580e70316406c04b809903ca07ac09c8155031e1ce42fd85ef1fa2280c5138a1912fa15ec7f187ff10aa16642378a46881700ac073818b012e026420588fb1256063c4c089c31fa226ae39c873b03d5260620588fb0056039c0c5901b135e025c04c898103d617d42dc89b49303102c47d802b01ce062c80d89af01d20fdc21885b925b924ae20588fb012e02640f2440b88163d4c3ad840b1ea6260449589a587ea49724c0c6cf137d254e3af8fd08817102c7ab89c288173b144a98981068e00ac073818b02e603a404b80990e4e0efc21889a508160e1c40288070ff6208c1b38439039226aa762c02b01ce0ee40c549b39dee26ae0e78eb6916f07240e58e988817269407380e9086200ac4c091a3136a086420584091ea63d5c4e1818b031e064445b809d012e023404c89531d8a3ab47938eed1cde16e402180f9134e01f44d78779248648ec23f887d1366134c4d54ec5812e3b14746813f135e269c91d847f137326ac36889b89d8b027404b8ec50b72269c4d7923b08fe14144d54f578056039c1e2818a9ea726944c0802b01ce062c0748431013a02640d18f518b0e187c2f341a3812e4b7c73b8403034626ca73bcedf03963d420d1d2df034622dc04e8097011a10248d189b504323b047aa81cd0b8a3bf47ab818d0b5a39dc7a980f908aa14c43b7c76f09294b7e04c8f231e82086420192dda34626d296dd05902e94b660c2857f0b3a16c42d9854b23514b5e11c823b0e394b5604982fd0f314b4e92383fd01794b462988455093a43b426e52cf822e15ca3b1c069044a1d8a8d4c45923514b3629a92cb88aa19c424e52c98ce2126a963c12310714b1627a84f90bda4942961c0950a6621f2960c30b040a424a665c59709fa332a95fc22504894af60ac837aa57718b43044f5d8c5a18cc7ae52b9821e0b9c05f52b784120f740de52b58a7e15c2959c31105ca4ac611682caa55f014c04552ad8d32330a955c6970d2a32f2950c06f2541489e2c39226a5534a0c07a809907cd4a9e28084fd1d354a968f28494a54716fc4308782a54301cc2da529f8a9a1d3294ec52b23ca126a94dc2d721694a6635691c8a52f00ec28080a4a52b171426b529380ba05b2948c68504e14a3e3ae8742a51b18542d8528b8d5a1362944c31508614a1e00f8254a287012c8a152858d5a1b8a941c09b063603d2940c5970b751e7e2cb879f00f149fe09983db24fb187c813527b823a048c745479f8f3e050a93cc133204d20e60338838a4ef018401b52758eb21d32939c64d0e3949c619f83f501660bd23f2c2fd065a1f9485a526f85fa089c16b82b2a4db14e4334849ca4d71bec19852498a8a492283ec1f520fa05ea934c20907ba0c6c218526787ba3fd2932c10f017d498e7fe8822a4c317ec05c81eea4bf11348c18644a4bb0cec226525b82aa0dd292cc24d06e5495e0ae83b506e949563af8742a4a717c42ce52518b0e17820b8c127037905ae0b8801f02d5493e2c08808a49b16042ce524b822215ca924c461095d124605c82f8890f121c0118490a48f044405f524580b6145422d8488a48717ac2c0859ea4830d3c1f3523f8b02168a91ec3b506f548ee2bf85a0a47302240ce52378afe167a91ac3f30e8548ce1a68376a463203c7fe8fe2a45f06141cd522d85823f82915c5ed09d2177a914c1850b61489e0db85e0949702242674a35949628d2912c3ef0e85488e5608438a443055c2cf521f86461bd290ec13f03a9486e1df844ca433100421c5217a13a1ef290ac2c10d75292e3658a4aa4270b041f0521186920f4a907c22d0599483619d8444a417024404792098432074a903c57b0b994816034883d21224144849800f04b9480e04a853510f948062fd886307ee03d48ffc09703d547f62f685e4a3f7016c05e51f98f0e20da8fbc45523cd47d603388991fba05d28f9c1cf014547c602091ef820601e2225c64b0d71) (q (ReplayFast.packedGroup 6 0x26c19d824d05e523ce126837a8ebf46e403c42df8bfe18d2156c2ad0ebe0b7c4a548ef92fa04fc48f48dd87e60dca46dc2e11da9235e04e80990bde178a3afc75f05523f42468c0eb01ba027404b88f29193159432248bf8bf61482156c95f055922de04486a109ab12a426542ad85520ab449b88bf11de025c015801d013216e449f8761116e13541f9892302de04fc462cefd1dea072c74b44d5927e17cc26a48bf89a616e449f42ad925e0ab42bf8809126522ee044819a916f0ab449942a9855225241df88be89ab027404b802f003a0ab43a189330e42148c290856509190ab6368894285530aa415644d387ee271a156c3bf11910aae2f8923685530efc1d982a907ee191a154c93b00560efc00e83b302ce0b5404b802d0132242c154891b124e231412a88e304863aba154c3bf07660aa44d581a711b50aa6015801d02ce242c15582a9055a009404e80970136026426983cb11ae069c45b86bd0d7e1d2c38b85e712c9134e015801d02ce242c04e8097011a026448d88bb0be217dc4938ebb1d523ab493d806703ea237446888c5042e04f426982db11b5134e26984d520c5249e16c82dd039e3c841438f1c9237025c04c8e8b05b20b7477982871ddd235e46b85ed0daa27ea485c09b124e242c0e581cd1df5242e493809701363a4c0e48ebe91af25a448d42db813a02642f582da917722ec462813f11ad215e40088568c8f025c015801d013246d40f2440b812e026c17a42db8b0217920d1c09701360bda012c0e70056062c48583bf1216102c01281a305b61d6c4a78953123e2684513834b034e0f3c40888690c8e1c1439485c9149e17fc3a686e914ae1b0c52f464788160b6c01281a31216254c48f89a10696253c3238a2692d71d6c3a8490b85b6068c012840b0056039c0c580e9086225ac48583c5123d25ae861891f0132253c51381a71e8124461fc89109217063c48542db8346102c01580e703160b6c4b589858eae40824b5c9a10806278216dc75b01ce00ac0c581a305b6297c4a486cf129525261fa80970136256a16fc6cf14bd0b6e1e18fd083470b7c16d81a3129125963678a24929310048d1894912bf1b3c3698a409293252449f85b9130e24da493c097013602647598f1f039e3bc247fc03b11ef14c48fb41a385be0b6c200894f0816009447b892711fe068a493c09b012e1d0417b82f5050e0a244b248ff8136025c3a0895a91ef1d0404b809b11ee100c4af88fe85b70b7c01282db124e1d0404b809b12bf24ec4ad88ee92771b4c48a492785be102c01580e7031605cc4938139129e25ac4af893b1321257e4c2895f130f17dc4c0495f92be273247dc34b0e4e23ea4c2c139133e28c4501897b02ba16e450b496b929e17c42f98981133e28941a581a7079e20443e2886903aa26044b58a2493031b3436589f892d7285c5008505240d25a60d38a22929f027404c8f50924f0b7c16d840b124e1d0401580e7031605cc04e809701360efc4c0833b12d21afc38c8375129e280c4b581c9039a3b024c0c02b01ce062c1df87410e7211324b4c96914aa1b3c4a249698d861b244a449278e82025c04d8993124e256e19d82f4929f25ec3678922921f243c36586c514a9243e51d86c314810b6e16f840b05b6243c4c24911849a0bda0d1c1a70345243e3a080970136264c49382f505ee0c9411f843710421fec857824d129d0b6e16f8741004a102c0b9809701360d2c393890f11fe0e1c4028807101a208c7d28437064a0b6c17a88ee921f039c07484310056062c04b890b031e39dc04c8f409217025c04c88b712d1068e0d1890a8c8f05cc4ad42df93560b7c91b8647121626044ef48b7916e3bfc0e68ec29217102c012890f13221c9c1a5817301d2039c04b843113a2100c4958387116e0f3c40688048c8f039c16f9237004a102c07489110862191c8d189cc8c8f191c8d189ae8c8f05cc32381a7012e026477b8eb7039e24ac8d189c88c8f1c9c1a5809d0136242c47f857b08060e1c402880d11363e9432386a92325244648889818ec210324b4c9b31e49244616f9237004a102c4e6875b01ce00ac91b818b02e60efc4b48401088e0fcc4888981034e25ae04b80991e463ad40e78ef4922302644888a0912d6069c09f8ef492d31c9c1a5896912b624424b4c98112bf1c9c1a5895b834e23ee1e79003101d0b7e073802b004a102c0c5817301d204e416f840108621d6c4b4857f02ba167447d8a0312b611fc4af86d112e125a64c3802b003a48d40b7493b940625a40ae89de881b185431f42df805626ac012801d081a0b7c0d183f507e624ec0b7857f0b3a279c36a86d308fe334a16fc02508160b7c47b81a71319264e369899885bf103401580e7031606340c78025081605cc16f81a712c92636073802b0316063c0c6896491e715d429042df827200ac00e82df11fe0fd41f988ef02de15fc2ce89030daa11fc48342df812e026c2018a031f123b7c47983f905be23ba206c40d004a261c3a141a38056039c0c5818f004a26440d1890e930f00ac00e87230e4205ba206c9ab081a261a0d1c1a313a1261e01580e70316063c0128987131a468c488498d83461d6c8d189d6930f468c4c9440d8056039c0c5818f004a10340ae89870b7226324c3c62b130e26ae04e80991317161c2f24987930e1d6c4e449878346) (ReplayFast.packedGroup 6 0x4e3e7fe9014a71b04fc535538b901a3e929c4c6c31a7d4e1e2dc8cbea70b1b2c685538384320742346c6a10d194e060448194a6ff08cc18c82d2992b1b2c64a537d81c60384169803103794dee093816ea6f3086464f53778d8a1b0c64b5375867a0be27d0c6c30d8a2d127aec6c30d8a34a27adc62d0c6637625a6c6c30d8a340a5a1cb430d962d32782cd430d9634f2781cf030c5a18cc7ae85971e093c0e7818fa10c5e3d6a786c5b917953c0e2cb8f0d0c5e3c0a9b9c5b915212fae5fa8beb0d862fb25fac6cb0d8a2fd2524c105149126662fa8998a2e303ec8b851cf841e473a8a3c1f9228d45860829160a15307f4854407f820a01fa0a2c04b02894dc60829330a63f152498f52f7820e4bda777c1051ddd281e0478a06a4d7042c93552c180d24b029b7c10104394aee29692baa53b041494e536d842249fa8fac20323e9190e29c86428f1b0bf43c64fd5812e3f52971c04525c54bc603492f093bf07fc4ef493f8bda24fa9b5c72112bd4afe01f92bea59314e496452ad8d2a4ab28aac0ff22a947ce02191f285630c1c15848af821222ba456c1071159229e29a88a6913f14c444f489d840a227244cc06b11314d662f79358a64314a4990536984164c1a92dc3fb24b54c460879310a5df010c977516f8bf645ba92bc3f324ad4a461909290a5a7044496952278bde489a9b3c67114694d2e3ad934a8bb3082c2ec42e986360ba29b2c7570e5d4d8e3ae8fd092a70f0c4a951d9841647620f1c05703c53fe63598ff8a6c31d5c3a74fb386323eca9afc05904a94d769ab89b6a6b719c43b25359836e178a9abc091012648429aac54f063a03d29a9c33b08914d4615c80f4a69f0d541cc534d8d3e1cca9a5c41d0e9d05162cb8144a6931e54001801125494d1e38c868aa0af415c03c5345a0b201e29a1c03d23a94d062288498a67f0444060533d85ae420299dc549063a1ad437a47659f6e1d924e6c22913994ce62c3861f0b5d3e6e30f92509f171d643a84d3580ba05ba634c6990d2e31a2677cf9b1f3a1ab47c54ce58d321a5c69a49ab935633bc36686cb19c933be4d58d3b0da233ba4d5c6c313552dde5bb86cf1a154cde2f8859e9fe70f9c1728ff2a66b2f1c654813f16453316349869919894cce65f92ab1971225e01d88968bb304d42ec4fd580da04347ea53318c66156a997c7ad02f54cb6112830b04b5478608691e0a6570144092818d02d14ca62c085e0a64f082c0b853258e3a4364991c64f006d4c8622984fd09ad289633c8a24a63f1ad49624879846621e24fdc20907ba0c6c1c8812d0862409c2c389fb0b5d4c76026865f08e54c6e32884e70d714c66011845b13ae0d3452a5317845609c298ac2c105e14c4e3ad84469f971c0c7e5531185ce016c05d530f80aa1304045530d8c9247e634a91f90e59295e3388a56a61717ec0f752f7839e4bda984c5f70b454c1e2ed81be85d30f54174530583ea041c41c530386fa49a2980c7590c894bfe2b782ab09114bf61018176a5f714347e092f9a486122297bc2e101454bd610091e8a5e7084c19652ef839e4bba978c09304521d9a977c0fb01494bb62fc9236a5d7140c0525063808603ec83152e98bee1692973c07300e21a2a972c37f11214b8e17080a6a5c3089412d52df87e206fa96ec10305fe21f441c8779000a01e2963c229209d49f63358e76a1170c1484552618dd2112a92ec1f5044148d6393915da06e4052516d15d219527be4f78a2ca3f31db445051f78e2e16ca77ac7231de941ce0489072a3d30c2c87551e78bee48da8dcce8d03ea3a228dac0110939418e0e79062a3271e9c0ba517d89d21ae283ec37f061641f28b7c0b90a4945a61128ec2a233115426b508f83f64b1a831c0a522d2050a812c7fd1fc5400e1d787329f6f005c00391e69f1313ec2474f6b808201e47abc473145320b43bd49ef8d9628a24f5c9eb0d9627ba7a9c779106a12527a8d1f901493d3e22891e89e8344d41b24f21a1a20cba78ec07300de15fc2d94eff8782430a77dc2610f5a05d277bc3fd24c13bd61fd8fb69de717bc3a14eef8efe20ec76fc495001201e2762c6b50d6e1a1a761c2ff209d1d963b2825c9d6f07ec0fe90249d5b1c5c38d823c9d530b4c16683551d070fbc1f14e77844a295e186825c94ab05b40b385f90b39294624e80d904b929262aa8a3ba272212a518c04f021a022a513c0ed095d28962a684ae9447192c3604a1b8dd6192c3434a178a2a282622d84f2940f0c0c07e90928bb3176481349fb883249f24f0c3f11f6d277e2e281ac882b0814187841493af1624234871c93a3176c7e449cd860a09824e4c20102e9271e2f684e10c3926d60fd8123039243024d9c9910e3926be31d92a11f55264e8d190b906461c944d98727135e264c21786150e4a2924526863d1f56330a4d9d1a30e4e1c9485c89af132610bc19186150dd2294452a863d1f56331a4d7c98d0be626ae36386c519cd26863ac863e93330ff40f591eb024e409a4c9cc330dd230d24c8c5490d6211a427a498d8eb210324c3ca8d14da25f609f8abe92d301bc036819492cb40340e9495f8afe1c724a7c3af1fa119062fa8640929710744b549438b0e177c92485b6927f13a4291493b87fa02e417a4937803e4462493c05b0185248e04e809b22f9246e7b78f7b0d5a3e0a485c2ad012e)))) (q (q (ReplayFast.packedGroup 6 0x7cc75b440f83ee103a825c30522790abe157904a945b040451655178ce2421452b551583ea52faa89c7dd0efe544603c800704b9543e7778fdb1126005400292a4aa1b0244847550b80a640ba931d2631fc50cde19f833701e954262f88644aa0f1d341918750aa0b0ff4a3b55038d3e1cba92cc3f924b15406379874ea9ff1d648d190b9131a108420f85430e8203d408b844ca9fb04fc7f1448980be1222a7dd03b1fff3ffc7f154f9986a1b2c6165223a4461cb2270c4e10bbd53de210841f01e950361f5940ca9eb17c44c651ff813247faa79c097013a148aa78c18723ed53be0c385b3180e16c2a76c187073953ae1cd8275074153a6a549398a9cf043405f54e5804a066a30ec61d01e9538e3da877aa9c30fdc8f554df8306066aa6ec5f9281e055c32354db825607b2a6cc1ef03d6049c94954d780be05b2a6ac03703665052a69c1570c7e07942ec859ea9a3183431f4f858c1a49427b1c09901360f9a46dcf8511b63d8aa61c09d2985533e10883e2829b0fec0d9814d03d9523ea5494cc836b06d4a4754cd8b0e1c72a65c311062e1aeaa24c0e1289145560239154a9930d3c1ba54c7840e04b40c554c58412409aa61c45b006d310e62285b91885206e371881d103553060bb800d10f952fe08e8176a97b0c6c16954bb8d5a0acaa5cc46709e51ff63fe8364980f152c25741b183621782601cc03180e16e460654b7a9521c72a5ac3130d1152ce22c8a26a9631164a5654af829a00daa56c35106a600daa54c357295143de02d90f6a95703c425754938b0e524aa54c359006d2aa62a0856e954b2a942dc8aa8a5bb01a496e54a782c60deaa52c58b06b21c72a51c5f91f4e00dc0a7859ea943061491485b50b1212baa4fc0b9117d52760aa837aa69301ac9a4549b831216daa4cc12902561c72a4bc359073152562fd8522a92717bc2ef5491845242a24ccc0f5015e2662a47c58f0bc1523685387c8a91706141d688baa9130d8c2cc54878b6646642d74bf18d2a1a645f845e5836e1792a42c6a5053d520e27e8a48a90351bc1b9547f8832468aa3ecb9304862fdaa3dc3bb26c551e61f8842b035e0f8aa3bc5f5251d502e214940b07c115862b4856101e951d62fc859ea6471c743269322a867193ca19547388fa168aa38cbb322f62ec2a37c24b04a200daa36c26d0c9a128c34552738b1249caa35c4650b6d425e84b8554a8d302242655467a00e40aaa32c6270e99518e08586fb0606411a42bc8570b3150f6a1e87f8a8c311bc652545f81b621cc3014f41868e3d02871c05d21c551762fc91b2970b2e1436186c90d8a2e1aa2dc3b11fa151663518732a8af153c3a85455893e11aaa29c18f03d14ff623f93fca8a315249cd53b78abe4eda894c0732251513e3519364a89b1a8c397544b80ae05b2a24c0f10add511e0788572a88b1624250846aa4b70ee492d54438a8e13daa20c5890e3950fe8298836a87b401c2e4543b80b607b2a1cc2750d1550de2a384f4a86b12a4266543384ce1a2aa18c3ad207d50be2548686a85b1724a15c5ff0ea150a6317843ca84f12a43455425877e0672a11c1850741489e30f922696ef2ddc36186c916f150861a3872707093c3668c857b19f92f065e28f0d178134563618d14a83f01b40cd42c3a8220f82014c029047a0b0c07a541d877e066aa0dc4f72833151c2a48b8ea82f17e42d2541587c60f9404d9410a827026404d83e4a8230d6c1ae8036a81f026404b81eca81b106422353c3a786148aa05c31d0e9d50261f08ff90e39501e0a190550439501622d84f49a7734ec3649040a7fb17e49fe50338af21c3481985a2a8070d5421383e2a8030d5421383e0a49b17ac9264d3b9a861b3c5c84b8f8eae1d325c2cb8f0d961b3c5c24b8f9a761b4c5c753ff80ae02ea9fec1570b494fee327871ca7f3015c08780baa7ef0f9c1f1831b05994fd61aa936a9583086456053f38e320f829f8c5eb0b02018402e85a2a7df1c7c1aa871c8ee71dcc39653ed86aa0fa281ec5fb20794fae43a883ca7d309b49a753e78b72308a9f2c7110d0d220e44188a0a7c719243949134a7c30d1c394876ca06b100481a5305823a4c129e9c72527a54f7e1a38364a7bb1c4c3a153db80b202f29ebc34727ad4f6619282f0a41309b4345443b8f8e209c10c83ef1fc20f840cf8401241210ec04f832505e94f5e11f8364a7ab0a948f082f8a7a71a5439653d1884e1d42818d0310b314f3e230854509e94f36262805509994f2e90e921726ad4f263618a3ea01b403490353a981c603949d453c79fc60d9c1a38bfaa78b0864563538987ea4e229e1c4f90a7a1492802d0050b994f0601984f8a4ab0fd492a4c9d993a3c129dfc7570ea14ef607780f1275148460cf9210a77700cc011816c86d30d1c1b453b98e1a17329dbc56701e94a3e38f928ea76b162401b53b3830a16d29d8c4270ea94ebe3ad874ca75b40648ac53ab8a920c749d4c2d3006a13e2686c6c31a194e9e2c58036a74b16e465b5135868e44d480a53a38e2e16ba9d0c39b273f081c9cec12d037d25ae20c896aa737275c27c5397827e4e5a9ccc58b0e394e5e10c9395a02a498e931843ca727042c86e4ac1887a2b04396500da01a487299cc4a92671495638f9254a723484480c90aea7130cec17c4c6b98e61b2c6354c9d8d8a4e2264acc951939) (q (ReplayFast.packedGroup 6 0x16c40c181390e7a1cfc39b871f0e4234245278b4b0b2e03d44d781ef015602c46978f5b0222123c7205645ac76022409c96438b5a0652973d2e72c831c7c39087232c821a4c687813f17ed590638f87210e46342409f8bf2ac77022434881390e2a1cfc38985b30b5e13340bf818503061504b1c963b2c7f3d8c012563b8e2616bc348871f01ea58d430f81bf039a4b9e5a5869316a12d3e044869102721c4438f87230e264b9c25494350b6616bc2a181832c7258ec5a7963d8d962fdab1dc1390e3e1c8cb1d963d027e50945df563da84a2c72b1dc73f0e6e1c7c3908a191912442c90d4b4f8e2612a42d9818301121a44a1a85430e224b9c09c871f0e4258e45a78b370b7a286409e885f01ea3eac3bf80f719fa01e410c8d4c969f04e4348871125ce12a42a196390e3e04fc48f93b7165a1c7c37486c7169d58e639e873f281e07bcb1a80f495b31c7c56c56378e7a1cfc07a810f03dd58d6088810d099958ce39e87370c7e32d2b18c73d0e6e15ac322562f80965512b16c64b0d7550261ef91d9281158ae37486baac53049c9b453d988063e9421b82a727b1589e10386270c3e03d49ce833d015e0be28e0c72107fa47028abc34922ad5896a4c8036ac471d6c1fa841d241958868fe961fa64e177ab0ec64b09521ba43508686ac371ba434356198d3e4d928a5c0212295585e02b80c2ac2b2b1c3658acaa9d31ba49a54b55827248da5a9d4e9006d2b7e5a98adf04322d529acc4e926b1584e3148750ac230a7414f8089078d533e10594ceac1f1ba43445325a9524c92b06c587297139e60818e789ee70c2418282fd1ee539e6083810b1cf139b60fd81f31cd9582e318821eac13019408182fd01b541e621a830120f1434686890ca96831a645a056078afe58160c285b2aa431c84a905407823a07d4a03560394d22bf458f9601875a48e2affc5e90bea06faabac5f92ae9539e02794e6abfb15fc91b859d00be466aafdc57f245157e615585f12be3017c2ce55db85820f941f0871902664da435f4ec1abe2576c76055f780ae491aafac12702561782af9c5f90b4546ae1d291aaabe3073c76055ef839e072475855ed8616097aaf5c66d24091936a19864d006d57a635a82cca6b714e49ad4f578082114c2818f5701f201e2af3c1f702121e6aa2bd4570de9579618e82d2a05b3e94201902cabc71d6ca7b8750839b07346d681cf1ad507360e681c91ad9577e29c95deabc314e411295df88a2545a760cec103923ad2aeec2290a72545aaedc1cd1e45576610f95d78f9e1fcaaeac03b0145574e0918176aba30fdc0f555cfa5ae0b2aae6c5470bb628228e5c20907ba472aae5c5471411572696b8ff4a1a3434419655c78a7a15c2ae2c30120b93c4e0fb8f12ab871f3c11055c18f9a21742dd519b824a466aadfc4550a621272adec6cf0d962daaaddc0e101e215c2a02c53d280956be00f95aeab730d2c1e755b7841606f2adac7f5115956ce04980911d6556c63da87ca8fcb089c16b87e48fc73a5474787e31d2556be019848aab5b00d4019835f21b143e60fa90f902e956ae112825cab53145c8f055a78a1a15c2ad2c8330f1d568e3ae8644a2a304248a84ced80a233b2ad0c05102d9567e6928cff0b7234e2902d205093a0044acec017209d566e36786c90dc1566622d9436a7d74fac37046758d2a19d2acbca310535565627491fcab2717ac7cd54ff8c2a53fc31e5591830a066aac7c15d06f556360818f2100f1445e030911704a9562eac28b7316e21a645b755898a52155aac3c06104a956163489364ab0709ac07a5581a95a00dc0a48374aaff0fb41bc464d8c9a12ac345557d82ba16821c4c385071208040bb557b8e9a187cabcc54709e555de38d85b094f329e42dc8a7690df180c0d587b510dd55d67d3859caae70a9c8ac556d87e655b2ab8c4f10bbd55be2c585b2aadb0e8c8d5556b80c2530a925c511249555a60379415025a00daab3cc8f0b723212882c10b22090066229804d003155962d392d6aac707640df556182160cbc2ab88510fed557e01e811f039204040d594e300f1557627e931caab7080ca5f55598a6e45daaabc52b22ed442608a806d04224422aaac09b063203d2aa9c5312aa3115424a554f823e07cc0d551a18a06468211dc2cf059608ec35c554d8c5e07e49b7554b825a4da2aa4c53d0a224cfc05e802300b24c5427a479f807a1e7aaa3c20302e9551622895438b2e11c2a97d52f10414ca62f59328aa831d6c1fb8721238154fe200942aaa7b1a8c801553b8efe01e2a9cc64b242954de7ed81768aef132c26386910aa21cb42bb8634933b100ca954995932a1b2c4ce55358a720894a8b553389a21ae2a98c6b509e954be406952aaa5b04fc80a552b86920f3aa94c6a70de9549e852807894871b2c52155258bee1672a91c07300de16ca8e3c3490ed91d8e01f8763238d54862f58742aa3f0d2c2018384aa3b02f417c521387de484aa8dd21505824fcaa8cc31d25ae3aa297bc04325ed3bbe2958eeea4d70c0c935540d8eb65032a4ac0b9292952761fd949c8bcb17bc2f252218bf24882a36c6a128d919063b08640a7571ad49d54fd584223f5298ac3ef26294b8e07e92e2a3e703ec8f955078eae541a7c2c5e91f0906d62f781b4a9930fb4a6453198eba516a89ec467263141f6034907c9d6f) (ReplayFast.packedGroup 6 0x47ea571c0ab0112359401e807d0efe1f3c3bc8835027206548d788ef0b5a393c26584cd2c6a554c28b8e551ec647ea090c089027206740558ae3007a01f409087790ef620d43c38b771bb6360c72a810125de073caa991a10a02393c6c08e5a96ef02ac0448139033a0eb4571803d00fa1dec3c38779106a048439f873d03de06545a7806f0e260a0c147829505f235ac0e6820723b604b49ce85df0b5a2ddc6bd81cf1b67374caa98dd496ef04e438887150e421c4c236859700c611ac01b823d05922dda6b5c03d0e4235ac2cb8b310d962cd26b5cdb31af603e46b54d7b9af635fc25995531af935ae05290611ad536ce6f58de72aa612cca124d6b9c2a386425e84b32aa614047254ae38e7e04e439e81ef1aca35346a2828f052a073c6a782f91aaa0b8457286cb15c504860448139033a0eb40ca80ab007a01f43bd877f0f0e414c3e78121287607346b5811f228636cca298e4f1bb636040f991611cb5514e14782950b5a50966be8de920c2385a6d9c03d00fa1dec829811f22861dfc3e78787235e50942598db31af950ee39f81390e7a07bc5a7806f0e26081caa591db025a16bc25284a12876376c6c181cf235d50ee388871509660a0c147829500c612dc08c8029006d5096721954d1ba146be72f954d1bb5360625884b71c89048639f81390e7a07bc04481950e26124c090954b0b5d04860e6803d00fa1dec0558089027206743c38d6b0e7e1cf40f781210b2e36cc6c18d7b1ada12f40f991611b0136ce01e80f9235e225a6b5cdad1b8635ac147829523e636bc1708db2824300f403e877f10be1dec8298779106a02ac09c87210e4616f4b018aed1662050c393872d002a0484450849927af19249f04f5181fe554c2808f50a5cf1c7c3918bef027e2d1a911d553089e116c24a852b1ca53d8e39e873f0e42116c504848f0bb650ea72ec8352aa6389a720cd650966356a69cc6cb17ad33ee67d86cb19f132b608290c49797185c31f4b278e3e1c843918cad179604fc5934d098e2a1cfc0748f630861304e39392228c2732d49c38ca8815702ac3094b4b8526065a56cc72121cd184e309871f141f32fc48bc6cb1991184e48b81390e7a1cfc39b87210e4616e45078cb5266a32f4b1986130c8a47ac08885710a22145ca4a95bc941f1cf434c898d196d245e3908ca90d3232aa055c691015604ec507891695971c7c390897094232d2c39e87370c7e191430b8faa941f267456789af8d2e2b4a4cec6990d2a2b5a4b9c5b9159525c66828d0f0d26342248bc71f15b22b743498ad482772d2c38887210e2612a4343868b0b6616bc1368321041e153c0c58b4f003e00cc07a8087099a132c9db848e81571a4438880ab027612a4135868a82771c7c09d89171a821c7c48fc6cb1a71245e39e871f0e422cfc2dc8917131a567a48bc73d0d322634696413b8272580405580890e3e245c48f86932c8204ec61b43898da2304a09dc089015604e4b00891f0d261c7c3918bf702720224a1287290156580448f86490d221c5439f871f0e420d1c4b8899d027635443358d67063a0c8c4b983e11ab21fe43b685951912100c62d413b82720224a12803d00fa1dfc42f85bd0b2a04ec1c4499d8e221cfc1908313063209d435d82f1170925c639b8970871302240558737071225c64b88df706420c7c3a749718d22095c33582a3062e38ba1c4c089015604e4b00891f0c9225c41a38729011202ac09c9601123e1a4c324873f0e3e1db444d87f9100a26741c48fdb0efe01f46a88313063209d46aa8d5305e2353c16b8b92933b022434882570cda19ac4ce81f712e6359c7289161020239743cf84b11c8d25ce38f872312e5267638f87231bba25ce18b93d72c2125c61a38729113620141c381730329247e09c87150e7e1cdc38f87210e4634145f78c31027e1ca45a3819d077e3264a058c6f032a100c1a3873d0e7e05cca298387033e2014406899c922f1c4c34a8697167e16e448b85af0c2a34a248bc139011216e4694873d0e6e06542d6863e81571a4404488ef02721cf439f87210e4602ac48f84a9135e503c48b8695141e25c409f8914922f04e439e873f281e1c843918a11122e04fc4b949af8952022450c869111de2d2c07a9631167e16e47208d290d2a26ba720c71f0e421a5c34c959e967f1c8459f8d2f8d2e1a6467f4b3f8e42293e68186951a0d28660c18194935f12a4044873d0e6e1c4cb2185b1030626bc696491f8d2202244778b4b02721c8438985b30b5e13340c28183169e03d4b1c8fab2c6a247c34c8a19167e16e459a491f923e28660e6861f2739247e3908b310b722cea477c713094a16bc2a084cc815723bc0448b4b0d2204e439e873f0e3e1c84391891f1a0a2fbc09f8b4703de06540c1963901ea128408880b10156123c267491f811204e4527891f032923be09c873d0e7e1c7c3908723281e23bc50c491f9a5e129425084a9169616b448f4d2f81122d2c34881390e221c7c38985b30b5e13340c185412c721a1c9734b4f8e2a1cfcb1f4a4f96962d3c5274b4b8e26548a527d63b0a9a1284b22891fac821c4c2d881830d2204e439e873f0e3e293c349891f01ea2d2c0888d2e9697247c0448b4b099d247e39e873f0e3e503c48f4b4b81ea2d2c39e873f0e3e34be0f78b5096971c7c390805b091e02c45a84a4f8e26))) (q (ReplayFast.packedGroup 6 0x138c35c4dbd8e2236ee254920897d32fc45f4869717d936ce25285b295c704140818e1a870343c434441cd8e4e40dc9ef413b906a2162055c337089100a6055873d0e6e1c4c0148ae30b2e36cc2dc8dbb02762aac56385af1b0218ea09dcae3015600a42cb8595039a36cc1c086cb15ae04ec5564dbb80522b8c6d985b90c2a58526dcd0ff2aa536ce38f8ccb95aa1b2c56e4ca78a220444ae34b4f82160cb2593d63d17dd073639181cd15192b8e0148721145b020455f45078e7a26321c0c6490e4a1cb498688a306c62204331413b8d4204ea0e6c72302431b2c54740818d962b0a014c029077e02ac09c8e2d033a0efc39f8737052e1132014c0ab024200a404081cd15b21c84246845b0702113c38f85070d4a0a4414282970cca378c6fb8e111c4a389c11282ff0a62421412e4507815604840148081039a2b64390848d08b638b41c0c29905260a040c88e4f1caa38746ed8e051b56025429882ff2609073609080ab145a391414c8e22824300a40558721070207346538381005204845a781cd00fa1de483488350e3e1c843528283051e0a54332850715c6199471e8dfb1bce19e459395aa994f2b8c7224b27861a0bfc70f4adf844a286617f825c8a0f4d0424d84991bf6036400b825c839b0484283873f0e42121c28b81390e7a07bc0ca850d09f61cdc38f87230e2601f459387790ef620d43c38adf0b5a286431f85df17824e7465381cd0b722c7a56fcadf25de36ca56fcd7d2aa635fa283c721090e13ec2838db9248a332c56f4db98e7a148409c873d0e7e1cdc38f87210e461c4c0ca864503de2f045938ca70b5e16e4aa581cd163d141e39081390e7a1cfc39b871f0e462b6402d81950c8a07bc2d68bc10a0e329e653813f16412d3e1c08029024202ac516871f0e4238b471186a5090e19945a78e25253a01f471487790a1a39725a7c66515b219e433e805b00c238bc6fb8d771bc639dc07c9056945b00a45164ae38b2e1e5a1c0c0290702356c516c5970e421e5e65586cb19510e063cb8d4f00521c7c0558d650d4a1994390848709f6355c14182951aa2355417f822504ba1f643f08787107e4b8c6a2805b070244946ae4797815618766b28577851e355a1c0c721268212646ad844f09190486055871f0e4200e4003803d0086012c0248d651ab635146a786a5224a491413c828b0cca35746af8d511aaa14c417f8797093500a609c8089033a0484571828f005200f40248d4e8053022409c8195033a0eb45a7812115c60a0c147829500520e0405585770c3a131c390805b1b7e123c56f8a2d0c66392c6b092231b5f43fc03e4a2d811204e40ca819d075a2d3c0908ae305060a3c14a8029070202ac2bb861d098e36fc39e87370c8a249e4938a2999ba1b3469449278da21b2c66f461d896616b47208dd11bce390c28381f9145915de39e87370c8a04e40ca872108da165c26385ad19f6141e7ad8e591bad0e0608884b7097a141c02583808a0f356c6e88dfb1c2a38f408082ff26b64d0c72390bb1c610e062cb83811aba374c03e81010ef61e7c416801508e21b4423a43818b2e0444228838109f614442388daf105601f441a95531abd0e061c0807d1a9a35446a78d55044a577c0838d672176150c6ac857303ee10d431595c104350e063bc877f106a217c8bb85bb0a4e030e31585728053022409c819d02422b8c14a828f05061a841d68195169e030c2838111097a00a46e98dd11b9637246a68dc70b2e012c08182ff044a577c8d6807d1bba1de43bf90bb106a217c6e795590b7616f41c08576805304440e38b4f00de1c4438a87130392187427d855f0a2211ac493820723b604b40148037007236bc03e8d5b1abe357451495531b6320d44154daf8ef21dec41a882d145238f4aa98e3e9453165caa2847108a63922493cdb91a9636ec0259545145201f230ec111169e1cf439f933f017a0b5417880390c3a36e46d88daf044a249c03e8d4a924f1de43c088350fea3764aa98dbd2676577c6e2461d822201bc10391db273a552415c861c8a0f022409c819d075a0484571828f052a030c0e38195169e1cfc39084c700b6141c56f81c91b7e47ec493848f01c60b541788dc1007a01f43bc8781106a1fd49118dd99c2e36ec84092691c653706037873f2c4e352a6dfcadf09f614546658d551ac2357c6ae8e790c6614ac6d6cfcd2aa5332e01e807d0ef220d466595531c9618cc2948a489997392472986330a56292256fc05b0e42374c6a6803d00fa1de441a9553244635ec6ea45078e2616ba061c1c7027206545a7806f0e7a1cfc25984b70b5a030c27d851d0a8a28642838adf19960bc4059935123b5141e6ec8dd11a9a375c0258f5b0a0d332e0e48e591a9636fc6e0803d0a0f14b452440c3838e1cf438980c30bbe4e7c28381c91cb2352c6de8dbf1b8236e401e852d2905141e39e87130bbe1c846ec8dd11baa36b46eb85c51995030e39e81c70e264f3c7e485e123b64c54061803915be37646e88d4d1bae3d6c296850714912b7e39e87370c8a1c8456f8cfb1cb318bc3198e5895bf1cf439b8645038e04e43918597027e3c0c70a8adf17ca0cac5db4ae3811204e40ca80ab0e7a1cdc39087131bb62b8c0e381c91b86081c9ce88ef1ad616b4250863f0bbe492c267805b1af714542474d6b89961334b1a8b778a2e) (q (ReplayFast.packedGroup 6 0x3a74a918ea2ad17024c0fa8305116647a4296852f1d32580c75156899d1a0654b43c6330b5a3a8c29681f90c11443e17e82d721a2443c85a568582065a0e3bc90ccad0316b475150d78a5a435a9d4c0f725ff3a8408a9191a19a398a3c8c3dd00e608442a5928301ee0c6c3c88e9502264acc7318e8f25fe3a448d6837d23223a5a97fc33d1f65402674b82751d1d1e461ee85d90a9608449418d690f223a7c2ed93a9204e1adc8044791a5fe0f742ec854b04224a0c6b48790acff1a9c169479181ee019c294809501b61f3c1ee809b0c661e4411081c708664adc9be9269003e00cc32594b6a5ff019c9248c071d3e00cc95b81c70f2139de186811525fe3a7429f95b71cee19acb3755b780da1f643ee90950fa63f6c0bd817706fe0014091927b1d2e3a6404c828d04124a0c74780f51d260c54adb8e949cef39dca8bd6451d1d4bfea8b8115061a19c429c967f259a570424e8e9f1d36113c29e850d00aa4bfab3fc83b107a3f6c82881772cfb004c12e5517897212fc74e8e9b08a214e4ae095171076004ca9b54c19096211c3d594c0acf701b408980f4acf30f240e381bcacef07dc180887caceb024c1839092a1e70bfc1828e9521e63a4a93bd0d924ed59ce74b83931d1159c61cb8e90acdf5764752566d85fe14ac035810b0a9e15247518e9f012a3a340fc90932cd74244aa95669807e5992b33c52f1d4d442629b91091d4559960828078acc73a54b30c2931d2d597e08587030ab5586e4428ea52bb2586c731565d85ae0cbab2dc3931d2d596633486ad25a1595e1c78e96a58f024c96356559d2649a47455647ac9a591ab29c6710a7242443ed9651893a593e00b8a56ac9b042cb25c30d26b5592674d94058a1a5012884c5310a563a7c750809d221158fe2ed8feea7ef19ac84587e1103a413c35386ad1d3e58fc7f7504f8df219ac17f86de859f1be433582ff209e024c048800f1d263a2c7f3825d07ba0c6c16a87e1059e207435386e0a09f0bfc034904f0f3245a48238223045221d474782d51d261b8417492671fea1a9c1ec93f68ebf19ac3af9284ac8f398cb22c28d1d2d590e43a884eac7f58fcb20ce8b03e63a32b1fc5db2c7b3a8cb1dc1f91d1958e6746811903ee460474c475f8006003c3af5635812a14a403d50eba1d63a22b19c3f12615566e76f8e96911b10d474c48858df60c0c0859633065e19a42958885111a566a442c6fb0606042cb19832f0cd2221434dc6d30d3558ce33483030df614ac3f6963190821b92321ce950606042c9ad8e910c86589e13a8e968c873a54b0d8ea5060614ac0858e8f007e01e43bc87831082214432186c72209586e181810b26b63a44aeec2831d2d3b7e74681f103e607e40fb8e8b1d463a64a6381910b5a398c74e89fb2122428c76f49fb8b5a27ec74994c70fce5774748831f04ea09ec1df8e8f1d2a10c411382d7079242d2aeec5ad13f63a4c74e94c70322398caee96038e963a9aaeed5dd259200248f255df94ae3a72aecc2991d2d223e187852f095e16b43328ea3040a1b9495d8873111d571e0c88e96ab8319c42288539093943962d68ea30aea14ec10290e4ab6f089c16b8245216a56ae918952aab13420421a81f72bb156161ea83fd1fe9552617690f6aa8b12cc5124aaf87fa02bc0f74aa5954a2aba530ca6914d616e45394987930e2982760c57f0b6119d69e988830ce9261e3698986918b3b0446255238b4e3fda7f0c10b213519d632486749913040410d4bb787de3f825b9cd55086a356258bc5b9176e16e409f8b1694ff322458e813f177d29e63688b7294eb29e453f4a6194ee298409f8a74836317bc0d84f0baa463c2c2818ea0aa47142427e8e9ea8a70f2c15b4a3b820a28ec982543b88a249b2a12c1f502f54cc62959330a82b14bc922540f9cc2393c3388e04911703e4445539d80ae05ba6bdc05b0e4235ea9a8c4fd260a1ab4424884309b14d0e02f816e9af7116c6bd530589fa5622942c30d00f549160828a3b0ab53946922866b0cda3942922ce070cd237f2920c511279d488e1849284a41b005424a4fe19fc208241f05209a97213cc725871c9553082c2e981c08a33044428c8aa8a3fb04cc0de4a6794da1b4453351af8cbe32a2289c5130ba2572a7a0c219207539f63938f40946f058c51b4a4d84da0a8a51bc3fb0bf2503a500d0fd1cfa28045208697146d28065268e7c9223025c04d8910930326045004a4d8d2a1a6452651258e721cec8ff490b9cba242a87ec923121d288e04e809b1445421638c86869cfb561452f4e6981d203741a14e65a10a256a72cce591cfa399416b8e689cfb0b6416e8e7c94bf291c3658a5ea10b106419d82aca0af03a407382ad086140de04b809b1d263a3c16b8e949ec73a3c32f8e9a9eb7027404d86be9e07072c10e4e818e721cba4adc09701363a0415683f512b53a0604d80991ccd39ee1fa920c9cf3026c04c83ef07c90aa604d809907520aa4733c3eb07c9397604d809907da490244cc89921fa277a72cce671cf60b847404e538c96586a725c03500660d7a723c24d2939390e0a5817f03313906019858d23fa56dc2ef4e3f87de0b9c18a83e7041203d2055c3fd015538f61f78e3d057a0b0a71ec0370376505270fc2c107de4c546eec2f7021e02f26ecc3f9049a0bc26e2c61f0e99370617387709b7f) (ReplayFast.packedGroup 6 0x34de99d8e9e8d1306e4750852b0d123a241038e8b012207c440c8e9100d23a34084820d1d320c2c06d8873041e4aec75146899d1a06e4750852b021218cc34487b110a2155436693308d13206474894252d8e5b0a0dcc6891d2a06e4b308e628d135a5c75281b91cc63a3440c8e9103e20bfc0838689097212fc74e8e9b0cda114490296c50fc220fc24c46898372398c40c8e9101e203842ba95bb0be61a2469b8fc51d323a5c14681911d1e3a24b65c37f26593f1610889a09a6f206474882ff03e203c40708e97032256dc744468981e203842ba95bb0be6206474882ff2d2e3a940dc8e6301de3f0c04592af1ec6008401180391d1e08947e2825d0fb21f4c12382d505ae3a4c16685230d6a1adc75386890df234da7e2c6650cda3f1474e569783724286aec8e628373428474c820d04123a34744927b0372514e7ed8892837306e475290a11d320844751820d1d12082493d8e8d02025a5cb658e9d28a63a2c04888191d2201a40f8877f21963a3cb6a80daa8a714ec2998ea728a63a7ab6ac8191d220bfcb6a56cba1423a641048e8b01223a3408082111d460834744927b03723a9440c8e9103e214dc97e92dd1fb63a543bf90cb2db15a5e25e8e9b00824d1497e50a183723a948509696a8a7118451250a1adae3a247468101041e3a8c0f8843521425b5c7448e8d0202081c7458091041e3a8c40c8e91061601a40f887cb0f92425443e96cb0a6e3a9ca298e9cadb7420436788acadaf2064748837f061606e47528e8d02024b948d696d6adb30a2c74756d79d1e5b561458e94837306e4af4c1011d1906e6af488191d2207c40dc8e9d0cda48141858e992d8e5b4682c90cc837306e474f80952bd2477e40c8e912d9e3a8c866877921461e9c96096c71d3106e640c8e912bd207c40dc84b11d360104a248ea72d920c1417f8e931d2a1ad425491dead932064748806903e241bc0488e8b040e0824b645449861a1d7a0dcc46110323a44b67869101e203bc6b492490cca512474d804100f21de4834908b1d265b447f792c50b0e06e4b69d2d705a55b4632586b50d11512628694490556121aaf4d6cb1d4e032cb678ea30a6e3a74af49682ad9f206474881f1041e084474496cda3d23a62b65c0cb01b2206474881f10a763a8c10782112d9343ac74c56c581b22064748866d0a6e097c751820f04223a24b61c37f1d31462e16984f90792462aaf4c7a7214e032c40c8e9103e257a474c94531d46083c8f48e88abd308341048e8d1d1249ec44954538196036440c8e9103e203c42ff85331d3e118487582071d164b1498f86a71d2608a4a294819ad622064895c1071d192066b6281f101de3a5c140828304ea398c7528e8f00ca5b0c40c87811d461fd4b648e9906024b0c74f8e8d086a4cf4840912b1d260b5475382332bd15b26b6287a72d8f07c410682091d1249ec0bb56c58ef25b0cb59512b860644aab61d6b12d83040c86656ab841a0824b558e88ad7f595c74c56bd8a5a431ab5dc7b12d7320fc24d4819841e084474488191d195ade439883aad6b0a0c74856b3ad32398ab58d3f71d295abeaee8ea490334fdc40c56aba0d63a2a40cd6ab1d4e398c74c81f101de3a5418096ad06fa2062b56ce631d3210d418081012c4e3a3c01f90d105aa0b5c74982331f5a3e8c1668e9d0cca1ad447b8e9ead57398c0808e9927ee3a5437c88ad0fe2589c85196a9a1963a3a9fbc27b1d2d206608084351032104a895c6f906613b0e0398a0101ea4a0c18f83151d263a4474a8093045244ac08193f71d855a9e18685270dc95a2e3348daf09354c5e1848ea705fa3a5433d968aa54b036406482fb08aa5a9c33293171d1e00fc95256a7819223dc01f9008ad4b0c041878e951d4e045c2a190f0ad47114c26c56a184fe3a52b4fc3210a9a1bd2b4ec4bb1d495a6e13e82851d2a2214752569985023a5ab4bce9525ab0a5474b5167a2ce05ea895ca010cda19ac74e912b1d4d223e75386fb0a5e042c33282fb01e612a44478e8900ce0804b238e9106323a4c96a88750dc9591e100806706fe3bec84990770fb6004c1304efb801a003c77d4fe58df6042c17d831f06363a4474996471d1e422c7f2965c911f12ac4475695812608a4761569185f60c4c18a8e911d3208a41bf82610f5a41aa9c9c6fb27253f3e75380e30a5e14e429d85351d423a747518e9f2c5a12a47f7860d1f9d4dc674483971d3119ee3428e9d0cf63a9407b80e501c2038c06e93711cc60454b3d8ea11d1a3a5438182fd05ae0cbc3fb885126614dc6113823f0d0a3a7433d8ea50cca03dc072803f00f223dc3bc877b0f023a7c85393710fa61fd474a82fd05ae49bc123832f0d4e3d8c381845b1d42143427a5371822e3a849b8852b0a5e3a743428ea6a6e3045c750803f0cca4dc494e8e9cad1f1d2c75153719d1a045c750803f2cca19943bc878320d22144b478e910d0a19f47538ea50dee4dc2b47c227060a0972b46c1171d4214ac29696811d395a2e0898e63007e3a3408b8ea101ee038c0fa968b1d225a3cb469694ad1f03dc0898e63022e3a84746968b1d2207d401f80e32d223a74b47969584e20df403c96938ef21e9c0bd56919d1a044c73181171d4203dca87568f81ee044c73181171d423a34b458e9103ea35a4a9190cb1d4618cc3bc886d0c115a366b4852b0a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x9c46b4812d02620e5c74c951923a53aa63788a4987aa0bec013802b006206e407a8a4905a63a4c37a867b2011292601582fb004e0f54019801f1ad2504452486f50d031a0438e4a49806600ac013801f28220f241ea82fb023600c42c7813509f23a2c74f8a490cca1a1474e8ea911325a3a754ce8310f20fa2524c271084e3aa49f643d581920bec08d8033003e009c01581b91d220c3418582ff060a3a9c74c8e951d2643cc75094152cf63a34731948f079250441ee83d51d1652ec7f98e8f0e961bd401f8ea30c6229242c784f91d3e432ca7189de9493199406c80c91ad21c748e28e9d11ee292474f84fb132152ee748830b1d320c34753968f1d220c14749830d1d4e1ad474f830b1d32523c1ee8e8b0792009c74690f31d42036406a811b0c6217144ef87bb10ee180aa47ce9105fe3a540dc802b05f650541858e99004e03d41828e93061a3a9c0188d6905a63fd4359833f294a10c2a0ace91061a3a9c2a48e9f0a9e3a8c01390f31d420c14749830b1d32036406a82fb023600c437682d307920f7474585c513be1eec43b86070c623a32879c30d1d4e06e42a190f2a68b1acc38e531f8a921ac4962531d81aa081476f83911d314a16731862d05ca433429682e50ef21e0c43688510aaa13ec7e485c30c0149f6032862d0a5a0b9443e884711623c2c27d8fc90b86517a93dc1f921ad2076335830d04ba1f8440e96a6a4bb07d474651df80ce01a4b388e88902f14bc29c85351d423a7474f809d1129104e74681f506fa03dc06e8e95037201d408c8e97071e3a64b5284350826205c85182752d51474e1838e92a387080403382e50ef2003443e830b06025ac47485163807e44461398e8ea06f14bc18790929fc321dc41f8e9b1266555c74e49338c660b940298ea30a5a07e4446c55509f63f242e1860280a73a6c3198053097622347318ea700821beca0a405388c218cc17285511d4a133c381965f0aba14bc27d8ea7279e26447e489330d4e1ad42eb8e8f1d26014c38180731ad2523ca85822f0e3a4a441a982551d220b541148fe0911b18cc17285510a9a01cc19284bb0cf246a473181191d3643143bf87830f9e2144785809d2c72460444682209e170b942a88e9f1e1614a42aa49338aa215340398325047e458c25d867923523a6c888809b013a40dc179851f1e1624ca888c551064a44428b1c55100e60c947528a0122c64446b1c9110a2c73a94500807322c63a640439180a2c71c0c31982e5086a22b43f987cf24ba16b474451118aa20c9473181192302223403f507d8a9a06e418b967b140241f287cce91044a3a7452b87e1107e4b2283ec2971d493f1618b90ac9ec7040403c4e77861252ea12cd66f04b2118474f84591d36113c73b8ea10a3e3c2c2948ea105ca3a343198555109620bc98e8e8f05123a543818ca49cef09640118115011639dcae38e889cef096422c81b900da152c017811501ea0bec011808b1d1a05cc0cb828d05260efc7b18e9518f610d474c874b1d4e3a340fa8281051a3a4474795b724f909662a58e8d00da06e460385ad1d12096474886850cfa3a9c7528a011cee1e4475081152b051e4629787909cef06e417d83031f891e460fa806705ca18cc37b94c10ab509666038e8d04b23a8473b907d1d4a19e4753830d0f2141f673b82591d42152c74681b914021e4417d82ff1f8b59ec74a4791980e19942d68e8903ea206474c82e5258e543474987911d1539de12c8ea11d1a16b474481f5180e19942978ea7103232863a58e9890330dfc99795ec84b33a342a585ad1d1207d4603866500da06e408a82591d4e28943a58ea51d3228041bf80f502f60c743d78e9308c741444e642599d1a3a240fa8e76837306e475082e504b214b475184632d9e398a231c8191d2206e475082590a5a3a8c1088e99041e3a241bf8e8d041649ec172863320fa43e212cc1b91d420b940f88e8d04b23a64106820904223a2493d8ea30c6205dc3d88851238509660dc8ea105ca09642318e6319423a3440c8e9100d207c418580db0f9e3f14744820f1d4618c4110907d886a598a7e2c8191d2206e475082e5194207c41859110994306e475082e510323a4404880cf1d16081c1048e892c8e3a62231c1b91d420b9440c8e9108c60244001800d1d16081c1048e891d324d148e944639d1a06e475082e508c63a94b678ea3219a1e0c42886898dfa22ba231ce8d03723a8417286891d3a206474880f108c63a9c33c91a91d36328418583051d323a4c108933b1d464314785863122c532860dc8ea105ca096440c8e9103e201ea231c1b91d420b9412c88191d2207c494242e582123a3212cc6650d123a740dc8ea110323a4412c8e631d1a118c25d84b51d4a3a6c33586331d4e3f143448e9d03723a8440c8e9100d207c41728ca101b621f443988470aaa13ec7e485c30c42180c7514ca18d123a7423088191d220c2c1828e991d260824108931e85cb06e475088191d2201a40f880ef1d3e3c2c229855510962124423882f108621f4aae84d9060a0bfc74786a71d263a5411682e50599118e74686891d3a06e475088191d2203c407084af2492008c22c84631d3e147c0458095254e060c744907d1d3208241088e8b0bce3a8c2e28ca084b3477c40c8e910616096474c96d12d55477e8ef80032d913f1604980951d26) (ReplayFast.packedGroup 6 0x577c15886ab1d2a04b418a812f0dae3fc43aa4a57825a3a2c15886ab1d2a0c5474c83111d260f2c1898e910452136c07983d5023600cc84a87b5056e06b435386ad1493170c27c8e9e8d571aac7318065025a3a2c89584db01220f54a71889da1261b9e85190cc8d9310d474646ab825a3a2c15886ab1d220c7c74c83191d260f2c74c8e8d086a44ac3f282771d1d1aae89584db056203cc0968e8b012200cc3558ea30a761b24731889d1d3a1b9c332866b2d3a12ba373d12b0dcd227689586710dcf45a4a8b46c989b601a40968e8b01220f5484990910f3241443648e9d0ce25942364c4db025a3a2c04883d5056203cc03dc07b218e512433280411d4a46a474d46aba9c644ac26d8069025a3a2c04883d5212616b4b298e9c89b704b4b2042b19d1a0ac475394e3025a3a2c0f986c90d563a7c1588ea70056009c0dc84db01ea03dc5248e9100d202441ea811b006600c406d87990f7221d496386e71d261a9c8c546c98d923a741588ea709b62924748812d1d16024409783d50066199433584af1d4a3fc48d484b709763a8c74d8ea124fa398a364c2b11d4e00ac01381b909b603d407b8a491d2204b474583d50ce214e436446ab85623a9c01580270372136c07a80f714923a440968e8b07aa14d43558e9d0ce21b2674681f324091aae1588ea70a6a00ac01381b909b603d407b8a491d2201a40968e8b012204bc1ea8ff11d4607fc35542b18056009c0dc84db01ea03dc1588e9914923a44034812d1d160244098812f07aa00cc6b4874b0e3a3a8c0ff84dd1d3e14cc355c5c501b621cc30544dd8d62567226dca491d2222743648e930a4e01a40968e8b01220f5426e8e9d0a9615142a68ea31d3e3a9c0ff85c524061ab43cd8779108a136a26eca491d2222743648e930a4e01a40968e8b01220f5452b8ea70a9e15247518e9f03fe171422a879b108a1aac26e4a578452149c0968e8b07aa295c33887e1258e20fc0ff8e831d4611542a38e9e913b2924a86889d215357a4731489d9d4e3a340838e9505ca3a8429f828921f23a3a364c52705623a641ea86c91d2e0e4476f46c98a4e29247488069025a3a2c04883d501b61e64849879b0f72414484888450d923a9c44e85451d3a19c4b278e838a4e127244ec12d1d1602441ea852714923a4403480db0f721e6c42286c91d4e424c848811b00623a7c74182d30792277c44e4e839d3e3a9c293809107aa01a43cd88452126428c84886a709b6171444ecea30a964b2c74e47e988aa127226dc5270066007c26e84db08aa114c27d8e9d1d36122c25a91908d93149c08d80310a9a153c2a48e9d1d463a7c2e289df08aa52ea158ca491d2201a40968e8b012204bc1ea811b006210040fe889d2a1a4ea43dc82b10a4e15342a785490f363a747518e9f108a17144ef84550796546426e42b1a7521ee444e950d025a3a2c2008a491d2204c409780311ad20ac433291c51d3a1fa43648e928fd307f41ea811b006608a41e592c7211606b429887d90b863a7c84a84f90d4e0ada364c6e91d050ac6019889d2a1a04b4745809107aa07f45248e9100d204bc098955d0f321fa4200803129223a0c749822905621b24854549180d235a4353871d0d665242acec4f909ea17b42f05491a9223a4aaaecd692aba3a8c2998e9f263f4c7c38e555d9ad216b474e959d0a623a7a9d4c89d2a1a04b474581fd14923a44034809107aa009c01581b90efe036c29380f52aba3a8c9d4852b0b5a3a729d4c89d0efe04b474581fd01220f545248e9100d2543406d802b004e06e429393a901e9567637a95838d621c72aaec52d27515436013802b037203dc17280f50a863a8244ec12d1d1629247488027005606e4753950d01ee0b9407a8ea10a7e150429e8e9d1d463a7c2e2889caa331a9c7418e92913b4b34b5b889caa1b3a9c0968e8b03fa2924748806901220f54a8694e301b6424c43990912a323a74338959d093954660968e8b03fa00cc013802b037216b4751889d2576170c2e28ea11d3e46dc9db8fc8aa1b1994753812d1d1607f42008a491d2204c409783d5006235a438e864b1d063a4c96394e3825e04b429d85391d463fc474e4e8385a63a0c1664a49acb604c409780311ad209c45248e9d27db1a0c38e4a499ad204c4097803104e21a047538665025a3a2c1ea93ed2d32398c5248539023600c417281031d423a5429e854104fe3a7c7518ea508aa171424e9659106e3a4c3da884313be52ee26e83c92cfd2926b4c8a491cc54fb66b48131025e00c413886811d4e009c01581b901ea4fb4731969b022a3a829f6c02b004e06e407a80f7026204bc0188271025a3a2c1ea8a48a3a709e47474a499ad21a0475385390cca0244acd876a87ab00c46b482fb07aa474c75393ed04e22924744812f02621a02524c0d5023605dc17d803107aa4fb4138866514923a7406c96baa7db0f549fb8e9506025afa524ca4907aa35a49f68e9f291e474c753548f80624a4435894a4a3a7474c1ea53ed87aa4fb4b5f8359149235a418783071d4e3a4c3599398a82b0f74745510d804e00ac08a910ca7db134452483d505f600c41389291089529261ea8a491d4e474e18196b09d534fb40ba4a4987aa0bec08d8031149215342a785491d3a3a8c74f8ea904e20df48e98e892a8e4fb67ee9552a3a700c41ea82fb1d52)) (q (ReplayFast.packedGroup 6 0x3a440988e8903f6001c74e83d50ce214e43b588991d2a44ac4ef837f059e3a6244cc76b000e3a7409b8e910ce204c474483112d223a4a3b5c0071d3a04dc748867102623a2408d8027005606e43b58efb01ee0b94895817901ea3a8474a837f0a8214f474c8e971d463a7c220913b11313bee0038e9d0a7204dc748867102623a240fd809100ce0f543cc879b20a220fcb2849df800e3a7429c81311d1207ec1ea8091026e3a4433890748ed7001c74e8539026e3a4433881311d1207ec04883d506fa41d40bcc0071d3a04c4744811b004e00ac0dc80f705ca03d475085410a7a3a8c8fa8e9e826f001c74e81311d12046c013802b006206e409b817901ee0b948958ea11d2a0c4c8788fc5221609c429e8ea71d460df413f8e9f1d4a19a48fa4179826e05e40988e8903f602440038e9d07aa277c7538e9705060a047528e630cd21daa4efc09102623a240fd83d5026e05e408d8031064209c41be907682f3001c74e81311d12009c01580310372149c29c85370a563a9c7518ea10642442c13880f5022a104c7314137833e04c400381792bba04da0bccefb1d42067c0bc831f13be04c474481fb0236009c01581b90a8603d497f81150ef2398c3d390da9df7067c0bc831f13be19940988e8903f602440038e9d00ce0f542958a57ad721e6a4efc007026244aca868e9504fe04da0bcc1792d5d0a360988e89012207ec08d83d520ed05e60cf80071d3a04c47448027005606e43488137064254340bc85270a5603d475092ff022e045474687791d2a1e9c835837d2d5905e60988007033e1a4409b83212a1a19940988e8903f602440038e9d07aa3a5c140876b1cc504de84286870e2e04da003c1311d12019c1ea8d6902f219944ef80071d221a1433e8ea71d4a0a34745809103f6295c3cc887527ee3a5437c86e494af05e40038e9104d6009c01581b901ee0b9407a853f1d410a36099813527d9001e0988e8924ba00cc0158027003e04c4744800706fe3a641ea81790cca277c167837d03723a5c1468e95088210c4a0888951d420b949638e9324d2162c09b428d82623a241468e6302f219941ea811b225654dca8942cf862a0c6c74a8e9322564b1a146c00702623a2477d8e83037205e44ef81311d123a340fa8a57221a3a8417286651ad23a5c149828d05323a547478ea522d20b3c0488ea71d1619fc8054a578cca0c54135831b1d2a3a44749912b2d29277e4ef8e63000e04c47448a571df73a641bf8e83ad323a4252bc9df1cc6149c0bc8027005606e452b80f525060c8c7e74a57810e045412c8ea10a5a3a8a4efc9df019643324efc11b01ae04c474487790f4e05da3c8c1311d12009c01581b914ad05e60988e89023600cc0bc84af0f223a8425c8e6313be035c065817720b23a0a4efc03302f212bc3c88ea10972398c2588e9b008204c4744811b13be3a8c10181771fb61dfc03e49df8f223a840bc800702623a24013802b0372277c74a8a57a306045c74c90f106fe3a424efc03302f212bc3c88ea10972398c0988e8922564974364479182623a2492e8790939b1becb01479182621e4473182e51d12046c499d6d102ed1e460198179095e04c474483d5023600ac25d84b51d1a3a9474d81f50c661e440bb8ea70f6241f442888771d2a24cc78546c982623a241ea811b02ee295c41c426187aa3e8c7498093218d05e60988e8907aa046c293854b0a8a14fc7518e9f1d42080c04a82e51071001e0988e8907aa046c00385270a96151429f8ea31d3e3a84101809505ca41da003c1311d120f5401981b9139a12bc33280071d4205e4731910d1d1a07d413591671d2105e60bc8ff11d2905e60038ea1006627342578027005606e43648117112a3f1483d8fce800f00cc4e684af0cca0f541728efb1d4609647318ff102f23a543d78fdb13be41443bf8e9100f2001c1304ff182f23f6c3bf90649df70b9401989cd095e19942c581311d120f5408d8d69040614b483b80911df63a2c748813327d927360bc8fdb0efe3fc473189cd1d22277c74a9065a2564332741c4b1218a3a6a4efc02b037235a43648313112a205c4ef8ea0939b3fc473181791fb61dfc3d7905107aa3a0c4e68e9501961b227f8c1790f62214401584b9096a3a347508e9b0c663c2c7f08e950d9241f4b3349cd87aa273403c4e83a3de2736003825a82f304c4744811b02f11b260988e8900ce0f5408d80331d060c5c189831506223a9c7488e991d26080404986c921260b947508ff1096e3a9433589cc9fe312bc33289cd93921eb44e64e8382623a241ea811b004e00ac0dc80f52cf603dc7318e8d03ea05d483b8a579fb6000ca9d4a49a7ee3a424efc5291d4e3a7c342948f0de91b263d581748d5709c41be906a89b71edc3ed822905630dfc12d413187aa046c0198d69025a04bc0988e8b01220ac426d86ab1d4e0c5c191831d06423a5474c8e931d2244ac1e580690d923a742d68ea3263e3a7c4ef853320c91b2615886ab1d4e0c847488a49063a3a4c11483d5062e3a5412e866d1d4a0c8c74c8e97025a3a2c1e5912b051e3a3c36487e494930ac43558ea706423a44034812d1d160c8c74c831d1d260f2c11483171d2a44ac26d80f301220f5408d80330fb21f6c84a87b521260adc0d685310d4e2922355ca570fb20ac43558e9506263a441888e930452) (q (ReplayFast.packedGroup 6 0xade84590690ef201f2031c0731d2243cc73184b11d36010425b8ea500c63a9c33582b7059e3a541888e93211641a43bc8f631d190b3e7528e910cd6398c89591f10df21e043fa88870d360cba15bc4b11d36010425b8ea5140214fc03981b901ea22549db80f71d2a4f3c03c86a70ef22104827406388c201cc87984b71d4a28042588e9b1cc614fc00381b91ad204dc0318e9528de47c43bc90a720d20b3c9db84f3279e264435386b51d2608a487a82b706fa0f242c3871d045e0d7a167ce63096e3a942588e9b0372280403981371d2a47c43bc9069214644ac191831d1d323a4c04990f506fe3a242d68ea32582398c06584b11d36010403c877f0f9e035c25b8ea5140201cc00381b91ad214ec2998ea71d3e04dc74a80632c4e3a440bc83231d320986746862f035b10d41104179837212dc7528a0100e614ec75381371d2a14cc74f80cb09623a6c02080790efe1f3c3bc80d7276e3a349e7862f0d4e1ad41108e93086610d48258e9880c711840398137096212dc29f829f00c60c8401b93b7046e08d4b06871c826f045c7e240c79cc6031c65080cb01ae01c4098d1e91d21031e01681b9018e0c5c885402d800e00b400e802f013a280474f8ea50a623a7433c84b7144d031e7468e631d2a031c29381b901ea04c4748874b0826398c06396ac82634b9465040c786420c8c74892e51d31001e6b48033000e3a7409b8e8b026604d406385270a7214dc2988ea71d463a7c2ed958309f1031e06381791d4606b475382cf04c204c474483d502363a340fa8838835b001c74e81ad1d2219c40bc8ea3018e09840988e8907aa497490240c7835a3a440038e9d02623a241ea843f018e1a0475386712c8e3a6418a831b1d2a3a4c7f2908b1d421f8441f92cd2b823a7c7e08e9a818f03cc0d68e9102f23a8c0038e9d02623a2408d80c705ca44ac7508e950f220c5c18881751d4e3a4c3d7867108c51a060d68e9102623a241ea811b06460c7474c8e9304020dfc880443f835a3a440bc8ea3026e3a2c0988e8907aa046c2ed8e9f012a10fc3408ea706463a6410090e88d0310fc09b8e8b02f23a8c2ed8e9f0b8606b474880071d3a04c474483d50ce2591c9688e990d5a0c6c749443f81e605e475181311d12046c06382e522563a8474a8791062e0c440ba8ea71d261ea4421843e851b428475241ad851a0c64749809307aa0c4c74a912b02623a2418f8e99040206b221fc1371d16001c74e85c30bb6227c74f428d82f23a8c09b8e8b026a04cc0988e8907aa046c0188d6904c20a347538681059e09c41be907704023282146c28d087e398c0038e9d27ee190a21fc0072d363a72146c1791d4609840988e89004e00ac0dc8ea10a823a3407a81f5022a1b247314261804e00ac0dc80f705ca03d42a08ea082f30a34748817922565ac20bcc1371d1617fc130817906fa00c41468e91063e09c46b4813502661a041cd8e93012619940988e890406001c74e806707aa295a1cdd3af24d105e61468e9104c20c7c0988e89040604dc745813502660f5408d8d6902f241dc04980951d263a7c1ee937f0d6e1c720bcc0071d3a44aca8681791d2a10fc7534261851a3a440038e9d004e00ac0dc8261073603dc172912b1d423a547e283131d4e05e421fc66904fe3a921cdce99087e001c74e811b02623a2413095470f6220fc3d5828d1d22080c09b8e8b0266019c1ea803120ee59d40088e93093a0c64332839b04e110fe13080071d3a046c0988e892a8e1ec441f828d1d22080c1ea827b1d2a1254895801120ed09861468e9102623a2410180071d3a0f541be93f71d2a3a5c895828104ea398c747803f00f21e0c13090c7107e19948da428d9d1a10fc74a80071d3a0a34753867102623a241ea8e970f3604043b5479b84064812146c43f1d2a0c5c14682cf826e3a2c01980310126025474982cf1d3d0a3621f8e95062e5434146476b8526398a305c6b52bc9136e3389204887f44ac0988e890406001c74e81371d160f540198031240a19c4753828d012602547498e9f063a0b3e2a486b505a606ec27c428d82623a241ea8203035b046c41c4137826e0b3c75381311d1202440038e9d07aa009c01581b9062e54340d680f5022e3a84295908e835b0b3c75381311d1207ec04880071d3a019c1ea85270a921e6c74f883f2aa104de1678ea702623a240fd8091000e3a7403383d51d2a44ac26d879b107e04dc2a495511d3d04de74a912b02623a240fd83d50122019c26d879b10ee1e4c84a81371d220a3474b837f1d320df40d682cf1d4e1d2c751876b1d2604dc748822902623a241678ea703f60f5401981b91ad21d1c30586090b86171474f84f909e61a9c15b83c9086210fc74687430c62143c750476b82623a241678ea71d2a0a3409b8e9106fe3a643a58ea3225607ec1ea809100ce136c3cd88770066182c2e185c51d3e1ad427c44db82623a2409b8e91051a0dfc74c82cf1d4e001c74e85372d1d0a3674a81ad026e3a440038e9d02623a2426d8e99051a442473188911d190a3674a912b0519136e0d6912b026e3a4414680071d3a04c47448027005606e4293852b01ea3a8408a8e6325ca3a320d6d12b059e3a9c09b8e9102623a240fd80071d3a0f5408d803301e60c8c18e8e991d260dfc1e584db051a06b429885c31d3e1bbc27c42cf826e) (ReplayFast.packedGroup 6 0xc7c74c82fb01d201c489580531cc613e4747822b2c363a740c88ea309521aaa0c8c0531cc6019400382052d7a21f401c8847032113e60498065007e0b5c11380790ef21e0485387f524de42d43ea832d080e1b6443e44ad859e0c6474983211d4e0abc89580531cc6577475286f92c4e3a3c8e487d50d4e1ab43f88e9f214650148f88e9a84bf08ac15780531cc60b3c18c8e9306423a9c07980e900e2001c74f86ad04be47c474d8061006e116422f8e9d0d8219a41358cc0859f01c40dc84ad1d4241fc74f84f9059e3a7227cc4ad1d4201c40dc853f01ea00bc5008ea50cfa12dc8db42cf895a3a8403881b9059e3a8c2a0955501ea3a4c50082991d4e1ab450082991d4e3a942a082af00a6398c27c91d2859f14c404a84ad1d4201c4157912b00a6398c3b78ea505323a9c18182cf218e00fc8e942cf80a6398c1028e99059e5a0a3b7c531055e44ac0298e630372280407a85431d4e19a4181905b07ab0f5474b44ad80e20abc19280531cc606e4aee8ea5140203d425687911d3a2214753876f0a9e15241388ea31d3e0df441c96731d52554c002883f0f065992256cea50fc612b474e47e38cca014c73182af0e062214753854f0a923a8c74f90df2122212c4578e8c8fab0bf4b2e43d5a63a080c74442af855e3a52174c4bd2b4d0abe15783d485cb1f543c042af94920abc50081b90cd619b47538e9d062e44a2157c0531cc60abc03880732bd23a4474e8e97050e3a3c112803f00f21de441a906904ba036424d42af94920abc753805303720b9483d8e932152422c834877900a64642172c30d1402014c73181b901e6149c17287651d3a22542a585451d423a8c74f86f72c6a20740ff820504523a2c74c8e9307ba4acc1128e8e85cb014c85442af9402014c73181b9026e0c5c75080f505ca149c2a685490a9e3a7474f8ea321be025441e909120a223dc01f8e8f04e63a44960908b1d323a4c37692b305d20f741ec8ff284b35a047444191806e11642308e9b260a3a7a029d6632c8a576475281911d4e280403680531d4204540dc82590a7e03d47478e832bb23a9437c82fb22563a34335822504ba3f9c3ed82d70fe23a4c456831b1d310646aec8ea5140201b40298ea1022a06e412c853f01ea44ac1928e8d000e0c8418e83231d223a4c74c84352c8a3a3c14e87e30fca0abc1be837f1d1206440c5425980a63a8408a95d91d4a2804746806d03723a7412c89df1d4e150c07a8321063a0c8c7488e931d32422c3ed87f1267a545a4efd6451d1e5a6487c4259822a57647528a0100da06e433686691d223a9c19090ac80a73a0caec8ea50e063a340298e8913be096474e89fb0fee2144457968093f73a3400388ad1d323a5c0c890aa84b30bfc295866d2cbe212c84887db22d9014e17f912b2bb23a9474681f500a63a7429595ea80a7277c4fd8e8d03ea0bfc03495d91d4a1c0c8958a0100da435c7518259010e12d451d852f0a523a9c74f918100a63a64ada884e94770bfc0348fca93f73a340fa82ff00d244acaec8ea501a25304b2f49df8c663a324e6c52b22610a3674e8e912cda3a9cb26888505191dbe75385491d3e153c7518455012a01ac172852704663a4c17e963b0edd227e84884948f233a54381912b0a9a15147538e9f0f2208ac1198e8f25323a4a3c8c5451d3e152c751854d1d4e44ac003827110721e44b594839840608149b8479180ca025418185272726431c953803908b203b2355d3f70a9601c403281b91ad23a542d695231d1241943bc90a30f4e20e43558e8b01321e4407a483985ca0c7c18c83211d323a4c7538201012640da3f4d1cf1d451e463c88e951d2e1e6e13a8e8f0f021fd43bc90a70f363a6441c8e8907261fa244cc1f71d1920e63bc90a70f363a6413a8e8f0f021fd43d382010fd20df40bd47e99f463a4c99e8e8c8f37038c13a8e8f01ee06e41c782711f46088c8878e928f23402401f80f700f11b9e89586e68ed71164895965f0ab63a9437d95451d4d1b2674d80410aa201d44e68a3b1d3e1a6c26792488d371e0c428809d0a8a49248d48fe11d191a06744820121d513e601f830322564d6c03c8e910ef201c485381b9060649bc9ad8e932aaa3a42231d33b012a3a7a21fc6790d490a6674b8ea52d6a3a941ea8e951d2e3a3489581b900d20bfc14c828f1cc63a3c11291ad21960df43bc8781214e41a43fa825d087e5b6c3328e990e96443c7518e93056e34da21fc323063a3a647808e9288271164aa243d5a5aa3a92167d0a707aa0b3c74943d58a6a5a841198095000e0c9489583d504f23e8c1cb91df1d1221f40fd8e8b256e499cac282f887ab20d4332867d0fd23a72167c6ad2d4249bc8e9425f837201c4aaa8e930ef2210450080f521e20c8474a8ea70df214d49114063896e3a9450084b11d36398c032807303723a4487980631d3e097c75381371d2a47c43bc82cf1d323a34895806503ee0adcb4090ea859f06e425b8ea5140201cc09b8e9522563a34b4782b783f24b0a12fc0631d3e02540398e9121e6398c2588e9b008212dc7528a010a7e06e429a825f01ea225407b82a300f201ec74690a303ee07e40fa81f31d323a8c7448e8b072227ea12fcea51d2219ac29a80951cc601040dc80e31d863a6415b8e9306223a54151912b23e201ec3bc820120d23a2412f837d1dbd)))) (q (q (ReplayFast.packedGroup 6 0x322212cc053005a15449fb811882f308ac93b407b802e3a2474c8201005a03dc02991e91cc5005e0bc82591d22097400b830b084e3a6200bc2591d2201ec834817906fa43d4749802d002e097412f8e8d01ee014c7318065235a096c747800f050e21f49a781f32829097e016968d002d097612c8e9100f641a40bc837d21ea3a4c436802d002e3a3408b8ea101ee014c73192b31d1e46b4996968d01aa0c3474c8ea70e963a8c318860884b3596c0bcc017149201ec436802d002e3a3408b8ea102f25a1c74e419183f24aea0bcc07b106a00b400b8e8d022e3a8407b80531cc6001c29592c92aa6126c7538e9f0cca4cec7498305269207e476f87e8802f005c03dc7790321005e00b8e9d0b5a3a8c0298e631d2a00b407b86e7109601ec750852d0c5a15542ad876b2cbe4a9c37d8e9b1d4a3a7c7538cad0cf21a6a03dc86d002e3a742d68ea31d2a01ec74882ff00a6398c01680f701c6019474681f90c5e0adc74f86090c0a14ec0bc85c31d4e49243748fee802f3a5403d8e9105fe06443bc883520d20a3412e8017093106460298e63005a03dc866407b800e06e403d965b031501ee74a802d01c6014c7318d69030a01ec74e85ab0b5a3fdc75182712522199433e8ea71d4a14ec18196850df258c203dc02d01ee014c73196831d2a00b407b80531cc620d474b82750232554c7478e9f21961e6c332849b268214e474d8ea7280a19ec35a8e92805b0abc895825f1d3a00b4174807b0a960f54751407b84be3a7403980531cc60abc0c88e91225606e412c8e9925063a4c03d866504d501ee12c8e9905d201ec750802d04be3a7403980531cc60abc89581b908c63a240fd82031d163a8c04c91811d4e3b0c8668ea523521b22231c07b1d4200b412f8e9d055e44ac0298e630b5a3a8c31692850dce3a7c42585550ed64a9a12cc2e904be3a74100820504b10ba603d8ea1005a097c74e8073055e064474882ff00a6398c89580070372118c74982e91d36010465690c70ef20254007906910da3a7c12d854506fa4a0c74c837f1d125a240c542e988c63a4c04d807b1d4200b412f8e9d00e60abc0c88e9105fe014c731912b00ca06e41749093012a3a7c2a2928301ea3a6418e8ea7111e097c74e80951d3e15140c88e91235228d43358ea488c700b415781911d220bfc0298e6322560194049909305d3014c73186e7055d01ee016825f1d3a01cc15781911d220bfc0298e63225601940dc853f00f60a6450080f5063a3a4c04982e921264b1c851866523e23f1c74d42e980f6097c74e80730a7e06e414c8a0101ea0c8c231407b84be3a7403d963d0b5a46e203dc2af03223a4417f912b05d23a7c04a80531cc600b4753825f1d3a14fc03d446391323a62174cea7005a097c74e82af03223a4417f80531cc644ac1748e9908c6492425b8ea50d021d7c2d682051d45118e12f8e9d0cca12a475382e91d32097c74e802d055e44ac0c88e9105fe591c744853f00a6398ca89887321c90ba612f8e9d0a7e00b403980531cc60abc0c88e9103724a0c7618e931d4a12dc924866505d2422c74d9069008209863bc91ee805b097c74e8073055e064474882ff00a6398c89581b90a4e09843408e9925063a4c2318ea1005a12b47538fc70a6a3a6c74f8041249201e425b87791d4a41a4335908a88c7118c75182af03223a4417f912b00a6398c13086811d32097c74e80730a5e14a47538e9f013a4602256c1b904be3a74039802d1d4e14d474f907f0a4e0abc0c88e9105fe44ac0298e6304c21a0474c92831f9d00b62318ea3055e064474882ff2256014c73182610d023a6412f8e9d00e600b48c04463855e064474882ff2256014c73182610d023a6412f8e9d00e606e4296853b0a663a847538e9f064641fa130c0d704be3a740298e63055e44ac2d68ea30a5a14ec7508ea7005a42ec3738e990f9a098212fc46301ae097a231c1911d220a3415782ff00a6398c8958764859f14f4174428d8ce20b3a12fc28d00de118c298825f1d3d118e15781911d220bfc895920509b60b3e33682991d4d097e12f8ea1037241fc15781911d220bfc0298e6322564d6c7538299063a19b4749908b0fc241a441f8779093200248f7428d855e064474882ff00a6398c8958e89051a19941678ea70eca14dc7518ca106fe57b43ee90691fb61de44e4800523dd0b3e0298e63055e064474882ff22564d6a146c2af03223a4417f912b051a3a9c29c84da851b0abc0c88e9105fe014c731912b053219b482d8e9f26763a4c135d08b20d25a0a12fc493055e064474882ff00a6398c89581b92c9a0a342958ea70eca199412f8e9301360c7407a806f1d120b3c231826a859f08042568e9884bf064474880531cc60abcb268ea709260a3412f8e9906460b3c2568e89234a026474581ff2d1d12b6101968e859f064474880930a56014c73182af05fe44ac135c0650f29097e0c88e910452024c29580531cc60abc17f912b00ca1e5429580531cc60abc0c88e9105fe097c12d87e120d21de48f78009237d097e1008e89055e064474882ff22560df4acd4191855e0c940298e63059e0c8475384ad1d4206443218e9c832357740c882cf06423a9c157831f1d320c6474982fb2256014c7318ea509f209ac747924904bd064616783211d4e0abc2568ea10df614bc18c8e930126) (q (ReplayFast.packedGroup 6 0x1b343eb4b1b96321b2c58d4abb8c461bb49d746218c4206c2558c64b0c9e0b4a557c4e92c42163c0b4805f00ae24fa52bc5b3024a521a524c2c9047928ee7b783cb1ee9288618f8270943f069cadc43a3883a0e8a4fdd023070905560aa923893bf1004adc46438802190a4c5c98b0b72277c3658b8893bf1a8cade49c98c3e26fe2c3922a93171b2c5ba48db90a6522444d489d808e11c4ad280a49133096438b9594911f5184655488586821132420c52b2a1d20f60fa821c9073186440ec6f10e99205e03994b0805b14d40164815813e0b6446d47e9804200c40b447e5806a12323f1c3712525032e2dd885910ba20d43e6849501ae032c10e47df8a6e18bc24a813b0b751f7689987508fab55348528f628f37454482a91428f2b047c3cf47918a664a523bec1eb00ae07a23b7d1e52aa51dae132903e8ecb04ac9da475fac3e262a373c127037d1b7e02b80bc8db31afc17b8549142d1b2604486a105490b4601a82cb05a20c7498d46ab87ba176234dc2c107de0bda129c15f04a51a361fc94ad06f11a2624293088d030fcc91e467b869a0e9c0ac83768cf30d341d3922e895b15fc91b96070b3a056c0a584ab2649111622284ad1a21190e15383cc888b111485c44ad8d9612b231dc4a90c0b09b4346451d869a0e9c81f44db87f209348d54445895a136c28e8d1487470fcc1a6956d074642c4222425384a604c22d5c41d234514764c685f30d861b3466b44f9a5be0f8226dc7250e4e1ba437786ed1442347c60f8d13143e18543ac91a3085e03d426d86cd19aa17cc31d44db8e4a15a43668cd4895b264c68b44638c52526a208c0330046059a207c53d0a2213da029c0531dba3b3416b8ed887ab33643688d1a861b1b3467142e98416409a157cab1156616e455d42998ec226fa146c651288105e6038817884d711fc974425f8246430212ec2c10d7d096e01b86530592096627486be83731ce428e852301bf044405d40c7824e558a060c1cf20f1018e1fb844880a7014c7c382dd1ed1014e17082d91ecd00e608491a6805b114c9454017a6664ab46628cc8801f1444060400780c63a449fb800706fa018c74880531cc6003c06c802d01ee3a5408c830305fa00e47538e931d3a0a647d192a50d22199474f8f4f1d8a5922003c0631d22005c74480531cc6003c01680f7000e06e406f8e9505fa0c047498e99046643340638779223e3a2a06fc0631d22003c00b8e89005a037c74993172221037e06f8e9900c63a4400b8e8900a6398c01680f7000e06e411980c71d16458c86440df805a045c75080631d22005c74480531cc6003c06c80d501ee458c03c87792386464a063c3dd256e499c81385ef155d018e74b800f06163a641868ea7005a037c8798ea105fe3a540298e631d1a03dc0318e8f21961e0c42882951d4a1d2c3448ea280c7003c17f82871d2900e600783011d320bf474983031d4e0bfc74896571f59003e007805304ba00b408c80c71d3e3a3412d8e9d002e3a2473180391d2209643bc87a720d2018c92486652cfa224a063c0171d12014c29a8533018d096674680391d22005c74480531cc609740168119001e096c74e80f700f209640028e9b1f8e1994a299512807340240298e6304ba3a5412f802d01ee038c0dc90cb0ef21e0485387f504d63a4c99e80391d3109ae3c087f50ef2210412e8e9504be003c12d8e9d005a03dc7d18fad0cca19f47538ea50df20cbc16a88790d4e1b7a12ec00f01ae005c744802d01ee038c0298e630372045c40b8ea11d4e14b412e8ea31d221d2cb66425f801e0df412f8e9101ae005c744802d01ee014c3ef8e6284bf0df406b80171d1200b407b80531cc6589c74796932195097612d8e9d00a6398c296852f1d463a9c34286aa84b7005c74480530a5614e429b8ea1018f3a9c0638ea282630d3cabf4039844e443a007c00f02623a4401c802d000e06e4049809501223a4c74f8e8b04660f7495b9267204e17545574131805a03dc0988e9504b610cc3be802d01ee014c731807904be000c12e425b801e005c744825b24ba097212fc017237109760988e95002e3a2402992dd1cc5096e00b8e89005a03dc0298e63012602440668e931d164c0c3ef4131801e005c744802d01ee014c7318e8d03ea1f7c74b837d088200e404980912ca900e600b8e89005a3a340fa80f700a6398c032889c801f005c744802d01ee014c7318e99040204c4b58802d01ee014c7318065002e3a2474c8201001e424c3ed87ab00723a441bf807b8562004c4e4403980f6005c7448e990402014c7318065005a03dc007887d0ef2096474d825b007200fc747822b005a038c06f80dd00a6398c00382710cca00dca6184591d3e416c74e425b802e3a2474c820100a6398c032802d01ee003c837425980a6398c020825a801f3a6400b8e890006003c12c8e8f04b61de483482b12c4e3a4212dc02d01ee014c03c8e6284b33a6474680531cc602447458003002e3a24100802d01ee001c0dc843523aa432c0e38779037a20541e4841080f73a6403d82591d2105d60ba90592195096612c800d00060df400b8e89040200b407b80531cc64b6c03c425986fa005c7448201005a03dc0298e6300ca21f484987c90f56096400b8e89040200b407b80531cc6019400381b91d42045c7468e9520d610d42078e8b2cf2) (ReplayFast.packedGroup 6 0x10e421e8401080e10143a885ff0b9618d427f852902161c0486e47f38fe63bb237ec40d07f20ff457785b915d22bb48bd86fc81030fe41fa8bb080930e1420683f901021cac0248bc08fe7070c09a80330fe526d680481c1041248ba024c9b507f202041c28049150d26d61fc840d01020124545872b26e5236e3658af28093428402448a997b616e45ea481f8d962e7a024c08100920fe41c28b99081a16e45cd47f3a01207049cf80f10416526c104904f095d1dd6a5480370ca64daa37ecaf10da22baa354cc850d96321a040c6a9027201243a09237027e02042becc150d963062040c6a9027215f43a09237027e5804040897c8d530ff43a081390afa48dc02486a90dfa580457e46fd8d5210341fe81390afa01242dc960115fd1aa620683fd0e8204e491b8a690b724e32321c73b0dd21d3c321962c8afb1d0409c857d246e1034024872b180606141d681968b2b54bc21c457d82721cac2068741246e2a92024c40d07fa0fe41f780490afa16e4586813f175115f63a083ef07fa012409c857d246e2c2a2bec74107de0fe41fe8049027215f491b8a628afb1d041fa83ef07f20ff4024857d0e4e04e4206923718aa086462185950e5a1aa40c193808d530df41f783f50e761aa42ff87dc8d531d041fa83ef07f20ff4024857d0d5218d443f8827172a10f2354c3fd07f20fbc37e90748b2b012420683ef0e760fd41fc83fd0e8215f462a821906fa22a4455887b104e407421e84012c261f742ff86350e0241d22bec139160a2e8409f92371879012620683fd07f20fd40248b170afa012409c874107ea48dc3658c848afb10341fa83fd009204e41fc8741246e2c5c64343858e822d52024c40306961c9c09c840d07fa0fe43a082d5246e42344068fa52b72012421c892b1046207c74d88070f520e1484a830504520acc36186a90eda165481b857d034e33d22bec3fd166901261a587270806423440695b91d6e047c7d287fb0e560724530857d070e1dd440388ab10461cb421b81070dfe0bf419787f10fe61e843e7821d0b722bb40a1804927bd15f60e4811f01261fec09c806702e654544da81950f52414c3e9808922862f049ef8049044e091c3b381430cb215f446d508d88060d2c39388051042228c1c28387087210dc3969515020e0bfc3d787f50dfe0cba501c54909e51eb639384030696280c1b390390ff21fec401909d10425084adc8439086e0bfc75b8123020e05dc3d687af0d2e42325cac6ff20e92c4e5d78b95162543d60d38cf7027e2f82639d1e105e51b1e63986c718a143ce019802302dd43ae62886d118d943a636586cd18994326a52936b02ce4324a5450e58da2320286dc6cd192d11162229038a1af301c8fb50c988b2581a83cc1a7027e41e263cd44d18f14316a268c38a183069ca1e8fe2a15342a43e64bf99f9252e42d94b95827e316a57bcb9515ee04fc5fc50b18492093c01b50ad820e0cb4aeb8220a1531eac74d4a6394c62a02852c57f24a510363a0873b08192a465628a73027e2a42850c1392c0129fe7fe8a7ea11f3fdca114a7f94fe3f8c5df508b81f6029a82dc10125e9400620195b89033080440c4c358e821cec30f8f9b0ea230d482d4f2da3fa40040de4f118d962f42738cf311e3e3cb478888911ce10e361c685b2a0fb2f8c57882191771413e39f93ed0741412e36586c3209530d62c387410e7e1cec30f8dc51f361d44827842d0bbe15248ed86b1186a16da83ccfff03a1298e531813f153541d662c8b11027e2eb2837d38f0f8140be2c3861f205d419662b952d161d30d633f86f495b730bc3628c3495a32b4456986c515b5416e10487dc95a31b2c3618ad0a0ab2ad43658ab886171cc4afe85b2860f0c2c1838f6ea0a334cc9bc8b50a05f40bc928504f8b0e187c7cd87510e3a08248fe50378c3e40da825cd271a7a16e468050378b0e1d041fe83ef0e7e49448ed8fd32aee1c72817d1db0b61408e62b8c610b7231ba3d6d5b9079a3a6c3d6908aa017189c94f50098266070a7f9c14b02b600da74ec1f31d393fc60f9955e9fcf01043ea42b186160ac2720c109266136f63508dbc89cb13947204fe587de576a7f0c0932c113f3e29791049f9728dca6e4fc58a62446260fc117183d32863b08ca09f5b15ac31e4f87878a4d3231bc6852d3d146631b85189ed3045c8ca4e478bee51ca684c3b91c8d039e0738d0899db06346764f678752588a59fc64b2c1d2b2e59f8aca9e1714f49254f038392553a038c0712aa920e63ac88389e03023cad94efb8afe57e20e2c20703892dde0888b769dbf17c42d24edd80da542a766c11d22b53b0e1f894d49d5314bca314ea78e4a4c32752c5f529a523de08188f6919317cc4644ea386ae4fea750c4b122993a7e02e902e9d3b03ec7814e9b83f6574a03dc7ab0fb601ea74cc2d92ba93a5e02d845b0a2a122a74ac53d2b4d3a4e02a84bf1f8656a428b848b090e11749104e9180de02641038faa9d1f08249414e8d8bb63f5a745c31d0d6a483a744c15d246d3a0e2fb92249cc70efca064d6987524c4a69bc5ed1fbd345611695e49a27056c24185a0847b09bc11e4cd7878a4d8a14cc7610bea0fdc92f829899ab17cc88e4cc5a8060d5421393a0998317d43224ca18bea18fa644c5f32449074609f81d0983f150c2ba47d98fb21f6c3c387f125c6))) (q (ReplayFast.packedGroup 6 0x40dc1fa80490e76101463c8c8c880b01241fa8643193e0fd402484050c87190c39d873f0e820fbc1fc83fd05ca0c2c1fa86a88c870fd41fe838507de1cec321872f218a21ec3518b1490f7069c83c94fd0c5e519c3fc464387ea012416a8b67070a0ff458e81a70b220fe431a952b08021ceca15902b14fe219a1c2c3f90c860e12185c72f061621ea321c73b1fa20f143214777834e202a321c73b0e5e1a8c542430ba8b615fc8d9830b0c8656b43bb48a5834e400243dc57f246e46cc185864308221dde2598c068c8715fc460438580920fe459342e587f21cec1c282e50bfe21ec3a642e587f2012432183ef070a2ebc172903717c2069c1fa8bbf081a2f9c10c87770e7610043a7887b8dd22faa31ac8110f8a21a40e8862f20550e161fa80490c860e1464f84058d9632621c2c40d0092190c17283ef0e820e1443d857f0c6a319c4e089c3043222945ff9015272a1ffc19287c5153e075c91b809f080a1672452c64300920fbc31a887b1382270c4528a9e8c6b21ec1c2840d009240dc32182e51206086431a82e5206e10340248643070a21ec48189079ffe3d02481c9ef146634640d3890118522294b0a4901a02a4064800487b870a103402490370c860b941f7887b18ce317c62d890310422402481c57b0ff6214c1b585990cc231ba480c21907de1cec21c84010e9e31dc37486c318e921ee39d8fe30ff21ffc803909d0f8a23ec0d38d19043218d67f187fb10421ffc43d873b24c610e420087511a4617fc380863491f754ac9c184011a323c34a164385881a01241fe90370c860b941fc83ef0e821cec09c813f118608641c28b1321ea1654200874f1a1e1ba468648c3a46e33f2460c7312bfa16c2405c40310164002452c7410e7e12b2172c3fd00920b9453986438e76540a172c3fd00923e1c16fcb470d962d42040c57f0101056e22c900b095d02062ce9607087a57ea024c08105ca012481b83fd07f21d0439f82d50c8622943d688c102b60b7c8d9923722f6230c47d867514cd23ee48a86d1120d230e57d86d1160119d678e917b08f6120c0a5877513550b7e2bf890112062be433a8a6482b715fc7f187fb10421ffc43d87c50e821cfc10c901d1e82075c20082df13ca279c60292370b3a056c55342df8e7645ec16f86cb07a90b7e66987510a160b7a460c08100920b944528fe30ffe1f14321903707fa23047a088c2918301240408643114a40dc1fe85b905ca230459848c38e7616e47f187fb10421ffc43d8b2f0432407493184010ea217fc31a870119e923067f187ff0f8a1b2c59a8f4119e9229632183f50b7222a445286a8915331ec3658c7c914b020402482e5206e45ec7f187ff0f8a1fe480383fd07ea229458c8c8b18fe069c81d81d50c5e14142e548a58d964392400d1b32c0e12d4ac84675ac0e57ec33a859d08b23a8c603464381020b941a48049081a40dc1fe873b0c862cec65a8d11034e3f8c3fc87ff200e42743e283cf03aa10043a885ff0b92172c2bd850519f245ec66e46438d9602041728049081a3f8c40088ab27a634b4040804905ca3f8c3fc909d0d8a1b2c20683490c8634c243fd2e321061f5a172c3ef081a0b94411cc650d963182172c3ef05ca10342dc872b20461b2c62c46fd9f62444a21ec459180d0b961f783f505ca10f233ac57f246e581c7f984590b3910f661c917b18761b4461f42e587de0ff41728b0722f62c243688b0e880f45ec4d542e5880e0fbc10c808100920b94192843d1042208c3fd88a506ce0dac383872d0cba311c8bd84ffa1d231b2172c741246e0fbc27f8f1d0afe167410c808100921cfc172901d1042208c3df87fb114a075c1b3836b013e1c1c11f872d05e61974623847b278e3fccafd95652c0d13fe54b917b15321b4454e440787de269c8bd89b885cb10042bf87410b3a48dc1f783fd010201241fc873f02b60b940eb809f080b052c1fc83ef0e7e56b474f8ff325ae0bca172c7c11ffa22941b3836b0e0e1cb432e93c6810310341fc83ef01022ea42dc8ba7174645ec5d286d11755020620683f90102085e5f286cb17c5020681b83f90102085c5e1917b179a1b445ee4217a06e0fe4040840d1151020646086fd07f20fd4024873b080a086404085b91769020639d83f507de0fe402486fd118240dc1fe84050c5e08644ac8955042e069c3a0873f05aa15fc91b814b0b3a070c040840102b656b47f98e9f1fee101c2d995fd19da3ca47978e73257e0b9486544078e7e15fc1fa83f912b223043a0923712aa16741fe840102b60fbcad68ff325ae1cec3a8874f172e40dc0a581c3092616b42098bb9080e1c6427f8bbb2c562faa27fc7270d2a19d41bf8f16880f1c743298bf482b7056c2bf96072192116438c908f1fe502062bf87411182167491b815b07ea0fe44ac89550dfa069c39f84ff0b6611647f98ff701022e5ca54943081030fd41fc86fd034e0124adc88110f8a21a40ea85cb0102141420344ff82e6061447d8b96880b069c81d87bd0f8e1f14803909d10fe20942dc8405176a13fc2ff95fb172e277c3a844ff8b9618d427f9470880f45ec5d94405834e10e421e8401080e10143a885ff0b9618d404a84ff0a52042c380897521b9230637e840d206e0fe41fa804907de1cec54088c111862a245458a83034e08649c187bd0f8e1f14803887f104a) (q (ReplayFast.packedGroup 6 0x17b427482592396178a553c01b0b1a55c401b4a0b8bd2184438b85df0d62282a12dc01b091656540dd825a94b71c74521c01b223528f60a489fc942b1ba4a9c4a0b8c2249d24fec01b290127de21486ef0e9d27ae374874c8b1f17b4274922b0bc63eec2c781bc932b18444d044678c3e16c222ec2bd0bf602e44ca845d08ce148a4cac01b07e23b0c01b83dd29b525de23e952482eb040c0ba496d87ba07024b4c01b02be52ba4b0c45108e123a63b0844c91cb17f43a148df8bd648fa130d06904c1234e295849480e7170c0d5406d812a024478a401b80da006c46f406d8d9601b2037c163282d01b600d88e4804f07a496981e48037234c1d689eb13ee23a4469806f00da0ee44b08691032a01cc0368027003605bc23f84ca92c3234c1dc83c5132a25a409c896114861c9c39688a30ff640544b6496192ee48d452d48e991a60f1457488e9132a01bc0368aa713fa1c9c4b08a15147a1cb434c8a0a947b01bc03688a30ff6405409c819493fb055c0ca49f793fa1b2c4fb49fd947a1b444fe49f78d9a27da248c3fd092125b6365896c95d71a8426549ef8eb22322474c9ef11d22ba65218a5a95b31d643a74ac5a0b23a6a553c3b911a523a61e288d391d22a9c78e88d2957b100c21c4a9f83f20872474ca9f00de01b44f7819b11d127be95085b90c2a27ba553c06f283d2a7ea2c89ea953b0b0491683e50e2a1c643a1874724292a6e2c08fa895331c741ef95ce92bf2e1c36a8ce6928b53dc9894885877e2212341c15d076a1a0c036806f03311a0e0ae868124ae1c6c2d0859f0bee0ed480883530d061c84ab588f30e321c6c4d588078d721afc18e95ce8fcb1004989468386a2495a142c8072a3d0a060ad85b284df46ec8f042378a8a583211ac281096a015456c845904de0a1425780f304e208d411b895f0fc90a1634184b504fa0154142827700da1164246868515b215fc54b814b1fee00dca61809b012e280451182f300a633bc4a24683896a015456c84590116037407284af0d06099c4818a97891a479c2454a8980920be2513d3af086109be25a805504de022c02a84b504ca11641368a270b16301c914426f88b212d402a8ad900da037407294a9095e09bc3418a889527023c04a8eba8baf175c2a394b889f313e48134a8fad7605da4dcc63113711b962ad96430dc9126e29c849a8dcb14bc18186fb0dc92a2e7d385a2951351045a94a878d8634f224bc06b0a72125a542c5970fbd2a0e7f985a088eb165c02584749503071c9b44a7f8eb2540253cc71d0b1b163c2c64a71a22616249d3458d8b1a00da534cc37193e100c63b4a6783ea45422adc52f0df6156a532c5e90eba534228dc51b23f5298e12e85492429298638f921504ba0b0491683e1176e1d1c3a185d51f521c72519cc7d164a086465b407b86fe4204180807b0fe108a61148305056528b67368e6f03ea39aa4fdc653057e1aea0fec1fd03f607d41008f2483fb27ec0f981fd1e3127ee7898f0e93cf0fbc16082f491e70fe447944f989f20fa24f2c5492a610ac6100837f265e0ac24efc09b26a9270e04890d29383024483349b98a52042415b9122936b08241ed91fc934f040c79091f092eb25642bf87210d7e4b5ca228ff292b319443298ff292ab2fe4abc81850ca2275c35d83d9241124563909184920f435c7e9490380da0144b1248fb872e2882461cb890d962e4a460c0890d4921ee538813f151d2156297939290032e345c98693171119d67ee8e9a8c8700f47b1460981260bf484945c9822e15d2206cfc521da554a202c75b0832018a1c4c0b927850e161c28ce90daa2e221c2c6d314f10c2e36986d12b150b7e1fe82de85cb16140b3417d86b205f2024c30b07fa01241728b5100920c2c1fe82e50d962d1a172c40d009240dc1858405070a0b941f7838918ce1d043048cfd0b9204e446145c99a32069c51989011852172456646099a32069c39d8591027e53f43fc87ff200e42743e288fa871340dc18580490712347402490370616190c1c4c389034e0c2c02483ef18de1b2c63b4389870a0e242028219009240dc18583ef0e7607443e087bd0f8a3ff4803882508721004304942b20551826a7e8c5e8713101410c8049206e0c2c1f7838919ee316c0d383ef07fa40dc024830b158a101462d8609075a26d479146099016306a1c4c405009240dc18583850e82182433a8801246e45ec09c8855034e24041c48c3090ab34743688cda9003086440081a7184248dc20181392049200691b8139120230323f9cb55120d19d63a082e50b3201241858cca8c871b2c6914599875a1662304c3ef06160124625917b18de1b4462945c98afe020491b86750b3916664008080861710141c282e5206e0ff41fc83ef0e821cfc39d830b0b32172432186088e5f27ec21c46438e7640840b5873b2042513410c86430e5e04fc54b8a93034e1fca397d0211459190e10c86430eee2a6a321d079152d18261fe873b289a408453245c98e7640dca269021154d166681b840d07fa1cec1f783f905ca10141c282d50b32513465745998e761cfc3a0830b0b32513462245998e76166439786a31641166639d859920422af22ccc1a70af604fc83c94fd04261fe43ff90070f8a215490385c9243a16642998503008e422c304886d0f09101620683f5080a323c3658c90880b) (ReplayFast.packedGroup 6 0x7446238b23196a08644f68c091016067c0d39593196127b64f681d1095b12b42fb8afe895b1c842568080925f24bc5564c3d8e421d642f89225164d30ee3908aff1d0656f261cc335067a03d25e3ccbf178e07346044c358dd21d52614c7211fbd30860d783369837189c07a4c0d8bf207ba602c5430a3d2ffe5ff8c050a0213f47704c059f2614247714bff9dca3e642818f9497eb107482b8b94903b189c40e4be787ee2c825f1c5f90b3e16942c1848b00b607ba5f0d0272ba1266630c861b083e26625eed015155704e477b492f8d962aaa31ac1d10c6a27b47e583fd0da624ba31ac1d10afe07445ee947502c2053c2fc87210b3a18d423e8bc1006e2c9c96b8b0497bb074480d8aaa960b0ff45824bdb8d4a2f0e1508bc305392f5637a87549787044c04543c1a98e07a212cc0f10de9009e2fc8ea52442055ca0b86450c7e016c28b85d9004d074612c81d117860f04a064bcd8fd20de25e1c25903a22f0c7318aa4876b0ed4a064b9b86822e6a5e1c25928fe07424bac5f52601006e00d89749517006c54549df8036277a4a2c01b128929e600d8a788b1b006c2c64a8380362a0a538c01b14e1256600d89588eeb006c3ba4bc180363a7a5ddc01b21612ee600d8ff2976b006c747429980360a62256c01b09591a3600d868c8ecb006c3b24bb380364c8a5d8c01b20fd2ebe00d92769753006cab54137803604da5d3c01b1c7d02ae00d80aa974b006c71e4ba3803652da5d0c01b2c6d2e6e00d91069733006caf14b97803655d2326c01b0c990b0e00d82c2866f006c19b4b95803653da5c6c01b29fd2dae00d958096cf006c7614b538036530a597c01b29452c7600d94ac8ac3006c2b04b17803652a24ccc01b13312c5600d93b6961f006ca374b0d8036504257ec01b20f5299600d928294c3006c9544a0f8036480248bc01b2301223e00d91828f2f006c88540f5803603d21e1c01b1f5500de00d8036877b006c7d341d7884e468a0e8c79711520ef43ab871f04b20f0c48b81d1197a2c945e4813f164e0e9c31a83ef201e0b0450a8cb32802330c2bd93e31815074636583c3122e223c1de875704b232d45918bc7266a08645558a0f0f8207440eb95bd0d86067c04f83ef1976279ca018325272e3022507cffd202a516c604491787860ef412c83ed069e397448b8cbd155a407c0a481590d8a331c5218a61164d245e3658a0f0779223e58c83c3122e2c9412c83bd28f62f2409f8cbd0eae223c30a93d114ca302c659952d0af6215a48bc3bd0d961d5c38f825915fa56f491285f319450f0e1de87570e3e09644f086350e3e09643ab89e107850ef61de891710724e9436583bd90720ef2583c34f0772496241ccb1915fd1f9652192148c6b1b4458743a78d8a1b2c6634259874e2bfc2f682590c6a495458383a704b22bfc31a85ed24aa56f231ac635074e2bfc2f682590eae1c7c61a87428c6b2bfc12c87570e3e3ef458382590eae1c7c57f8fbd2b79096612c89170c6a1f941d38cab10724e924a9c437054e0c9449d48398bda26523f2c63515fa329231ac6cb04b10f3e00d88392bc5096665f8ca9161a0e9c1e18cbd0eb218442f686c32b7a32ec2748a0b2456178c12c8fbf23963e2a1e1cafd19450ef69c38cb4876f0b4caf2831b0e9d0e9e3cb83bd074e0edc4a98aac876f56f41de83a70eae1c7c57f83f51f7a335458a83b70d9632c45e38b23196a0d240d3863515560f3c1e187e4876f0e9c1de83b721852c563658c46877b1e5c1d38aff162a0ef458b4b07963a32f21decb070eae1c7c7de83bd165e31f45e48b25027e069c4808aad0762302a597c71f0eae0ef47de86cb18f64cd45e38b23034e24046048aab07630ec48614b17962e2c9e3658b1d8da62db258bd5bd19790ef650786cb077a2ab2507caab077b0ef486143a78f2e0e9c57f8b17141e2c7458c869927492c7665e8b1d2b792c8620e8d68963b1d6c1fa833b24362aaa58bcb17122e2bfc58b86cb274a2c662f9898c962f0e9c57f8c47197e32f4ade83f5162e2f1c1a48b191812107498983ab15552c665e38727207204e477b9334962f1c8c66a8b0d8b7232d21d3c3a70f2d2c1605c82f6874f0e9c5828b0d0d8a331a586c3a716131b2c582ccbd0d8632ea1d3caff074e2c1457f83a7161a1b2c6648c7d1612005c37490b927492c263658cc90da62db42bd8b0918162c5c66192610dd258b427182bb09b62f241a493a5003627c44c992752072186c09f899916492c5e36586d316da15ec58b8bc90e460fe466a93a4962f0d247534b0996321c9c661872d0dd258b445182a727150e9e63d83a719721ba458b43cd84da2cfa1d3ccb1188e2c746048cbd197e199495586a5162e32fc39295bd074e4e1c58443a7988e32c42008747085e0f345e38ef5164607040d38f45074e2aaa1e6c349079a1cb258eccbd197e0d2c39384030d9e2dac1e6872d162e1ba400b43cd914622ac4068827079e0f3421b81a7054e0c9449d8b2296331c94324834b23f12c5e9c390b919692c565868c469627394c7e49260961f1b2c6524b0d8d963122585c3bb21852c268d18cb4960f32c4582c6cb19652bfe57e8ca50d96328a57ec6cd0da232f257dc6cb16492a761f78a9c95f30b049f9825c95e3532c087834295df2bbc1ee959495df13a43a586bc95db48ac9ac871715d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x501a550c2f105f23e8cacb4a6d94da4f145504e6381f2398a661c71b198528f61a78a3c97971d645e54bf588322fd22adc10b0ab539ee07c8e9888d31c5c2344d2d821234b2693c1091a4d210608088408ec31d84660496d841225b257cc3ef15f113962f684e498771d6461d4a9381222a4a723c5831c8d39e61ee94088fb30bfc3ec46d98db21aea739c52926a139be019913c955f17b45574e6b8a725a2a42ac30310a92e9e04b8ba69cc7011c8d0486f83fe21ba71fc0410edd38f601f91d4902b0c9440a4dbb8b0e1d7a6b4c1072ced00e60fc803889bb041cac4446988d21372698c10321a134b629591789a4f07e4b054019812a00625d2d4132ad12dae73c8ba48587504c1614adb95b61b2c5b54d1980be45fa686c0b326e9342e05b805f2785336e38c8cdb163933f617c8cfd05ed33fe582849119fb0cd41694cf98d420742663c71b06da331a67bc05f091d33be479925902ca1c6c4bb8b1c961f12a42bf948686ef1c6c2c28583161e0dda673c627107133961fd94a699b712ac3474cc984a2017c1bd4cc79c8e330e1a8863b0d122c7265fc42b0852298265ec42b299e1d424fec3b9163a27f265dd1890c4e2e5265cc5f529c2049cae84cb598e21a546364c2d80ea0a825b5c6c3185912069fe8481197216e452749fd96d600c44fe48398eb620e2659c2ed24c9326e64b8695193528f61dc83ed147a5322340c25102b21a025a4c6150c792d065a48697168131d663a8cb5135617cc98048c98ec2232263ac1d1080e31d46594cb99a521a546964cb383a2101c6594b4996921a545a24a7f803630bc34a8c328ac7309c2dc8c18879f158c2b58b95079e186c53f83c291d30fd419d88e898eb1a643618c74996b32d44d58cb7a2f6074265ac1d113561594538c72b209632ca240c4a914021a44a34943308f2120401b817f14e132ce5b686c51963342c2dc8d30995f468c90f90b899532f945ecc5b917b12db65b68d28994b0674092819a99470d1c5fe4c91841a1d42647c6290e99323639387251855322e85793df17f532167d182f098fb0084124951c98f703d48d286290b611886310861f0fb931d668085b91a4d30969e794050995305e61285b9182d05c64da820902e20dd2633cc7504a2092c63341558772055263cc71b06a6521a63ac3fb237a0dec0af8b1c98cf0fec4b48b1d06e93196108820d0b691b9608586e498c3017401b4bcd86a22f32231c08914021a442bf84a91c86344ca34943308c51b261df86c8987f30fc1784c5f977248da62dc16b000d315630c80f498a7016402e81ee98970a941c7829e9287187c2f589429893162ca774c478c3e4772622c58d0bbd25ce4b98ac2988734b42dc8d06884b038c0798572873f02241d682a483030604212839e987f4f6c17a4c3d9ff6526261dc42f0c361d42605cac70b722afa597c47b165d16de2bf85b68efb1df405f95d08c43161c310423b84761af25e3c7170bbd2ece39085810e392e8e24184cf00a21682216c42d01e91bce02b82f88847108c21280f4873b0e641ce8423234918ee0b28ba28b3b17dc31d859f0b3a11f45dc463b8bee160c1de8bb9090a1692253d5f10b3d020e10880f480371cac00d8083002e1a5434c948b15ad118e23d8036810707443488dbb0e2e09b425493470c7636f450094f1094e1bcc2318bb301ea020c9e684cb022e2f1a604c579266d2f8e4a5854f26950e5e3698ae480371cac500801b072e005c8d18615085e10b41e1863c872f074400d86910952468c30a93a30b6a0e5c3454bc780c20a7a5d1c151006d2e061de8bb9266d2c9e3ac8bcb078619124cac5e913291bc630d83c28157153c05543ab883a0eaa302c14f1515105e20b83a927d1006e302801b1a521a5c692401b8e56181400b801b0de21b0c67246f1880e2db2302c1d1003618141d68ad08c0b51b41368a010d22129c3028a4d05422e1419a833d177603d421794968c0b129ca36826d0106021c58b8399073a10b48d244a7894e1bc4302467b84a219ea00dc72b0d22006c1e680168b331b3c5ba430d9a521b3c5c0401b964e006c3958691079a45ec186401b964e1c845008691079a45ec569801b0b02490c9268d1312b211ec5d1401b95a61664b0396011f92166c00d4b6d8b72340a593cb270e561a44681869719fe09b459f904a964f1a4459385b91a521a5c1e68d24964f1cac8258b258b7234a2591c3ef2a352c262c48bb295ff049c0b44afb877a25da556c1392be523a61df88e894670ff450dc0b90bf607aa4f6cbe3017230324b2c76100c524be09f90388533134c14c8ca08dd71bac50d854508950e9e4b285cc83a30e9c0e844ad877e39ea1d5c3ab26250e9e1d38b2707ea12b2454d4570e9d07460e88cbc907322144a241d1874e07443908aff2b7a18d62fb8fde895b0e9c3ad81d1122a2bfa1d3c8a9125e261441c89ed179218d45928cc9197a12b40e88a33002e1b4c5b68a15074d28ce3698b6d07de30f465b83a705822854a008cc318161c9451981cc93db1b2c41c8cbf13da12b40e88b092b7a30ec16083ef142a1d64a008017197232d45e38725146708fc5608325262927b631a86cb164520e649784ad202e0742256c8a913da18d4497883903a22bec3658c49146612b465989f18bd640ba256c9f103a2069c40584ad181527b631a892f1072) (ReplayFast.packedGroup 6 0x500c9a794eb024e05e45d284650cf1052653d806f119a052428e818504ee066a33cc27704f2132c0e841498cf60d343919233029219e428e818504ca3ecc3af8d09013a1d2c7e986be8ebf290c01b89d70b190b6e16d8bb280df282c037830c88cf30bc34b8c2a861b0d4c18685b916ea0dde3678d0286a71b2c1a986d30b722de2168c2d10d961b4c5b04375a00222647d242d196be1b3c63641e98e4a1c9c60b41638c3e40bc233873919221f720aecc9b0d321a5c649406f82aa069451e88cd0ebe05741fd85f902c633940378a3706ea33240f4415d82aa06944af815d0dd2288c78a931b198505764af85f7119a0b440ae826b11a20ddc2cf42d192be055439588cd22f6005c3528f5914da0b445b14ae998d232d23afc155034a28f44af84e9248616042f581630ebd2336466895e82a315fc391836d02a2059452d48cd95d205541d281a5077217dc391917b0afe479c46684a706da054452d4ae9992e282e58c895e8c2318445058ae91f15325e1dc8c0b077213aa633c6e9217128f653d8723069e39741468a3c85a30b4410c835296cb0a3c13a8b3e96c72d8c3678c6696c72d943658b6298e7192ca174899854e067c44c4bb394862eca1f3c3e7171a1b9a633c6d3192d247e48f8d4097171b2c369869517152f0e1498c72971b0f8410483e697070fe417c4b7197121b3c69f4a739fde46ea1f9c3f314e50e5e18683538da61b2c5c142d18d960e5a0f4c36f049a0d4c0f782d103d202fc070902687471a045e183a31e312d0e1268cfe95471c6c5a14a4fa04e07aa4a2c1150ae5242e04e846118cd117e01a803308be11e42c6824d1d4e307c24848e59bba0bc2442d1e11d3120e65278d0e8d07094495e4681854a3a3c150458d8d7e346435c44eb8d9625ca26fc69315b9127e5b8846b8d9a1b2c67443f3959a086455143b5a0aa1b343688ad287671b443658c108747038c13842d1869e2c741688f5c86f703bc07083428373531c89783e282ab1d6c1d183b312162e340e8837b02aa0dec1da868107e6242c4fe81d10eb6221434183b308d6093424f894501e606e224fc683076a1d6c1f988850d0227f401a83b30e4623942c683f3262625140b884de88d71d6c1f981d107661c8c7f6871b0e324c4c4a28171093e137c23588e489bf188c27541b981e2137c0dc437b86f6093441c8b8494fb1bb4744483992160fcc1d9883914f9289e376946490734c4c210841f281a339c41c86ed144d29f61bd824d14f729f43678a7a94fb3c8453e4f5d8e323bd458e4b3d8e462cf4751828c9e8b128c35090849e4b337c2dc8cce837311e40dc4f2392e61b2c6054ef589ce1afa776d17b12bd36ce23d84a1099506e60dc8b151dda147a5b8ccf10da234fa237c46f1a1d257e4af86cf0d9a1b2c5b7495f92be1b443698b709187230c46ec6cf0d831b4c69f446b88f2137c235437b87660fcc1bd88dd2ada242c36081d1010e1c6c989912f1b65350e69f86c51a851b060e883b311ba55b41a886c1054a0a6c3508ef48d830ecc46e956d06720fcc485823106a20cec1658341128a1b045c24f218d9e1b4c56946c18e321bb49d785470d813c7610885b09b6736cc4a24c79896e31e278cd2af011601441bd4c498066312278bc92316113c4e78985b0902f332440b4cc7998e0de2584c64b27322c2401b4f158c964daa789c0f122593c3e0cb8a30972341045c84f0d877a168277aca2108853bb6814844c967b2c7459e4ee58bee148a761c09d09ce27f275bc57501d6150c98d89fc8cd73adc335866d1f2d3ade7bc86691f053a2627686b89a330c741654d098d761af404e8a4289d713ac2f34d0181f64172655cf611da20b747b74c958066008c0b44c6ba2fe0dea631c10305fe0cb43f890a30fb654425d5c10104412d362a0863e8fb308943ec8a1896871c642354b3d8c760dd2599c3170de92af668c837a91074e94655480391061cb23f3cb45034e346a188c491160a0c44b694621a44e18821c3c3210e9d06960d28ada86974f9c60a41a5970a26ac5a181a507f21c8c66a41a596862eac16a8abd15a22d3459e8ec316661c9c63a872d1142200c451880d18d6318c1a5840320023e94a8f83871d6e0694114915b0fcd31ae63a82191826100c6354b3d9dca2d0a599cb330b722cf25a1cabd17d60d1c5d589ab0e4e31d481c8c95168604fc6804c958e4e31d45f5834720722d5609c91e68bd317a488e44678b0e119a5a6cc95157b2e144d5804915a22af43918e8919aa2d342dc8f5c957b34245d589ab0e4e4ddc63a872d11461fec55e8eed0be62d345aa8bea9a132b446848b071ddb2eac3938c750e5a228c3fd8fa12a5a2faa684c9ab196e2d325d5c9ab15a2342463a87270e5a228c3fd8bdd17d52af602487270e5a22ac41388a3101a1cac55e86c52046100c9ec8c13047e073483e4abd8e4e1cb4455882711461fec2bf85f70b3e04e480a86c5175641f455e4e898bee3a22497c347125d3b965838ad09dc3100c80081c918253b0e0ae83b911e53aee1ad82bd07ce2edc3734ab78e4e1cb445187fb16a92476517920b1239154e5648553156d3a9e8b78b53293d30f60a78bba96ab2d5480a4ac3987a05a243dc87b15853a962fa898c9d4731e42508b1c983718a460d4d01a70a340274fc7d3048d3a667d1829a9d1f0c4c1384e838212)) (q (ReplayFast.packedGroup 6 0x9961328a4889b717e40b081ee899317d41fb877c847b0d5c11e44ab8afe48dc253841129de059a23cc61f129511be2fa8cb917c1119636186cd189d117e30f896a88bb13040ce83fb994a4d0a1fcc13f10ae54b21f6cb792a5a2b921f3d03922ba0d245fe43bb8272490a1dcc1a717bd0e961f782c10db10e8e180843521590e6e70f805b0d350e2610580f4870f239436f80e305a50dde0709446869b13240e84311962a149213bc8c3072e0d4c13b85b906ed09de461839706a616e45ba42539f5209469cf85b0849b2edc0df41b98dde1bb407a418380b232ca0b8c75b083e54020b2c6cd0d9631fa0afc4e90bda56542f187170e8a45f20acc6d10d9631420a6c219101504c66958b4704323262076c4c5099614f44a2406f81da04c4037814d069a32740af83b924b203b41fc81590dd2248c4fe8f4503a10536037815f077205320afc06f1995053647988c282630eec9a640ef8eb21ba4b1689eb15b20aec13b40ed961603b426d834c81db03bc1a783ed1cba05c4391815f0bf6496ca3c834d049a094c68680b909222c1492c81310d36053419a8c39057a11741288c1b28d603b20afc0ef069e0fb472e81710e460d341268b071a1a04c40dc815f02ca2f3464a8ac30caa02dc02f871d05f20bdc2c383351a16306c39c88a90e9a10ac530933b180905960af917b0afe250c38e8ebb07ce195415c8465183616da0afc9c902ab0b041f340ef82e203bc2fd83fb0e4605540af824d1686343448880b909222c141888031006a0cd42c38c1b0712293c07893bd0dea527c3aa8fc718c9057e0378d3b02ab05c407783fb00de1c8c66a88c30bf60fec8ff824d0172057c58240ef81de05c403781550e460d3426d83f924b223cc1a28139122233540b281830d0627f427283870d9635046878c371a460e6c32487290e1d0e1e64c8c6f168e34746958387242e3d020c1c0ef069a0fe40b8816524b20d44479824d09b631ac55e80b700a20bdc34086a518f2147c292933b03050e6e5a88c7714d230dc50f8d22870f31bc61888a51a39060e3f481550e721d0414e8c8f0e9e31ac218831500a20a6a077c1710e46060c4e485ed138e161c7cd861f1e5a08240778bd483070554391834d07f205c466a83b9074a01bc56e86cb03050d3603788c282cb23cc92c83f9049a136c03790c32b1e05944758ea306990de62378cf082e314748618170869b0d341a886a507450dce5bd8cd101422cda1b6c2bf11c90a761388a21070d060e64c8a6d030509de30d843084a344b485e8125233203bc0788bd4846f3ed4826874e830734745a38c6f0eee30c20bcc431115105c6037849e82a30c6c056c6bb0d7a1944279407183820824105875080df0554391806f09b609341fc81a512220544374864b2c5a498415d807106e623cc0568d0d19aa4c6c27180f5163a02dc02f8171285e07420b8d26109c61ba435085750a4a1ce464740ad80de0fe4126807106e61c6c0aa84db034a054493086e9142a24440568b3f1ca61bac589890b27aa0cf48788625186a1d340b88182815b33e40a8407180de055426d81a502a21ba44fd864b12220fe4126872300e24c6c0568b3f04f60be405b868d293200da056c07100de055426d81a502a21ba44fd891107f20934391829505060be405b8cdb1e2d01c6037815509b606940a892610dd258b4488824d02f22cfc72986eb16261184038827b170501c637489fb0c961c8c038836d00ae29e2038c6e92c5a0fe41bc868d0e3602b40388625186a1d341cd81838e7217820bcd2610c961ba4141868f09563f2411b957b0c3e1ce461a839b0bc10546037815509b6069448883f9049a1cac39181831a1a33540a8837311e61c6c38c835102f205644fe8ec31eba29f415d80f504a20b9c13b868101123adc28f8817222909de3528479154612dc28f425182f20544395825111820a720bcc06f07f209340a8837306a21c64479818302aa136c0d289110e46117c33c81790d0201444818f5d22fe139c23e82e71dc905e60378679066a060c22f83f9049a05441b9871b11e6136c68689110e561a940bc8c6b157a02dc60d85b118f244b489782770a4905e60c1806f07f209340a8837306a223cc48881788cf3060c22f806f07f209340a883730e3623cc26d82f91542094414e80b7098254948bf445f8e4601bc0aa84db034a0fe466a824d122202e4582869b02bf0afc985815f12d24c6c273845f29290546391806f02aa136c0d283f9030633541dc824d122205447914629806e1d9409285b082a30544663418380de136c1fc824d0a3a0dcc488818311e6057ca4e83510c523a8c1d1429d80de136c126829d1f463762314c06f09b60fe40c1872b049a14741b9891111e6057ca4e8ea30d49094603784db049a3a646ec41838cf201bc1fc824d0a3a0dcc38c88f302aa136c0d2891104a205644fe8a7d187218a40c1957684a3055403784db049a0694488851d0cf20cd419e825107f20dcc1a882711e4601bc1fc824d06e60d44479815509b60694488872b02ca2cf45ed425187f20dcc38d82508cf3147403784db07f2093417c88851bb118ee70f80570d3514761dc83b484ef1ce4b0942518eb2468c5138c7a849734a43688cde82f3059457d863a82931854a50406f970a01bc1a688cd0e46052472e83ed046253241258251084e) (q (ReplayFast.packedGroup 6 0x2c447d2840318261dcc083909a8587092c393814d0e5a22ac12681a50586236c36586d312f62ef45ac82c1016e1f741ba8be508760d745dd43758d961b4c5ac897b0be61d641cd8429164e0742161c14d0496069412688db0e4e1cb4451880d0d960a065de8bad06ea0ee4800424b903e0a0412540b787de0b0434d80b701661f7404b8b0d05862e3465f81b909c61af2140c14d0da6147412681a50d9630045ae8a1518664f4c45188ab0ff6214c41388b70b2a2d5460c424b903e0a04365899f029a0694126824b0e4a264c6198c270dd216e44fd8c190b3a2a52125cb030496093481c8139027e479c2be459586ce0dac1a2823f118114763658b02895b1a6c46080b71619120e16482c2829b053463a8691049a120c1fa81d111921d6c48a83e7094f1a5434c8c42890705343488c7503a22e2c1f3c6e918e50db64e48c74829b01bc362814d0e42120c31a824c829b120c253814d06da1b2c658436da9f21c9c1b6915c829b1d6c28e85950d9605343938562829b0fd43ad86cb0e5a0f9c451887b20ea1fec40690af047e0cec256814d05e11656365899307ce23a443d451d88320e6a253c4a70d9632a2253c24d0d9623245e444838906118c369824d0bee1b2c55b8b5c89070d4c58c824c88c71b2c225c6d316b10fee1df808906760fd417886c91d310db64748a6e86b720a489142ab89d2097457c87170d190a0636986cb16b90936037813d0e561b4440b835b049a0694140869919d6074479288a516ca118a126c6d10e560aac34c8ceb03a22ae41df824c86b71b4439582ab18ea319c67542ab902e0a0609e823f039a0eca126c46307f5092e1a48ca282fb1c842bf8db31c8608bc6898036827b01bc4d5813d04962f3c155828119ba1ddc63f85b9199a1474669857f0e422f3c594821913f2257c1268c4d29f604e455a923b246e5814afd873915521164805844b02fa12bc241877485570aac09e824b0eee0a0466e8ab5034a16e4666872b0d22257c1b6835a855704f4125877718fe2ca41408cdd181e1c9c0d285b9199a08640e68c131582100c626824d05c62dba140c06f055626ac09e824b0eb227e4140868303a10aae125813d0eee2ca45e781a50556303a1adcb1319c50aae39582ab18ce338c91a42ab827204fc1558ccc837f0d6c327414d880255ca09ec06f135619e440b81bf049605342bf86cd0daa04f433d851d12be09345148a4118da0f543f382190fe653ec2ca873915a604e4200874f00e2581c91d86e902fa056c24184590ee904f6125867b12be09345148c2f027a31b20dfd4f5029b26ac366814d094d06861aa88c0829b053400d86cd049619ec40b895f1a06183c09f90eb0692264c81c414d8cf21b3436a81bf094d04f63d6813d04320d1c3938403029a24ac39787fd034252fc1128e9f0f51129e1258b6c837f092c33d88990092205c6818c2f027e1eb463681bf094e1c542f4489984962e1a33dc24b1689129e0df8e1f0e32008c33d436d849a01242bf85eb248649346dd84a702960db45a946798eee092c86d44ef8eb20a021ffc04907fd0e1e1c38cfc850330ec0dc874d0e9e1864216424b80de26ac27788cd13561b2c3bb86d10cf213bc3908899102e2cac46887390bd601c46408159049626041ea821929f60ed409c9607030a112c2bf8a27247605f47e391a9050211645d1877491a31b2c27786d10eee320446881590fe7092c3f983d491a3226428e84ee8cf326ac27788cd11321b2c40b801b13261cb445188a10ff6056433c8fe2919b09344af4679a15e04e432c8c09238d13be037867909de26aa341c6151f59183e1aa81be89df1b4444c88cd06aa257c0dfc69b1c3e48b490993150d06007c10481bf2bfe298c30784ef178d233600d86cb1656205c6678c51132604fc84c48c1a42640d498a48b7827e0dac3309030879b1a841e640ef942a03ba44cc89900de1ddc0d2872b0da222dc34c8cdf190230445e88b2b043216e466783470616197412687fd08063faa45bc6d111321ddc0d288b707661c9c39688ab104e1b2c125895f0cf22cac126901d0806314245bc77702ca320244cc8990eee319c0d24899a9ea1cac3688ce300de1b2c1d985f913262cac4978cce8eef257c3bb885786760fd43ad841908911dde44c81d112be1a8419d8171267212a442b8b1328660b4c1798bc31ad5112e37489eb08961ddc3a748a5916e25ca44cc72b12be3d9c1da83bf11321a9404488a488cf006c23348b78afe444c587812f1e29229619d83bf05360fd4642489987ea0cec9ea48178bf2205a442c6fb2ac1215e15291e115110fee044923907f622da40bcbed10171b345e747e986820ce473280f48c9f194c524423d8c9e08f2234c54908d11f763288ef48efb160c4bb47778a8e25521ebc3d71cf11d7e03796108eab0efc673470f87fa27b2375c10924f51b662298e728d8f161c553468d95de2bb2341c10f174d1a060f781272989132608892470992007ca62439b9fca1d42126c2c11c3e0e6c31d801f0046237c33d8719049a48b233dc25d14c613ca33cc6d10d963c9232ac2c115f2399c5918549184117e63688f108ad715ac04281188bc70c8c22445b79c96275a2c3c099013a178a2bacb531889147e5a68644870f015c1c3451d8bd627c430f8c4727ea26449d8446588ca1b1a272c57f1505) (ReplayFast.packedGroup 6 0x4da429d8f7e845f045c7b88303022a39fc03281111da200ec0478f4b01ee37dc3b98f790a723d8c3bc877b0f0220d46b4887d0f0e1fd47ba81f903e607d47bf8f2f1e3608bc7b0906105c24bca117c12d022a03743d691cf072a08bc5d747ad825a03742d48495089e2f023bbd2ef1e0d1dce25881171ee20c0c08a8e7f02223b4401d808f1e961dcc2d68f1b0eee14d47bd850d1f8218342b6477783ea03dc8634773822a39fc7a581171ee20c0c03281111da2023c07b80e11efe18bc29d81f9228a517c0e381cb0b86094c797476b8eae2e3c8c3874e8ecb366c3a147558e3e1d5c4f041ed83da0a9c90841b7836e2a72397cfe30ff242741a483fd160a0a9c1e9819f14351b7620186dc87db0ff417c82f1016a0fb238bc4911a2a24ea387c57b027e44d236ecef702723f8c3fc87fb213a20844a99158890f3f944b542ef9f86065c161cfc3097e145c5bb8157090d037e027863925a60bbc8d885170aca037c5a582c28d93176cabc40838a82020a264c4c917dd1b1e049918c84fb124c363829704fa0a243358f6d1f0254d47ce46c79d0e19a43388e8504fe39fa35ec6dd09b11a362e2886e8a3b14745ad468387d62c8220ac30f0a76206c20a467ba75a3f8a33cc8530ff622da32bc06b012a14c4849465585fe4b82327c12521b22f02323c0ab03490956116806f04a910163ad8419080a0e6a12ed22d0e32097231ac3bf1349172602485c905f1188e0558c0a845f16a411746118b4e08ba307c05925a618e2302c5091f9a27322f4c52909fa22c21edc3db24f117963d388350a6e483497e45a1808201e465681011e99143e28787428b2b275c279458d8d96315a2bec13d093d158e01892868a4f3de429b8f7e8a431c7c3ab8fbc8a3b2dec09f8ae6816702cc08c44ed86b253b2275c33b1185139e276847b28a913868a9848b0b41136e1ac81251f5d13265fb869317e5129e1aa921289071944483448186aa109c909447d80ba0952226c1852c02051c0a980370eca112e25085b288830d5c3b5426586aa099221dcdb112c10fb615f8280810345ec2fb808087cf02d426d43b9830a3ec4946402f8076563200ec01d005e1234a79436d8bee1f7423e84e705d6148a185cb2f172d0b9640482e504d507a60f4814d0bf62632157c255045a44fa0f4c06f03d2074434c830b055d0d4e27380368617053403781e903a21a6424041e983d20534055830b07fa191c0d2836d03a21df42fd847f101209ac1a98161160a0afc1de436d83d213aa1a9c249049e18145dd4339a16e463a185ca7b03d3053418581e902ae4ff438741e98156069419c872b0e4e07a4b0e8c028673053439688a30ff61b2c6548bdd0ac50c2e0a6901b06a5057e2fd83f102be4f741b6415f836e057a055c06f01550a062f781b50d8d02ae14080ab03a231d434883e713390a060a6828104971d6c125428185020c2c0554281877202ac63a8a01029a0a040e880b927120ce423f94951dee139c61e433981724e242fd83f729b10abe8bd897285030ee405581d1029a0fdc63a875b1f7255045008281055e0ce422443b9829a02ac63a8429029a02ac63a8a012a820efc1dc43c18c4613821dcc5fb07ee1d6ca068743088e11347dc8fbb062a108415783b907da00c40a3858d09c62e821dcc75b1f72218c0ae8a0e860b4f0481342c38772022a055c0ab2a820532140c087058502ae0a682810bf60c147ef89490e2a02ac1e084298bf625241fb875b1fbe1c540558fb91f7e02e477b95d1024e0fb421d844887db53148be874b245502ae3ad841928f225ac055874e87830fdc2fd875b01723bdcae8812707da092e19d824a860b10a40a68281089610843f485270682110420c90570eb617ec1fb8433038e1d0c7dc8e2d1b9a057411b827f052e0a2c7058df71aae378c0498305007e22cc6d283c100ee07e43aa8e2a878344bc1e0444b8eb60534125814d050210a420c90570eb63ee45c282af8832108415780b102ba2fd2157c5fb07ee0abc98544298852053221dc7510e9e082c18b8797204e176c290442987ee1d6c224895b06820ce619c8c1b0ea1101632a89e687db53640b6802119f90ee608a903c86eb4c6c35d82c9006d0db627485e4858702c41a0856702310abeae8812729ae24fc813428192be05343ad833b04960a0436895410e560aba140c281050b0cec2698ca112ca26542028998850332843b089950c32186c3f48965080a1324237424b87ee486a120c48316cd05760dc8dbe829b01bc0a6415588da198a0a6c24103a2053434c815d0d2a28040d2824d06da0a04125828507de0b0450a80b70fba347c11f8bbb06ba055413586571a0e15ec73e4285829a069412081d12c3a2e2a125c14d034a09040ae869917e22854225415d84960a0412081d1049a05340d2961d0d2a1a64395815d168231c41428d1f034e240409c813f04d620e2142c611249e129a140c24103a21a640a681a52c3a29fa125c2410d321a440a681a5049a2bcc5cf872717e22ef45d68281167e203c12b828484831b2c126814d034a0904161824b039a08fc05b87270e5a228c3fd923502721b4c8f383ec84831b2c12587270e5a228c4068241058648d409f814d049a04e41ba8ee123ce41d21bad1e7190d0906161824b0e4e05340d286a70e5a1b4c0e688a30482203439386cb1636)))) (q (q (ReplayFast.packedGroup 6 0x3d2c31980f722aa1e2c3c787cf10a2155406b91508cff16b478d400980123de410fc4b503a100260868ed1011e3d2c0898f710006028c7be80f701ba37dc33f8f7700aa002427d85011ef6116c2eb95992b961b242e18f2f039607cc10f81ab0236296a10fc52b00d618cc3dd87b90f66214406d87c91c820ca410f400981463df42958f4b000634b442588492122210c3c3821300121252109c10d1da23d2c9778f0701ee03840528213038e072c2e186bd8dce3cba33fcf4b021a3b440518f7d0a1234b442590912aad19de7978605ab9a3dea109c0f701c24bbc0528fc50fcd021e0868e7f1ef203dc02080790ef2028c7be88352aad00463a58f828007028c7be8f7f0c5a3dfc0018f7900223b447a5808f00d6028c7be852d01ee07e404386eb0072424c42380d50aaa39fc27d85010a12044c7bd8f771ee201543818f810982084a043c08701463df429686051cfe044c7b8830105fa3dd47b786771096212484887870cfe554c7bd467f81463df407b80e30d6a19fc9718f61045a483c30582d507ba1ddc054467f89f614244f2845b1eed19de0518f7d01ee37dc2aa84fb0a0219dc7bd460581463df429680f701aa212c285855481ab00ec8518f62810f01ac0518f7d0a5a03dc7c18f4b010e3dec22a85010aaa26e442588490cfe210c35e40879f06021c7b881131e9601ac0518f7d01aa1814457884710da0642302cf4b03f2028c7be852d01ee039436d86051eee19fc42588710aaa181c27d85c3141119fe848849a81ab39fc01d8f4b011e028c7be80390ef23d8a043c08f00d6028c7be83030df61bac7a5401180063de47bf80111ef6043473f80a31efa3dfc06a80871eed035629680412905021e7bd84551e9607e40878f7100d6028c7be852d01ee021c7b7889f0c11021e02d8f7b021a028c7be808701aa0bac12a40d59cfe59a47b0408788aa028c7be852d1ea500467a581f9021e3dc403580a31efa14b407b80110ef21e0c851883510a2182404385550ab63dbc22784fb13ca3e0a008cf4b03f2043c7b8806b01463df429680f71bee00442aa855b09f63e0c33b8f6f0c12035484880868cef275c4f240d59e96043473f80091ec5021e0518f7d0a5a1252008cf4b00d6028c7be852d1096211c84880870072004424a4087821e3dc40728df706060bf47c18f6f0d6a021c4eb84f4810f043473f80a30cee3df2001c0a31efa3dfc2968003010e3dec23080d51da204340878e7f1ee20c0c17e87f31f063dbc42589e5214619de28a867681ab3dfc00180871ef6028c7be852d01aa1e243c790a310a21fcc7b88113101103567bf8003010e3dec23080dd01aa39fc0898f711e960c0c17e8f831ede279435a84fb1fde4b8c97785ed1ec23c1cafa822d18c103560438f7b01aa028c7be852d01ee19fc3bc878310da2144446477783963cba33fc7771e95021e0518f7d0a5a021c42588492146210c3c3867f1ee2043c0898ed110133d2c73f877780763d8a33fc0a31efa37dc180830305fa3dd47c18f6f10123b4428092e31ec208b44078f7700c2463c73f867f0eee3d2a407d32122aa170c2e281c712da3cba33fc0e501ba116425a8037095e19fca4c4809821a5b0473f4677995a3dda043c0a31efa03dc2aa850109fa3b447bb810f1ee20c0c33b400381463df47bf852d010e3b44086810f1cfe3dc4001855b2cbe1fcc7c18f811ef6104c2f48f76800739fc7a580a31efa03dc00147f381463df407b855509f61fca001c0651096211c8518039000601e23f9cfc901463df46fb855b1f062644a664087810e3d2a33bd65f1f06104c7c040879efe07e404780a31efa14b407b808710fa517c42385c30aaa13ec2808676810f028c0328e7f010e1fa631e89e88fcf3c1c3d6c7fd1ef519de7e48f7a8917073c82f95148427116c24540a3822204547688e7f231e084c7c18f4b014607e40fb8676845f1d2c7ba40a38efe1f3c3bd87870ef21ecc08a8e7f1e96044476881171ee203dc07180a31e0e073c97b91f3043639ec7b082d5086a3dbc958822d1eea0f2493381a91e5d028e3bd87870ef220d41098f83022a39fc0888ed100763d2c08b8f7101ee03843d6822f1ef21fa427d81d10fe612f47bb95591efe1ff405190611cf60b543f347fd838e072c7978127260d1fce3bd8787214639fc03284cb184a3f0435a8f6f0c1239ec29381cb0bb63cba3f4c88b25c60b5416c87e79ec23a2c7b7422f84263e0c08a811708c208bc08a811722d51eb608a81171ef636e47bc916b03a119de7ba874b1efd14d63178f7e845f28941514213822e3dc418181151cfe01940888ed10076023c7a580f71ec61de41098f7f0a7607e443e421381ee045c08a81111da23d2c1178f771cfe00ec7b182130ef61e1c7b885351e5e072c73d80a30f2a3dbc16a8f0700ba095229ac77b0f0e1de41178f77022e3dc418181151cfe01940888ed10076023c7a580f70a6a35a443e8f7503ea3c6c09686770a063dec2ed954b038a071c73d877387ba3dba33bc0a7014a0b640e392b71edd14d607b8117022a04447688f4b045e3ddc109877b0f0e03746fb85390a6a3de47bd846113a258fc27d856725de492478385a7167e19dca4c8bc084271e043fa877b0f0e428c7b883031cfe01947b092f725c641841708f070a06071c0e5832d1ef63cbc1098127140e) (q (ReplayFast.packedGroup 6 0x3dec5ff882d035909361098f7d0b2200047c08a0106a2055c8bd87330dbe3b4480984a117720dbc42f877f231e39fc25a924d1e9618cc126436f9bee16ec2de862d027a18447bf424da3c23f245ff8ce119ba006c1264351842645ec1a8805f1f023df42c8873306de0e547bc84cd0a5601bc0b38ced0236049c78d8f2f03f60bcc5474395800247ec76884b51cfe463c3bf838790be0d3c2dd436f8e66084c7c08f7d06de50d47a58633158e2b2434a8acc86df053c399821322f60d4402f8f8114023df425a864d05e6154c56b43519efa3ddc92684c51f923dec27e8ab3069f18cc7a542f385e626bc56a42f38d2a137a109ccb70ada084c1798f7b1eee114c2c891b303c63b44023850308e220ac41988350f06554c8c78f79064f12e473f42f3996e0b2e0008238842732dc0008213047314f42b94213996e00047508f790b223dec1098f7f0a8215ca109c4550fbe3d2a09dc13b0b7906b6229847082db06347e1412f9b72463a06ec183054103564b98adc8153142444e40a380de05aa004c5010aa9000e037816c80030004768810d1cfe01940878f7100123dfc7a581f901463df431880d50a5a000c07b80e101ba3dbc05482d5219e0e8c3bc877f0f063dd43e7885107b608844578f2f0652270a06ec06503f214b430490a3219d02a60008ed1021a39fc032810f1ee200247bf8f4b03f2028c7be86310a5a000c38c871b01ee038c6fb823905962a641ec8f2f1eea024421a95c4800300247bf8f4b01463df4318852d01ee023c30285551092211c42687870f9e037469380a50002011401d80391ec239fc1448f71064e02a206ec0dd1e0e3d2c06a80e1038e072c35e40dd81463df40048f7f1e9618c429680f70086073c1798f7701ba425c05240dd81aa028c7be80e509f614045048f7a81ab170c09780d51e5e037476881cb1e95037600480030e36170c06a85e10bda1d0499485e71e5e04bc0e380dd1e960724783812900ae585c9ce836f069e2c741a884f1070d035609781c701463df40048f7f0a5a000c0708133136a06f47ba83df040a3dbc06a8ed1021a043c73f8f711e963f8431884350f9e2eaa06ac003025e071c4da8f75026603840de83df1ede00247bf820501463df429680f7035a3dc40898f4b1cfe019406a9674835b000c09781c7136a3dd40048f7f040a028c7be80f71e9618c410981ac825f3d2c0518f7d00123dfc29680f70c6204ba179c509212e4552109c0091efe07e40518f7d0c6214b43e4886d0c0d079e0358f78825f07e430188770fa20872043c1231e35002600180a31efa00247bb812f1cfe32b43bc877f0f0620d43d387cf10a2555c7bc85ad1e36021c74d8f751e5e08040998f4b0c664dbc2f481c726d23dea097c0091eee000c0518f7d01ee0384089810d025e3dc47688f4b1ef2023c28485ad1e3618cc03381f5091621547838f8300a2079c3c4878b0f5621743e78e9b0b7620f47978591038e475c9bd41e781463df46fb9155239a071c0e582d505b23cbc7b783d7264d04be0048f77021a3b4402380a31efa1424aab883710861e1c109400981463df400480d70a5e14ac2948f831ef23dec20985ad1f023c6c09782f31eea028c7be8113096a3dc42218f4b086a079a179cf4b1cfe028c7be8633045e1de43bf87a70f9e224c74d936f02362a04797422fa19e39fa097c0a31efa002429780108013002411780030e36028c7be81131ee23d2c319812f0b66116425a8c070cca1d2c3728f82825f3d2c0868ed102263dc402a80030e36028c7be80dd1bee0e5409785ad290e3de4042818d1e0e073c0218f511ef6116c5a98edd047220541798b6912ea2b82117c0090006028c7be80e11cfe3d2c319822f1e360e5409785ad239e3de402f8eef0f9e217c2dd8591081207cc93f8f2e881345440e3835b80de05ba117cf4b010e3f6c3bf90ce810f000c74d936d1e5d00267a58f75001239fc0898443001239fc0898f71086a0c040fb80871da2028c7be8633011e34044e989c50ad6232a004c1f7010e3b44047800301463df407b8065007618cc0048f630ef21dfc3d3887d0f9e0c1c2048e9d26de05ec79781c71e360f7c8ed408781463df4086810f1cfe3dc47a5843503ee01fa004c63321de3d8a001c0a31efa03dc00180091cfe0d6c768810f1ee23d2c31980871eee16a411785a11ec63dd43bf843503ee570a2d4cdf70a5e14ac2948f831ef23dec2d38515136516861ad8ed1001239fc7a580a31efa18cc0878f71000608bc92286fb002108be0438f771e96002473f800301463df406e8df7000a00f401f8f071ec208bc7bc88411e3616a4327422f9e96002473f800301ee16b478d81f51265021e0048e7f06b63b447a580a31efa18cc0878f710006021c2d0877f0f061f3c428855b0bd23e0c7bd87f301ae2eac21a822e86b70d6c7a547ad8a523dea302c0a30a163df21adc0091cfe00ec00180a31efa18cc7b1877b0efe1e0c3c387cf10a23a74797835b1eee1eb427d85010c091eb60518f7d01ee038497780a50aaa3c1c29487ac86b7002473f803b1ec61e0c428877b0f0e028c7be86330006038428491550bd24bbc3f340098006028c7be80f701c204347688f4b0c6600247bb85090f72071c0e781cb1e0e3cbc3fe86e71ef6170c294835b26411ee60868ed101463df40048f770a12) (ReplayFast.packedGroup 6 0x463a002cf4b000a3df400480d71eee1314000805f013e17d40e3862b0c7a1914ad1873b03d60264093820b04263de4295825f1e360634896930f1f02193400d82f3123d097e0fa883d03221f22109c05f02df12d410981570115001606b8f77097e3f0c0ab800504263de2002c0d71eee05b478d81c7001218ac26284bf1e9620f43e587870f9a1eac3e481f500ce3f0c0ab80010532023c0bb800522e2029416a84fb0912116c7bd85710a6203cc2a1887d06863e0c1818f7081af1314236800902de3c6c06b832704be39fa193cf2f001218ac8c7877f0f9e08e674e8f4a83b73f242d740d782de3c6c23681c7001237dc0ed8f4b01ae3de422882390a123df412f8e7f1fce0b2e31c8f7e84bf42940014239808e0f6444e8e7f0b22000a06bcf4b02de3c6c02381c7001218ac06b84fb014a1e2c3e7821d03f206b62d68f7e81af3d2c04c8047038e00243158001035a02943c2878b10521f3c10e80d703f207dc7bf8f750a9627445da89171ef6246cb5141ad8a12140c7be82391ef505be0048299008e071c0d6883b0f1605bc8aa80a51ef23df427d85031ef63f242e182391e5e07ec12f42398a7e071c00089d11efe3d2c7f383270ae106b60e380090c561f3c41e8f4a82df1144023862b2aae126424a95531efa199406b85391ef63e0c7a5917105aa3da47b882d926763dba004cdf7035a074400482391eee0d3c0b781c7059613ec2888ed1008e0f6473f84c30972000c7c08f791e36114426680a50f121e1484887ab0bca49b474d8f7f1f063cbc0ed87450a1d133600482cb069e144476884c581f63d2a1ecd18f01f2467a165c00905960d3a0b7c34f001200040b785110dbd05be0e881ad02de39fc04480a282df08e47bb81d100120f6425b8f791da2463c3bc88352ab23dfc3bd878700ea0d3c29e81ad000205bc7b0857309f6222c97182d519563dc457e837b041e01bca0e816a82df00241a7853d035a000402e806f02de15cc01884c487b33b44004834f0a7a00041ec8031003e30b40378573098b13ec844888a87b306b4616839580de34d21a7c2391eee06b41a780031cfe010403e83d91da200040d6834f000639fc11c8f771ef6114c3bc877f10521f3c1ca820f040e3dfc7a58f2f2a9a1e440e384fb0dbd0e563bc83d91da206b41a78409072a3e045008001001206b41a7800304720744265853f01ea0bec1ec8ed103c639fc0328f7b1eee37dc0e381e103b23d2c3a18f2f02023f9c0f992031efe1d147c14409824a01bc9ce43d9872a3e0450081ad069e000c11c81d1099639fc7bb8f7b08a60024731918f01f2140c3bc888b1ed620a416a865f1ec2017412a8f4b1ede072c16c802d1e5e3dc47c18207062e22521cac1ad069e000c73f8f7b0012074425b8f79072a3dec0e88009096e3de429882391eee00040d6834f000639fc0208065012a025c1ec81c703b23d2c79781011ec63f9c0f987791efe21f42a0820f07bf0bec07a43d980ae06b41a7812506b50d3e7bd82391eee00240e8834f096e130c7bc8e7f008236bcaa9434f9ef608e47bb8f81069e015c028805d1da239fc7b0865f1ead0d3e78d8f7b04723ddc00481d1069e12e47bc9553106e20ec3c38fdb1d363cbc1ec81c703b23d2c768804701f64baa1ecc1d1001212e47bc955310763f6c74d8f2f04723ddc7a581f5284a05dc1be800507b213ec28191e11da10f66aa9883b10be20dc41682391eee114c20684730b86053437385bf041614d21a7cf1b1ef608e47bb81ad1cfe01041a7807d0ef21e9c74d8f2f03362bfa03ec07d1cfd0d3e11c8f770082071c7318ed103b23d2c7978ac51ec508e60048001069e143411c4395825e3b421a7cf7b03a2002425f8e7f1e9604042588f791cfe554c41f8783219900267be834f03a206b47a580090006102478d4191906a1e9c24a801502ed00267be8f4b02120e547bf81911eee017c73f83d9098a3b441ef918f0876066c3c1820f10a21ff47bd85290011131608480010dbe122e27d85151ef614a48b243d99cfe3df47a583951efe06447bb81c708760f64768443b821200ec8c7877b0efe1e1c3e780a5252e3a7427d867687b3071c73f8f7d03b23cbc0f99160872b3df40d683d9038e0e5478d80031cfe3d2c0fc9160872b0f640e38f7d04060e5473f843b0f4e05dc7a580050fa90e561ec81c71efa06447bb81d1096a3de41ca8f4a88770414b4143d983a206b41ec88bb01450f7e0d68aff0eee29aa1ecc1911eee06b4092824c83233df40d683df1efe18b42968f4b03223c6c0018e7f195a3f9c3c181c710a20e1c45841918a5a18b40c8810910e621dc42687d10aaa0f6441e43df9e9611b40e881ad07be3c6c00185ad098d000e0928051031a000a1efc1d107be39fc204c08903ea3df40d6806f02d656840e3811b216645421efc1731efa18cc08481ad00ea32b40cd877f0f9e20f40e380a287b3071c1c343d78cea555a1cac1090c6217943e4883c870f000427d85090dbe3b421b7c6611ec10d4631792a31ec5093603793428427017c87341ad83a209341098f7d0b2200042bf81ad1ef20d44910945d261e0dba1a8c213049a06b47bc917b1efa164400086df1da20d447bb84c106df39fc1c38eee86a3555c0238509087506b68bd8f7d0b22000425d84b31cfe3ddc926945d008232b47e486df0ef6))) (q (ReplayFast.packedGroup 6 0x3dd202ac45b00aa12fc97d40c780063c1c0f991511efa04043ca8f771f82170c7f840a383e6000c783811f1e36028c73f81011d9a1e543db8f770356170c7e040a38006065c78d8f07023e3f0c7bb9143018e1e72043c107220501f60018f07023e14dc43785c31f823ddc028d559287e450a023c0010136245c7bf80031e0e150c7a58bb5020e07e479781c90b8a0874ad88f028013000c783820f04163c6c7a58f2f039220f2002ccad21aa17a2001c009000a000c7bb80471ef2014478d807d1efa028c9958e7f010e14b40d640a38be24c0203ec003001201f485280511e36000c7bb8005265639fc0458f4a80fb07443bd882d008e3de40018f77000a002400084b90aca12dc73f86df1f021cd40208ed100fa113c23084a31ef6140c675847280fb011c7bc84b71f02280425c80511e3604946fb807d0e362f04150407d808e3de425c8e7f0002001400485650dbe3b4407c80650efe1f3c851877900a23c6c3158f4b1d3a3cbc9cf8e9105f616b47bf807d056e17747bd407d80a23c6c0048e9105f6049410395ff000a476c9cf8001008e3de425b8f4b097239fc2b286df1da203e404780651efe18fc2ef81f90e76309484982c70a760f843a38f8280a3000c7bb8051024e3cbc0518e7f00822b1403e40c78f4e3a6a051c0510012000c0959253000a028c0638089008e3de400080090006001431e8127025200cc00f802b006237dc0b78c071da22c247c28a730dbd031e02380759ef212e40e8405182e6000c0028009018e3cbc03a80511cfd01d67a580031eee0014004862b000201d4045819b0efe1f3c74e8ed1012e015c9ff86df02d233bc0b340c7825e3dfc101817300063ddc00280090c563d2c0288e7f0336010404583510ef21dfc3d387cf10be05ec5d585bb06fa10cc2c881a5018e05a40e18aaf00ba04f2028c051214a0d6a097c1730006001400491d9264e494c063819b00a20d6a063c16b02d20174118408b80823d8a023c009008e000c8524047800a011c768808b08123c6a045c173000200140238ed127fe124c0018f77001237dc2da860d0c2e012406386391e5e0f5c7be404789260014004862b008e3c6c2da860d0c2e1b9c7a581911e5d011e02380090006027c2f9816d0a45011e00280010dbe3b440458f7b008e3c6c995812e808f022c7bd85310002001436f8ed100063ddc281804708a200243159177081a20dc41d85c3105a3f6c42f80a308e63a6c2df8f2f029a049c37381810385022e00080050dbe3b4424980090c5605b478d808b0a4e3d2c0c896291e5d06468548e9c82db000c7bb8005265639fc8c78779106a55647bf954b064d022e00280031eee0024315917710763f6c42f8e9b0b7e3cbc09e81270729000e002808b1ef2000c7be8b771da206447bd816d025f04bc73f416d81163de40c88f7b0a6200140018f7d16ee3b44004862b02da3c6c7a580fb04be072c8e885b50c2e1af20c8c00100063df40c88e7f08b614340028b771da2017c8c7877f10be08bc2c8848e845f002431585ba832312fc74a400381163de400280010a5608bc11c884b108e428cb358f7b049a3b448c78e7f00063c6c7a581f50321093628a86de8473022c7bc822f047214ac02f80090c56093473f81051f121552126c08b1ef208bc11c800501463d2c69684fb0112122211cc00500de43ca117cf790a560014004862b000208bc22d877d1ef647ec76880ff0a0236b2117c5911ef214ac2a880090c5616ec42c885d106a212caa98f7b0c7a18342a39579142e13ec76880ff0aa9022e0458005049a53d4004408b88b2017c00280090c560004018802b023604940938f1b1e5e07ec0b78ed10dbe2ddc7be821302ee1ec4428822f1cfe022c2ce848c845f00145bb8f7d00021b7c004862b020a035a109c4b51cfe0414245416f824a3c6c0938f2f03f6046c004862b02ee1eac3e68238810f0014004862b070e32b486a88b0800b00144ba8008800b05bc7bb80051da23d2c0ec8f2f03e600240e3862b010e39fc020818d8202549c10e4087800a3b440ec8f2f03c2015c0e380090002021c29f84b90116063478d8571024618ac6fb85111ef618e47bf85c50a6621ba043c0051da2078402b8009000237dc7bc80870aca022c31c818d0b69021e0b78f7708a201ac0028ed11e96076479781f30122078402b81c7001200046fb80bf04260bb495c86391ec23dbc7bf804d044e55643ef88370b221d9c0018086842718ac6fb8f71020e08743e690912ab20b2a0b7c0051da23d2c0ec8f2f03e6071c004800102de145c14c8213058639fa109c62b020208743e687cf2146084c8658f60842743dc28b8df72a920bac3078f711ede149c7f0416f800a3b447a581d91e5e07cc0e380090c563df4084821d0f9a428c1178f7d02de3de429580051da23d2c0ec8f2f03e6002431581c7021208743e6885d04be3c6c00185910b7505be0028ed100ae0004109816f1cfd084e0028ed11e96076479781f3001218ac0e38f7d0212457a06bc4fb0a2a1eb42aa40058012071c31580d71eee001473f8f4b04263df407c918f08761dfc7bf87cf153d084e1098f2f1e96001473f8009013203e40e3862b0002463c3bd877f0f0e1f3c10e954d03ee3dfc7ba8541176a223c7b78e7b1ee10a6625892b484273d2c0028e7f001218ac74e87cd2146) (q (ReplayFast.packedGroup 6 0x36c4b1740a380b23dfc7bc80031e0e01cc797811f00aa3b440e3805102de3dda03ec0591efe01cc79780551da213440008e7f02e6031c0818f7d1ee214f428880dd03063de405181c7018601f2051c0031e0e2ddc09e8f770b2e04ecaac405980063c1c0398f2f023e015476880a30a2214547be8f7700b239fc082812b0f3d016605180551da214547bb85111efa13ec0018f0700b23de4b17882f109602a202cc0a300aa3b4402c80b900063c1c28a8f770b2e012c97484fb00e63cbc08f80cb1ec204cc8a18b1f0f4a12ec4198f810cbe11da099c00302563c1a065c0a300aa3b4402c80b900063c1c0398f2f20520a44065812b83923d2a065cf7100aa3b4405185111efa3e0438180590172000c78385151eee165c9748b3480b3000c78380551da2028c28a8f770b2e012c2888f7d25d213ec0398f2f023e000402c80bb038e450c3d287a310661dfc23b8cad1cfe032c148865b1f01032e00180551da2028c28a92e91eee000478380731e5e047c27d85111efa016405d81c72286012c2cb87a510660dbc23b405980063c1c2cb804b009e016473f8f61195a1dec41690532c5e11dc0a28f79048629dc2d681988147000c783854700e63cbc02a8ed10146008c02784f31cfe170c7f88f4a8147032c7bb80551da2000405e81c71e96000c78380731e5e047c8a187a103e61e6c7be812b041e028a065c5d700aa3b44001805b08b6144c2cf848e80e70154768809d000201cc7be80cb1efe151c2ed820b01ea0bec0b681c726d2070400f8033026602f405d8e8d242613ec16a8917062a3e0c7b8852f110905b60398f7d00aa3b440658f7f0a8e176c50b8f7700063c1c2cb804b02da3c6c7a586331d0505b60658f7f0bb6151c04e8003000204b40e2816d239e0d541ce416d80aa3b440658f7f2a963d2c0ee85db038a04b42a38a171eee082c000809d01ea01cc7be804f02da13ec0c08e8d058e090448b8d088303000c78385970096113c23084711ef205ee417884b1a5905b602a8ed1009e032c7bf85db038a04b42a3820b013a0004a7384f7025306e43f240cb80e63df402a8ed109a2000c783862d018e05b47a581f90196042410e87cd0f921f443d5885d10a2556c78d8207025a05ec7bb8515115e04a42a281e7032104a604e800101ea04a427a417b821218b40fc821d0fa221443e6885d0f421f2404e84d100063c1c0009143115e002c006819107be00e20b6c0551da213440398f7d018e013c316852d013a000c7838001038e478427d85151eee012c2cb816d0aaa212c84887ab105e2174aac955b08e211dc2e08f791e36113c0a6854523b62c5c1ce416d80e63df40848f4a818f39fc082817280e7015476884d1000214440398f7f018e071c8f08e7f02e604047a540c7818e177400080551da201cc7bf851102da06c48f08b771e9639fc7f38f7682db031c2ea80032486000402a8ed100e63dfc288853d09a23c1c5d8816d23c202f499f8b7727b639fc0b9801f1eee04f408181bd0b2e2cdc7b883ef251e4b3a0b6c0c70002015476880731efe144429e809d09a206d47a581f9019613d40948e7f020205ca094c6a705f6013ca73803705aa0aec11189fb1ede0acca468128819718bc0018f07089e116c2308f771ef2165c06540c78002015476880731efe144429e80031e0e285c7e484f31eee3de42278a851e9501ce288809d0bb6082c364840f0066008c3289027017e06e490a405580063c1c000809f1e96073c02a80151efe14f40398f2f0bb6082c7e08bb11eee165c0638f1b023a418c27d8bf8818f176caa5816d038a0fc48f5842480e73d2c02a8f7f00063c1c0e78015023e07cc051820f02561e848a180c71eee1f2c7e087b500e504ae3e6812a80ab13440c080031e0e010c00080fb03f2073c3179173002a087427d80550f9a3ddc84895591ef212e40bd41819cfe03e40b9417b8a8a15c206ec511194e12dc25c8e7f020603747b841739ef6000c7838e7f007a01940b98f7d0c5a14b403c92450ef21dfc42f8191030205ea0c8c86d106a14b43168f7b0a8a15247bc8f830dee126c33788d30b7e1b6c396860108ae270c802418182e63df43168e7f0a5a000c783803d00f21e0c428855509f628242e18e7f1efa000c783803d00f21de4436862d0a5a18020b9ce7f000214f40b9857300063c1c01e84fb0a223b441ec81cf1e9505ce31580031e0e39fc01e80790ef21dfc3d3886d10be556c78d817302f74a047bb41738c5639fc7e085c30bfe02740018f07007a00041678e951f0212c47bc85271cd6180c7c1820521763dd2052c015014a39fc25f81d0814b000c783804307b21b5444b40159efa000c7838043002a05cc73f4015802a087c05240ff88b64be47e440a59efa142c7be8f7901fe000c7838043014a1e3c42880a99a5a3d2a00acf7d1eee000c78391550f121e8407f85972286005405441738a160f620b7c515000247ec00192ed0a2a116c02d848e82db4e7cb1981c482d3000c78395150f521e1c28292ee825f000c3218f06818f000c78381c9023e031c8a18e7f00aa3dda095c001176214f40018f070f6e06a40958f7115fa0c5451d412b80063c1c08f81f30f6e06ac2e18001176204a47c18107043a3f047bb80031e0e047c05191430c5e1e747bf88350b5a3de429c917682530c5c1918f71010e) (ReplayFast.packedGroup 6 0x3c1c02580090a6607e404a811d2a2a453c3d48843008639fc0b48ed1009e011c7b8404f809e088c02a8f7b05123d841138f6f05ce4ae416684fb0d4e1362023c00900aa3dec18082fd06063dd47b78f830c5e011a021cfdb0efe04ba01ec09900020bec07a85431f060c3c18487731ee9002e01e80031e0e00240fc800b0c5e00447498e7e807b3b4400580a4802300f40c6400b80063c1c0e381cf16ee3b42004c0551ef6000c7838f7f001214c47bc800b1cfe00f47b187790f4e16b4a8a8f1a80173dfc02a8f7b001214c47bc85291efa000c25c800b1eee16b40018f070b2e01547bd8f1b032e047451880a31da1002e03e8fc28013002c7c180111eea07dc7bf80551ef602540018f070002019c73f803d02023d8c05f877b0efe0c0418387870f9e3dc44ef80430012082c76886331e5e0b9c7be81c90f2a43dc7bb406780163e0c0088f751efe01547bd80031e0e000405e806700ea0c041838f7113be0a24105820f1ec23cbc0cb811f039201cc14b8fc31f023ddc32f8453228611d441987a480e7000c7838f7f00163e0c00080111eea02f40338075060e277c1058f2f0392047c1078f1b03ee3df400a86330f363b4412f8f7700e63de2033cf7f00d63de4033867e817b3dfc2a780031e0e37dc08480fb020e3df47688f71012e04dc14b820f1f020a240cb82ef01be3d845188f77259e197c1358597157d01d67bf800b1f06153c0088f7503ee01547bd809500063c1c00087930f3221f43c387f50f92010c7688097009e01d40e381c901763cbc16a820b01ea0c5c8408f7080eb07dc02a8f7b012a1e4c3c3887d0f92010c7689093105e451404391510c563dc47be8c1f052e12fc7c080751eed010e0fb80031e0e073c00a91f3010e086c16a8f7108663da2005c0111eea07dc7bf80551ef602540018f070dae0c3c0058f77017a3b4402180fb039e005405f8e7f1f86065c2d68f7900d6115424b920304fa1f240438f70817f019405f40bd80223dd418781f700aa3dec04a80031e0e02f473f8065007a41c205fd0451ec502f60058f7700223dd41878f7f000600046fb80731ef201ac05e8f7d0a8243dc5bb8517097e0ff431c856e817b07dc02a8f7b012a000408486332bce451442880a9838e035c8fd4073896a16b4787400b80223dd418781f700aa3dec04a80031e0e11b42cb802d1cfe01cc033800b00d63c6c7bc80a31da202a427d84fd23c23df4a0b84b913c502a602a8f7b08a6000c783804b08e220ac41888290f46135c0a185c3038e07249cf8f2e8147140c831407380aa3dec04a80111eea07dc187802d1cfe000c783859708da3dfc039810901f6041c7be8ed11ee20a5c7c08075105620d4a1d8f7909720a2428c8f610b4a46ba03ac0551ef6114c0018f070b2e012c23a84710cbe13ec0c18f6080e701547bd809503ee0c3c0168e7f08a6000c78385970096424c3c992030f4220bc84a87c908e213ec2818ed1009e4784a7381c705aa021c8a18f7100264ae473b8f6e805b01940809045011500467bf80551ef6000c7838001042201cc2a08a651ede00447bb804b0b2e114c0168e7f033a0194080808b0ef21dec8518829105a11c42818ed1012e245c7c186c7114e07cc0fa85c31e5e3c6c0e2812d08464662016c0031e0e00447bb85971efe01547bd8001005a3e0c7ea89171da202642819063023e3cba016c0031e0e00447bb804b1efe084400080730a8229947b780551ef60c24016888f0132025c79781e5118a3b4445a850320e500b602a8f7b1ede1ab47bb80011ee201d426182911ec249bc3f5884521f600b203acf711ede0c2402a8f7b0d5a3ddc7c086f900ea50ec33493ea80233dfc108800100e615045328f6f00aa3dec00180a31cfe3f0c0cb85ad1ef211540088f811402245c4478f8312363dcc3358f7124da1be49f54011897e0844000854114ca3dbc14882971ec23dc4008822700aa3dec0018f0700021ab43c690871da1028e0018f07007a3dfc0398f6301463b440e780a481471dec8298779214e428c08080031e0e00f40328211000215045328f6f080201547bd809721ee2ddc48b8083111e0b540e38f8312360bec7b88e770d8e0ad4937801303e60502039cf7f00aa3dec0018f0700023df400a81090c663b4404b89171f0601cc73f803d000a3d8c9228f770ef21e0c37d805b214e21447b880d7017e4ae40c182d51ede3d841138e7680e700547688f7d0c6604247bf80551ef6000c78380731ef2028c7bb84fd02f602a2051cf7d00023dfc00a8ed1012e245c7c181090c6601cc7bc80551ef611540518f8109820742054c4fd2c5d028e37b926d2122212c72040738002025c48b8f83042201547bd854b00e603d453282fb062a3dbc7b8855b0df6213c36c88751eee1b8422c84b522e901f62d6819680e701540008fd50422299448d4059915a35a43f6401580063c1c0e7801480ab000c02a8ed100fa013c05180591eee145425a80fe80b302a40e380a308c215140398f2f00b23dfc0ff80031e0e047c02a8ed10b2e450c3ce87a50f6621840d585c309e614447be862d0b7502a602a8ed100fa013c02c8f7f00e63cbc0018f07000202f428885151efa3ddc31685970b76000c783811f10b6414c095914281470154768807d009e000c78380011ef2028c05e84fb0a2214547be8f772aae))))) (q (q (q (ReplayFast.packedGroup 6 0x5841ab8359006e51140e84181813a0d4a0b0c0df00be017402b8efb02c245ec2fb8ee50a4a138c2e4416181be017c0c080df00ba05842be40dfa486061c01580df01f61c642bf86891f921ae491d8061082604f405f849e830f037c1278186831b1aec50186be830f037c2bf8689005603ec09e818d093d037e015835706b2012406f81a3006e061c0e8418d8afe0e3408240df80561c647ad80de830f11ec91d40df80560d5c786802b06ae0d6401b836d08b2581c1da402b805615fc8a983b500564dac0c2960101bd00ae037936b0ca6194401581870092063401b81a3050e09cc7e5903f02cd06362bf805f00ba0584a9281810af9061e024857f0e42102c5dc8a5b02c2061a015c14f003e00aa0c3c40b08222f043798166805715fca928031005600cc27283b4830346cc39c894e82432a4477e401f83020d640c3858b003e01bc0b5859b0e4200c42d8958729d601248a0401f803e0604037816b08fe04f4a9e849e803f048400f818706b253aa00fc06f024206040b595af006600ac00f80310c52561c0248749122904860c0835900de05ac2cd84ab1e2a136c0c6829302422a245c2418d86b201bc0b587210956061cab7858b006600ac00f80310c52152c13683a104223f6478a829f18722e120c0c3ad030e13b4ab78235194903963ad834100c500260728b9900121bbc60d417b9b221d0a0b9c16f2476008e0c0817b2b5e452c011416f82e605ba0c5d1a31692108420f83c2830315fc0c0948683071b343688c2e8047008ca5941818b1600cc00f84e082f715fc91d85b3087a16c20b9c41102d612bc603857f1e25008e00f80232956062a0b7c13b02d505b62b4950882d301bc06541519fc6208a0a2ca7f0d32119a0a1c8391a5e25c20a0c2f315ae2b3c34c891e827715fc52b4133a6c205443b5412fa15e208a075c6a50112131a072c0e501d61bb4004412b85fa089c94d4121a3c2015c0b582e51461047e03783c6823b1c1c084c01b0e59041691b87390e61021e0fb808681ff160c27340fb87fa0f9a06fc64b090503763298264801f044400740d78bda0f02069c3ad0881032e0278bf6819308241ed40c7a9e60c42061c13f0af6069c860953f2b5502fe7409236817b00fc13086548153392c14640a5a4d21aea051c1cd00fb048454640758d0602aa039c3711a69019e3a1871507c101565488c5a80a3187c9df404f97da013c5f286d116322f42027cbd917da17e48bd8bc88097015c09381d902cd010e36580430769011e2fd83fd017207b458240439632302a01ec725100619ca00cd60d03b500565f484c88023040c937803f21c1002e2f781b6801332ec9d7400581c60c5c1c0400180023d2a001c3dd29790006000800903f2002c7be8015021218c476880051eee000c27d91fb038e08743e6804b0016005476880051eee000c27d805b002241b2001c00b002200247be86310bfe1fa4004800b1efa18c408480551ef614cc0fc809500063c1c00c90930f2645143d59095038e0724797804b000a3ddc22c803d00863c6a01ec0010016005476880051eee016c05d82d5012e04b49cf91db006e2dac1e483dd044642d47b740198016005476880051eee016c008800300323c6c01e804700973de402a8f7b08aa424400588d31ef9011e22c8a96807b002c00a8ed1000a3ddc02d809700123df4318810903f217fc02a8f7b00063c1c00087cd109608741108c41038e072419480bb0a363cbc7b882e705da04b49cf85751d5a177a00cc00b002a3b440028f7700b600247be8631021207e40018f07000200647b8803d00861ea43d587d30f9a08740e380bb262240a416a8f6f1ec2089c890404380065454783403d80063c1c00580091efa18c408480551ef614cc2ac884b0f56556a00cc0031e0e00240058f7d0c62042402a8f7b0a6600642ac884b0f56545200cc0031e0e0474004800b1efa18c408481f9065208843e687ab25f90016008800b002a3b440048f7d0c6201547bd853303f2000c783845309fa001473f806f009611b408485551096213441787cf08e2087409f81c704de2f12008c00900163df4318810900aa3dec29980031e0e00447bb804b08a613f42aa884b105e550a008c03d1ef2002c00a8ed100123df431881f900063c1c00084b51cfe00441098018807b002c00a8ed100123df4318810903f201547bd800108aa00f47bb88d3107642443e7884b0152454201ec0551ef61154004800b1efa18c4084853309fa1554425909111a500660e391fa8017074402a8f7b012a002c7bb80090a6607e400c802d1cfe000c783859708a612e43ef8f788033032400c8e7f00063c1c0058f770096002403c877f10be18bc940401980aa3dec0058f7708a600240018f07003212e45428f788033010c78d80090bfe01540018f070032047c7978207007a0714a4991da8033010c78d80471ee20a247b080d30192002c7bb800903f201547bd80031e0e00040278f6f060e0c241138f751f06006485d8c1f0f9e026404b862b2bde0872027c0431e36011c7b882fb00163ddc00480031e0e026c0278f83061e3dd410688951ef201440018f07038e073c6e08ed0809f01547bd80090a66000c7838137183e081c3158f2f03921a32023c00106020bf41818f751ede3e0c04d90ba8087034c17d80551ef6002c7bb84530006) (q (ReplayFast.packedGroup 6 0x4d602881b081a3000c0da8091011e23f403780d0821b1b444cb40d192ae4d5c40887c5243a272c019c3bb03a9009e2f895091dbe4cdc5bb8fc10c7e47645494003836206d401380330006430c1e288bd0eaa1b5446740cf9f223d5421a8f8c815b02b449886cd128d02b636786d513fd02a628892468067000c38f8091012601bc3ab8033283202a405693bf171e541c23480cf1e7a03442db8f1f258a3c0404880931e162bc479d8f310c62275449e832b145d034621780c8819f1ad411b40c9811a03d41be809101263c04799810d021e0e441c78e70815b02a4019941900061c7c0488093019202b49b08f35026a033c06841358126024479a8f010d622bc478f8f31086a24b436789dc81a301bc2db809101263c0404680d10c4a50dc0588f1f01ea0c5c79884350267277436189da81a351447258fd6819f0ebc79940ad8152000c01980c91e025064037871f011a0844056861f28364e6c7eb80b1085a392a056c033000602a43a580c91e0250643ab871f038e003406680910126187c50b8f37015a3c7c2fd87430a22078479d879b1de10326a0c87570e3e02440478fb3046e1adc35a93610422572453285d701623ac475e85a70d1e4d9c75c40a980661d5c001871f015208dc35a8b8f26c21aacae440a980660324a0c80030e3e0344067808f012602a42ed820b0bb207141749279060a1c7475581270d4e1ac40038edb1d7e54543d788750dc61b3c062c6cb128102a60478093277e541c1048431075e3b52019c75700061c7c01980a90266000c3ab8091012a024c79c8237063608ec04a809101263ce400181331fea00c40e380c5001a1d2c7a48f271e86451c03683c5215504ce00180330eae01bc048809501264d840998f391e8e08dc68c8ff9045a2bc47958f271e7e10d4496895704862762099c003006603263ab871f015307740ef874280671d5c38f8095011e024c76b8a93046e00cc9df93610bb23fe44034033811e02540498ed71526081493440038e3e02540478093039e07cc001803301523b5c54993bf171e541ca6280c9006204d49a282d28153506401981f3039e1c7c0548f010a424efc0648594815300cc00181f327562e3a019c00303e6073c048808f012600cc105821115263acc9d59360806707cc00181cf0e3e024404780930a4204cca2195790066275c05482e91d663ad49d5838b26c104ce38f8095011e024c76b8a93204e49e42ec80310e3a080c0a5806f0eae07fc1db86b30266516c4704203811e02540498ed701e6153c2a58ab11dd63b9c51a91e30cd23b4c77482831dc5000e3aa81cf011e025410180931dae0af41608a9300060ae43ab9503115108161d78ee2840707cc0e79419011a13dc4f382c11e0206bc61c41f387fa1c7c3ab8ef2839f0ff438f87571de6073c3ab806f017207cc8e081ff840607fc36889f483ff024404a81ff240d080e36889f283ff07fc368895c83ff21ac40993570da226a20f9c1cf0eae01bc0488095136e28744b793571022470443492071419073e04681cf07fa02d405781ed017226aa0f6d22d05820d741f2842b0251079e0378956839f1d5c0e741e58da21b2c4ff41cf83be0ff48a44027aa0a01bc01381ac839340044a64027804e51da0e0c1c91281009e3ae83f10382009c0e781e38d9e076e3698a3e839f024404a893512524d5c4088869240e265449c41c98d9e28fa0d6c1ad1241070e36189ba838322f436788e6837b0244047921d00f906de9189356836b3bfc0d8ca450d9629720d6c6cf12f106ae0cb81d083530b048938af881f716142c08583006a03ec01b419b83d2249c2dc86d103d21b2c667419987fa17bc1f68c530501065e368864703d2065c075872b2c3a338c05581e900de1b2c6678c81076617e41a387270d9607a40a683fd039a1cb411f8659114622ac406889b104e4f64628857b244e33620cbc1e912bd064e20d844283231c84552415182a2085a0c3c1310da22cb4641821919c102a603780a882e703ac0e841678582289c1cd80ad08561d2c129801904b9052e0248757122a47040b080eb26ca1d5c03790210d3e05ca07fd0bf05f103b640580ca81d703ac8bd83b481d703ac2034035806a059a075c1610092064407580ed01320274205825d05125392076c187249a45ec2bf80ed02ce2a0a076c089030e42948bd84a12476256407f91b30afe55f40b084c703c64b3c4f38e4b26d503ae0c391b30e721cc491d814b0afe55f48528d13203645ec0b080490e4218ec0d188e512b20aec15f84e506be49cc25094451f4603b4075808905360cf41bb8bb08323061c91d857f2afa344c80d917b0092466c0c8819311ca0afc22584e48327061c91d819302962eec1478db28323102c14381a2830f15fc689901b22f6058423d8407030e17ac2cd8167270205fc9cf803716a6097401241678ca6059a0c3d23702961c8402484070e86061c23d857f1a26406c8bd81610322256462f82bf13f606343a38b6b02c506460b080990136027412e8d09004a1d14760418798521ce431a4167857e06320b0c1d10056101a06fc2950731007e00f8166805715fc037802b06ae0d6406f8161030e02745a9803708c2581c52a418780561c641ab835901be0584024857f0e421afc04d8037030e166c22c87430b5e1c643a286b8830f00ac38c86bf0136) (ReplayFast.packedGroup 6 0x1a01ec003003601440468031037e194c11e837504ae28d436b803c81bb03140338051011a047c1de80dd000607a40e0411f80ce1fec1b3813922a5033e0468051059200dc28a80cf0066000c04a83dd036604b4988811f00360e841418f8f1f3e10d47af40cf8066024404a8f4307ba06cc98880ce823f00cc21980030e5602340f4811f12262e049058a2a81a31c6c1a283670272391c3448b0c818b00cc03388ab104e1fec028808d058203143ee84ad00a20fbc48a85f700660b0411f836b06ca04e41a2922d24262e342008437064a3bdc4f38a9b0b4614540d440c580a21fec0338003018a002c09e823f27e20d941a2922d03760b6a062c0330006019c45588270ff60144062823f118204f438d83450e320d9c1d28aac818b1fec43283650e1a0794038c091012a173450e4067901a0144062802700ce27cc06889ad055601c450640d1a6ae073a038c067018a27cc01388ab104e28140e788650ff6024404a817d047e4ee41b24067818a009c455882710ca1efc0288003012202540478093240e06840d88071143a01bc033807d243a0b040f4890d003602e449d8ed9052a3b52038c23f01a201bc03840d180a20aac274880d0ff62204001836106ca034409981e90e16525400d8154836302540488865240e20343df8051011e27d4037895d26ae48744d4800b1209068604a809110ca481c40680510006068409e89f5001626a49ab806f12b9068604a809110ca481c0af8a1d02fa01bc033417d80a2000c019836100fa06840f4415f901a01440018095011e13a4155806f026601c406881e90172124400d8ee9052a3b8a038c00312de1b2c0274027838201c40e086d31262009c04a809110ca481c49c880d0f7e01440479357243a24a40af88ec818b1b4406281698daa25020b1c051000604f450e800b00de04ca062c0c500de25ba062ca0d012a02444329207101a1efc028808f06c2487450e81330016244a038c6d31269014602886c514a61b2c028d3c9147100ce019823f00e100ce0288003006628fc055806f12f2024404993910d0626f2038c051000600cc51f80ab00de25e43ad80c501220ea47b38be7281a251c03882431e510146001803300a2058c08480ab011a1cb434881d111c20efc04486cf128223a451585b9141a05f41fd4163800600cc3938725146a058c0b4806f29d22faa0b4c06f1299058e0018725146a1c9c019816302d225fc20c91890dd21b0c4cd416982c6000c3928a350066105c01981c300061c94a748a3482c74d5c408886902c61b2c38280c50066024404a8a1d129617fc2e74163a6ae204443480030e4e1c14062814b812202542e6898e818b031422f8032818b000c01980c5015601bc4b78003006603140558995136e28ac0db85b90272490c50640c588f200ca028c0331146203402880c481a320343df8091011e4d5c0684135932e4f7c4b74133a6ba25ba03ec865101a024404a806702664d5c03e413390ca20344d6935700cd0316001872b147e01d44de935702d101f690389b080cf024404a807c80a3228c40680330006014405580c50d861d6c03783f5011a28e44b79357136e106420282c10736399c0ef806681a3487447c40c5800602ac367894080fb258c903896680a300cc36588a3101a01bc4b793570d0626da019c9dd00a201bc09980c5134601f447e803312ae06dc09f816113950316240803280fb000c0198ea502c227542dc89ca8067079c4ee803300a31b3c496403386c2276400189830e4e06944ee8091012a053434c872d1146203443280510016273c90381731395009e03789208007078c001894703c60314001c1b10296009c0378033000606d40488095011e01f44b3895711e2085c0e7857b04320e9a03ec03300fa04d446a88d901220254047900c80fb009c0d8875700661c7c00181b50122025447e890d1212481c433886b11723ff43e3881326ae23e491285fd076223d49ef823f016e2464361891c804f06c43ab806f00661c7c0018091012a03442f89225134217fc03e886b0b96259c4d88027036d01f603780d103621d5c38f85f1244a00cc00181b501221f1c409805102c64d5c800894d263201f20b1c091011e23e401381d481a306c43ab80330006024404a809301a21f043e187bd1ffa2224803909d02c6481c2e585cd039e17fc3849357171e26b436b8b1902ce1abc5094163836201bc0198003121a259c5029357027e26c480a83ef131e0ebc66240d180de000c06888b9037a2352068ccd70361009e09c802680a3255c9ab89a2806700cc0d88003036a01bc4ca88f112ae085c90582190f8a209490c8050806703440d881b50122023c0b181dd0eae00cc4d183ef2a42272c90e813f20dd00ce0b1803303621d5c0ee80d10e3e024404a920b04321f043e28ffd104a4054a968439027210049df9243135a48942e985d11e4d00ce4ca81dd02c6024404781e10ffe1f1490e803319f507864ca90152a5a0eec67d41dd83621d5c06881dd12fe516c46341dd83621d5c38f83ef244a17b40ee810d821a26220eed4030ba64f420b1c003117204d64c281b081a306c400181b5079203443ab88b902c6516c0d840d181a204d40378995042e0eec0db413581a20244047806f132a085c9e58cfa81a30344048809324161ef484e83d1080204d20e7c06f12c5))) (q (ReplayFast.packedGroup 6 0x39407a404397ce0096395802500ea53a405585ab1ece010c0408276808701d47b381d10156032445187fb008601bc8bd80cd05a2261c7f140ab80ea0324451804300de04f411f80858ff6021440b90af02b1021609e823f0ff6205c85784fe80eb02ac4af81d10086009405582ad00ea01bc004917b010a159c1df8341033a32949ce811881571d6c31a807583a202ac03a88e3031501d607f81d0804b074403a8025016603fe31180eb82e63bb2059c02503a22e1463a806f17d62b6c0e6823f07f500960128be326962ccc3ad841d11520ea40c94075963226aa012c04303a201d420e80b30c2a12a42da80250c2a0f3c31e40b380ea107421081d1170a1d6c40e817101d6188c87e89ab066e03d458a8085016501d65c283f50eb64d4a021d47f10ae01d4a0683eb0eb60efc1cb895f0b7224540218d0281f70c5c2f140dd8c362e6206bc61f01ad018e1fb8063088e0aa45cd40d788be1d6c06b80dd01f603842c780d701ba2aec07d895f01c2235c1fb8337015e03fc0cc40fb9576235c5cc40dd8eb6035c22f87510842163c4af875b08be035c3a884210b1e04f411f8995129602ac03789eb0e560fd4a908817124e16e41a581430399036e0c18c0e81af117c5c289ab0eb617b47ef85870e26035c2f08751275e2e5419f92710e2e4df2068c12f042d033e61f8c7d2bc902460fb8301010e1f3c04840cd88c62d5c367804e8193074406481611dd903260668f23030a032406686fd018b1cac0628612819b03241dc81090086264a064c1090192264c02190b90c2a468c4ca8c3b030a2c649d992291fa615342c48caf029206347d68a6481930424392872b2b3e1b2c62140c58d96220a05dc1850df901662c484612c09000e0018058805b000c0164039800600e2056c0030dd5028600190c6812b000c3b1409380063aa2048c00301b5023e0019092811b000c3b4407d800641da038c003208d01b600188b280cf000c824405780ae019c0288d2280cf0f54033806f17be346c62e806d03d20d2400d817319ea01c459c85b91d4a345a038c5b9027e1112033c06d07aa346c0f4848100cd01b65bf86d31a35019e3628d2080af015c03381d100e21b2c4f7806c80e31b2c0b98d110b7233ca036c6cd19a500ae20c802b090d019e02886cb1a39015e36586cf16f90146a2781d0808f011c16e82e11c11011e6ef82d91bc100f60148d90806b1f8c1b890e2806715041c4402b88320fdc3ad840505821d4459180af07ca082c0dc40278272011a006c16b07e60482005cbd315ea02845ad40038006002c451800d02121c9451a8051079a0742006c0330056000c006800b11461c9c3968697146a1a640138051142a2502019c6cf0057000c00588a3005628d49e98a3e8057009c0288a1503b6251a013c027137a000c013897f0016228c393872d0d3226da013c00b11462014028800300660034393951f0e5a095c348802700de2cfc4bc86971469009e0498003006600340489391047e002c45187270e5a1a448168325100a547c12b805108661cac59f875f002d0036096810c801701bc013805100561204028803d047e009c015869b00ce0034001872b011a01b409e800b016a015c01a872d142a005c185814280db02dc028402b901a00cc048802b00da07244a8406d805600f411f8067004e20343fd8051000602349ab89ad12fe405409c813303d2053407d9474805700f411f8067004e2034015935702e626b2015c0510056258a02bc86500061c14393814a807b01b400687fb000600f402b810880db009c3fd8051090200f2033c067012a02444329207004e20340288003027a058c368895d13ea4d5c00589a880cf16440138051016e057c03e402780ce009c368816880cf01bc006880d00a2000c033806d1242251c4a093570d324f4c494872d146a1c9c32593f5124901b63678979048628fa033c1e3001a1fec001892127be0d9408e892480af20343fd809101261c1c1e9836512a100f600181ab02690036037803d001a06b201ec17300cd00360068361101a04cc006880d26ae1b2c4de400d801a0314056400d818a000c1b080670ff601440478093001a08fc9ef803d090a11fc1578255025a3a5c00d8ed9051e3b5201ec0670ff6003411f836b02720d9438680c511be00f2006c0670bee014406287fb001a1214819805709d200f64328091012a00f202bc5f70ff61214819886501220254772805711be00f603886d30b9a24e2006c0670efa02343fd8067000603442fb80c5101a4d5c43287bf110201443538091012a023c06e870b0e1a0d1c01e82c9077a0034545812d08da11fc00d825b00da001c1b186631d963abc4a08a1d0d6a0f7436785cf1d9e1054764406d8bee0234028803d05922a2c0488095019e145477c83631e550036046805101a200f41648037068e00340668091012a04e40a78127024a0dac064877127f202ec0368e7502ea3cfa05dc72101760142064c08d00a20b2401b81270e422a4c05dc6b7293100f61a3870b011a047c06480bb1e02049c01b803d02590326028808d012202540498f390d7e049c52140bb80a20234271812d007a00dc0a781270176410c1f480e3019104b60aa8002823f0d1c38585f70006023408f812d0a2a2a2c01e815583d2265a096c09501263d941b18f08823f023c0498ec706c6) (q (ReplayFast.packedGroup 6 0x19940028e111aae3894713804111ed02be236873d0a461c7c1368e2d1aee389c2818ce2812f001439e873f0e6e1c8c05782a30d0a08ac04b8d771c22355c71691f115961dec3c3859702f611f416a82f523da4cec713409784561c8c9af8111012e18dc38882eb04924a4435f84ef1e1502be38f84b7087d029671185171aed0216020803f1bcd01d60048cca80c71c7c64e40438102230a00ec24325cd006e38f8c6f0806326200cc7370ea100160318004801b00a46c44005801a33e400c837b1cd200343328711003600141a18113021e0744254942704f609cc7148d571aee378c71280452539001638880f30009006e1bd8e690e22045c09b94b506850066006801b0e6e0064073801d0422083438985b0803b207461c401b80360034388829504f6509c0e8401b866a0cf439b875118362804021828b1c59006600c8189001a1c54389826d1e3a0e8200cc00d0e221c5400c80e901e60c5418980df0009006638a800d04da50c46de873d0e6e1c8400c851f0c7e191408b8571003a1e5a00cc71f0321003638a871f00360a5413f8081001a40fc665400d8e3e018c00d80810516010c39b800d2c2602cc042400d8e3e006c03a86a50e2602943a5800d015e1bd2006c0630e261c7c00d80a50e9616c410692890e6e09fc03a800d0c420a2c021873d0e221cfc51381b9013206fc08781eb03de49a40d994c702a61afc0588018814b006c0318075001a0a2c021873d0e221cfc39b8c8f0e9a189c60d8c39021e07ac0528b84815f12942d740758e6e0c5418b874e801b1c7c00d829500c6020403a82970d4a0034a6f87210e461cf491c8ca508ba4e74063871f093d003638f87210e46003203ac71f00360a2c031804314221a92031c72100120cec38f88c280371c7c04084eb0e7a263438f8081123e01d4391801b002e0054565806319960224a6f88ef010b30e446140638e3e0c9439b828700a219243498d33193e332c1d68c37272e2d443108d230af64f8432e806280a31c7c6958c9919960eb46189397168e021424f401b8e3e1c8404083250e4638b41438051003634fc5f78d2b1932332c36683ad19d230c49cb8b47010b230c38f872317de1b745828c6f05823272028ce2d05263594028871f0e42020419287230d96343c065947d1a66327c36886d319e2332c44583ad1b0630dc05c939716a10206390800880eb1c4404d809d0d7e243a028cdf1050e38b2027cd511aba19c46b340438e7e068c734402781fa0b84196401b801201446824009810201d4004801b09020c32004c027008601d403780ab001201d4013814d0086323400d806f009e0d2c06885b92ace340c5988bd715820734195823f016e2dd2027c06f004e010c0a6872b01da04f411f814d0e5602140e680da80370024013804300ea01bc00d804f0157053410b8cfb184634a459d8d25027e1a5c91a404f8e56013c042c5b90285013e027814d191a1cb445188ab0ff620344138c8b278e08fc05583ff06960c349ec9566809f05342dc8bd68037009c037801b027a08fc06480851145006e0048027008601d403780af19f61aa400d89c900de34e400486a900ea33ec06488a30f7e009c3658cf31662315c7a0897d2142074200dc4fb019222ac41388a30ff61efc450801b009e341c6818b3518b21c94324901d043242bc56091c7060221fc2bc81d3033e069caca8cf4815f032445187fb004e01d403785b903a2085c0a890a12719010e03a8043018902ae8328af68087587402180bb15a1009e055802700ea02bc18640b18162060413888bf1ed2159c08a9484815f010c04cc2c107e202bc17b89e7067a093c04c825d013a07b204cc2c107e202bc17b824f13ce0cf404c80cc815f0fc404b80af016a07b4066c1b3035e04a2055c0cd00ea009c0cd806f0e56010c1a586130e4e5874068872d11461fec06e85b90156340c62b80d71999037610b8bdd124d0346395959f02861a5c59240cd80ea0c32013c08100ea1cac013848104ed009e06680c9114601bc01380d101ba163406bc7fb0d96035c5eb40dd8192228c3fd804f18b2035e5558fe281a303445bc86d31a0503463658598804f009c03a806f0b72085a013c0cd0192228c40687fb00ea01bc068823f0b720e5c411802702a1034606488a30ff616e406840cd819a01d42dc8926819b02ac66786cb199902ae36886cd1a05020653880759d4a2c644af8b1900ea0204240813d00de032445187fb102e08fc03790af06d643a483a408180ea032445187fb00de020458c813d047e2fac85784648103075c03ac99500de00243958759008603bc03a80810d2228040a1801716822fa40a080570af6030c1fc8ae908da27dc1cd8a4b08560f0a040c14d00de1cac04080cb0d9a2c645e74081839a08fc58c813c80eb05344ca806f0eb2010c5ce8c15183a2c040618bfb1632059a031c7f927bd010e00481a4804b0b14684400980121d6c2109612801301d45c280250eb6002420c80b300c5002601280ab0bf601d402180d7055a0024058808101c902ae4af807580ea010c055824b004902ce3a8854f0e9d02ae0b9862281030fdc34095d080eb0094142802509a601d407080f101b901d64af802501ae1d6c03a80810ea61864031408189a6107c20c856108de19040588c5480eb1d6c1fb80fb09a6158432086190e96) (ReplayFast.packedGroup 6 0x1340038565001e040c03c877b0efe1e043c387cf0fea006c6f296db1b8d006e08184fb000a1cfc39b844925c600b400d8dd11ba635b42888e3f1ba900b67188e331af2144471f8e348037040c38f87210e4607dc21a908123aa088435481c70b7204c41218bbe801f1c7c00286a50aca13ec25b8001006e356c6a68d591aba041c5b9830103ee006c03584511a8a14446af85310cae019c41786d308e5001e00080370e3e1a9425b804d000a00a4003800f1ab635346ac8d5d1a9e2dcc03584511aae0a0c6a88225005a1fc43ed808d265a5b2c08d837d1a92063c8cc402d8602420401382d52bee3512007c0050e7e1cdc224810300f21e043fa800f1bca371c21a81651159003e08180790ef241a4002873f0e6e11240078dcf1b9a0a0c6e480bd2d960df46cf818f226d003e38f86a5020601e43bf87cf0ef21e9c25b8715001e38c471984511c420a0c6fc80bd2c960bfc04a837d1c76046c89b818f1b4e01b474d85311b6e38d42ed820b267613e2007c1030e3e1c840fb843523aa088435481c70c5616e40c34007806e36246ca8d971b26361c6a3830103ee10d40168d3100ee14c416a82e1038e36640078006809b001439f87370892000470a8d551b96384c6f0808b0ef241a470882831bea4cb4b65837d1b4644dc014818f1b1d00de0428d5b009a353a00dc7210e3e001439f809f05f209da00bc71f1f8e005c25e86a4802f00046f88e391c9e004e6b2803f000a3874180873d0e7e1cdc3908ddb03ee004c2988e551af6116c2868d8319ee03043b240139aca001470e81030141000600287110e3e1c8c000801300c202bc04b828f04ea1a2c040891f003600dc7ad82af0d7e0b5415d80171c9e39546b28e1d1c0a01ac298810305fe01cc71c8ddb03ee10d403340738002004c14782750e220184057868b01021c7c48f801b0e4600dc7ad8097055e1afc15d80171aca0bac6c1803b1c0a001470e82ff0206393c72a85310e96397c6ed81f90141005e03080af0e26005c02ec74b0b5d005e38f801700ba2c5424f405d8e6e584a01bc01300c202bc000828f04ea1c7c388868b0102247c00d85430e2a1cfc39b86f50646502c01b80730cda017471940738026000413a828f0e220184057868b0e3e00dc040891f00361c5439f87370a861bd4a0583231bf201760a08019877e0eb400c40378e6e00040098275051e1c4403080af0d161c7c040891f0036150c37a83230e2a1cfca05831d01c600146b28e1d1c72383c0e880370ae6145c6c182f505b22e4201bc0051c3a040c03080af1c9e025c72a853100d61cfc39087230aca445c0678ddb038e024200dce51281d006638f8a690d26006c61840138052000438f80a3016609d45658723002a029434881d1047e001405b8019099616b425080371c2635646e78df91c62369c08196c11122164c0fa838312661de41a38369002641a43fc8a190cce1db201bc71f04ea065402e83ad077e2b2c3918015000a1c5439f8721006e01cc9bd811b0ac60f8c0fe82d500f6021c05d8da31b52367c21a83a318c616e405a40bb8e3e0dfc40c814518621a4c5344087800a37d46d08103126501ee002807a806f28040e38147010e00dc6a88d4904460ac203dcd551aa2353403d8d48810f00140438da31b96416c6fa408782065b043bf87cf010e367c97a8dc88033006405bc0b70166028c3a585ff0e3e2b2c3918015047e1c4439b872106d600246e287f900ae401c2e39533193902de052871f0146280434881d10e7a1cdc3908713099618fc25085b102fe2eec13b40b38146074400084a90d2202ca05ac71f020647c43c087f506660cb4349830105fa19ec63740a581461a440e884cb0e3e12a40a040a383a2000411f80050e7a1cfc39b871f0e421c8c05284b71b02359470e804100521d948f787790ef61e9c3c380b50fc604940938dab1b8641ac0518cca816b0efc3d380051c3a063c6d582751c0a376c448837d02064bd471c81f50e4205dc74d811b1b8601cc0ec9269038e360c73d8e0e814b074405284ca81671c44a1c40a5851e000204bc72108b6143424740018002001439f87231aae388c030809704f208ac7169587015e389405286650cd238bc2a183210dea02cc6bd933b05e902ce6ab80051c22040c3888e270d7e0bac6bb80b180761dba052ce2300c202bc71280051c221c84052919708b6389cadf883f0f065b02052c0051c22040c711850d014a23fc71340af8e4212c487340978002388c00282a3097a074201ec7370539000601e80050e7a1cfc39b871f0e421c8c7088d571c5e0c0c0208001054638b411586f92b1a0b549af847d02f6165c0a18d031a1e29340f7814c8003355c01e82790002025c25b81d0812f001470881031c5e592c712403d800a02bc15180970e421c8c7088d5700023894020845103a247bc35087790ef620d4aac8e2b0e963884058933b1c164bc408d803d1a6a071c8ea8dcc8163355c0028e11020638fc71340af812e150c388872304f208ac19080af26be0bac05986bf01621bd2059c46d0996329a057c321045609e404b8005015e02cc7458e111aae38b46bb8e0b05b20bf437f89a68167001438a873f0e6e1c8416a82f52676182c0048665197a38b45d880f7000a38446ab8d7723e201043bd87810f0e221c05386cd0d3902be05782710163)))) (q (q (ReplayFast.packedGroup 6 0x39546bd800f1c1e014c008801d8d8a091a00cc00700cd005e17c8df11af600fc8f78e5521fe437a009c007000a33e470e400f8d6a21e2006cded04ea38a2003c00703a1002e6bd95bf1abd001e34894350003001c34881d10016132c2548001000a001c34881d10016132c0068d55009a0a7c29f8a010e3e020469f86f91ace0c84016874b0de2004c0a0400d800e1a440e8800b0002001438f8723001a378470a865f054a003c00a8acb0102141c0a083bf00a1003e34884d4801b001c3488001000a0a7c0e8800b000e1a4426584a90002002c01b80070e3e020400686f906062374ac6400d800e020438f869103a2002c2658001000a00340078fa3073e0502007c71f1a7e0014388873f0e421c8c1788b9328fa011c6f38df306f218dc28886be801b1bfc003400b83a212c4002805d0016003401381011b950036000800d000e1a440e884b11ad6002c02e800f003228040818017007e47bc3b7877f0f9e071c0888dd31c7a553471980831c99005e08181c7022201942588019140237a42988dc72d8202443bf8de50f9e020caa68dee801b0034005805d000207442588017004e007400b80050e7e0be439089370e3e1c8c01f91ef0ef61e1c3b78d7d05c241840e39343027a14746cb402780020014013400d80160174000800703a212c40078019000a13ec2af8517002e0034013ce171bc200fc3b7400d802e003400ecde9016235ba00dcdf31bca1d2c6f7400d807e47bc3bc877b10521e1c9718d7d11ee14c422a86650cd21364a948d84801701740008005001613ec28685171bd638640138d7e80170174000800703a212c4007801914021a440028721001604446b58d7b00b6071c7248deb1c32123c01f91ef089e1de43bf88350f9e49b472b85430ae603d431581f126de3752005c721126e017400081d10962001439f871f0e460be40359343027a01b4a02800d1bc235d46c783730016007428e400d8d4e000409e80050e7e0be400781d1000e1a4438f87210e4600346b7805500360e7c7628fa2801b001c000813d001a1a9c348871f0e421c8c00882e10a3a20047628d8c80db001439f82f90e3e1c843918deb1c3235fc6cc82e10a3901ae00b8005038e01ac6f58e191afe432c85b906080d71cf439f872108b633dc0f7405d8002001c0e884b1001e006439e873f0e4201746af845b1af61434031ccf703de018a00cc6910e220c84343801880bb017400380051aaa0744258806d14021a4439e873700d604446b590f70ae603d40e382d50c56353431f84dd04223562035c05d03a212c46ae80011a9e00146aa8d4500c6071c830966b0f11018e6a780051aaa3514170873f05f21c8449b871f0e464d0c09e851d1a8d01760e884b11aba1154298806d0002353c0028d55001e001c27d85171a8a4b8c3c48785212220a493695bf09b2359c33286a706421bd2026cd4f0cbe356a023c005008e35d46b782d71ae500b61908543000e1a4400080050e221cfc39b871f0e421bd415286a700121d441c78fa304e20bc435f8021100202a40238d75003635ba00cc26304d200f2009c321000e1a4400080050e221c5439f871f0e421bd4152839f00123e8c48f82f107c21afc40080191e16011c6bc400f800e1a44000800e800f001c388853d03a2150c35c855f1355001e03581d1000e000402e8063005a12f401b807b00ee1de441a906900e600140098e171bea3854228804c80272b7c0098dfb08a2556424e8e030a721d2c703407b80020744003806b00ba018c01684bd006e0a0c03b8779106a37340808e251c463d3caac85391c561d2c7174077800a3d8c8f78dca80e737a46f384512ab212746f785390e9637ca016c0051c3a37c42658e4f020600fc03c87790ef620d43d390690f0e56fc56f8e551c0a5014039802c80c7017403581d1000e000400284b7096238746f88037020601e43bc877b0f4e41a43c38adf1c0a01cc70780110d4e18dc0318e610d5a3952039c31f1be2001470e873f046601cc0888ddb05f2360c93390610396370a039c09b234a2ed46d58e9b1b85018e00284b71c3a309492084fb25c6360a02ec1d100020174258803700d612dc0028e1d020601e43bd87d30ef21e9c8538665000e1cf439f873700521d946f880051c3a100462582a5053e3e8c51090bd1c1e088c6d582d705fa42d474d95ab0489017603581d10002001439e873f0e6e017470e8df10996393c081803f00521dbc3b28e5500be025a02ec001000e074425e866500ba1c4438985b30052020403988fb00c608cc35d4073800a0a6c85e8d971b1236546c595e11b390176389805c80d7074400387131aca12dc02e8d6503a212dc0358033009d01b638985410b5d01ae0e88d650e3e1c843508009123d019e6b280338506355a009c0051c2e2b7c6fe4007800e00040e880130d4237c2009c1d10066001c00986a11c9d004e0e88067097a004c71c4067800e00cc57581d0809b08945284033800e12a40e840078e6e001c3a8402d9c1e1a9c008402786724b8a00dcd45002235ca00bc005020603e46ba400f800a0a7a003c7110e6e001c04d809d01d21afc4544007800a001c6b280011be2005c7228ddb01161e043fa829f000a387471c843506021c5439f933d2102009c70782d51b060c647d9811100660f8a003c001002e00dc38f86a5096e) (q (ReplayFast.packedGroup 6 0x32dc0044003801205cc4af40018e3e020466581d10112002c0078701000e002c000800d000a000c57190cd0f021fd40078e0105fe1b3c196400d800a001c006800100062b8c866877b0fa61de40058065001e004c01f86cb0656091c11287011c01004e1948dc71bda10d437d80390035003600680010016003c14786ff0e02396a006c001001e002c3808e2880170014000800315c6003c003800d05fe43343c087f500160cba006c00515c638046e4800d008200ec6fd8d711af643346ff87830c6614a48ce400d80f21e043c187f510a222b44578df91c061d2c70383030a5e156c93582150141002e040871f0d81000e6ab8d4d0026000c006800b000235840e8873d0e6e1c7c3908723075a0efc267864520a218cc35080aa8027000c00680011ac2074439b871f1982355c1d68d4d0c6634a40cb8d328007004c6a3800d0016356c00780071aa20bfc03480011ac2042c3908723277605ac0e380151ac6000c6b3852f002e13ec27e85091abe3514abc86c92896170c6a5811b024a39b44e04003800235840038d5100d2003c17f800d0026351c390872302d600546b18d570e2a1c7c00180d50b5a1d843a583a1226d000e0008d61000e3544034800f05fe003400a8d631aba14ac3a58d590006353200bcd570026351c006800f000e354417f80011ac2042c39095610aae0b54425884f006a1f6c3fa8d4f06621954219837d226d00560568d4c802700340058d5b0e3e1c842cb80118012343a006c00f00021c046b0400b80023584007800b0e0600446b2400b801e002c030800d1a8a004c0038d5105fe00046b0810b0e420cbc3fb8851002a092400b84fb0a0224dc5d48d5e802f1cfc002800d00023584007810b001635140308013000e354417f832f0fde1e1c3fb8851002a0bd4ab080a71f9e14a47f48d671abe199499d40158e3e1c8c390911716f22e4c27d85b90ab9004e16a82d904aa354a006c00b0c3a00340008d611af6357c294800b001e001c6a882ff02161c843819561065e13ec3f89197212211646ae866d2b7d00462bb800a801b35ec00580610e460b54157857700023584007871f1aca1c0c63a8d428017000400780071aa20bfc0348d6102160744002829f09663574295800b001a35ec6af87210e4600a4aa98d472122535c025808f024a28b2006c0051a9e003c000873d0e7e1cdc38f872105f23514170864514e9002e00381d1000a0a7c259800b009e35446ae80011ac214ac14d86a11a9e003c17f810b0e7a1cfc390800d1af64cec22d8e5905f235146a9804500221fbc42487d71316155427d80628023089484a87d3003a08a2006c0011ac214ac00780071aa20bfc034810b1abe115401488d31a8e42440c7800d011d002e0e88005000e0a7c2598d5d1aa2353c112800f14321f643f08d45107e002a007c001000a386c6aa8ae3219a1dfc3e78011001e071c70880130e421c7c03a4013800a063c6d18a671b95003e0088001000a35540038df50e421c8c0b5800f0272001470d8ae3219a1dfc3e7873d0e6e1c7c70883bf031e368c6e5864525ea07d403f91510c6610dc67d8217104219e43fd8131202a0d2a008c0050052363a007c005075a3842006cd4903ea3532003c0070002001438f87230022386c0098e5b002a020400b800d001e090c16b8d3f1c1a0cac7d183a91931003e0028001001e2b8c00380110026396c00b800d21961e043fa82751c361cfc01382f11f46312c71b90811bad005e00080111c51004e1418e288023004416a871f0085004600b828300260014000800f15c6001c39f801108660ea47d182f1004e38746f88e0f007e0bf45a791390fe1004600b82830026001400780070e3e00447d18c4b075a0e4c0a0800500022b8c0328e1d1be238e46d5803f060208040498e612676395429480a08023005c1418005000e1cfc00982f1004e387470782fd001e37c401f800115c61cdc86580110ef21a9cac690a70df6006473082691896515a013c71f0102200200cc0050e6e38746f88e0f24de009c09586a71cc20f24190825902f1005e0028013001e000457180811bc600147088017000a1c047084017a1961e0c428803f0e3e1c8c0658d3f0486563406c86d10aad004e00780070002001413a80131c2209d413c8e2d010208ac0028ae30e0600b416a801700320bac7108d77060200ba016c71f1a7e1cf439087232b0e4d7c711852506f1006615387230e3e005411f8401084e455c63b401784ea09e471687030e3e02045658723002a09a4115823f1c160bf400b840111f6369438f837d0e7a1cfca008c77215e427c3fc819f03f6048c803807d1f3614a429685c700ad005e70587110e2a1cfc39b871f07c253ac7108c77079636d44548751038a176c35f40138456001c01e400f801e09d46ab400f800e00cc6b280810e3e00146aa80011ac21c0c69f8a590e460054085873f054a353c026947d04860be41788d7b1f46357c62583930a5235646a48301040201c2003c00700ce33e40028001001e004c00386650e7e396c0168e610d0a393c1a68e2d04ea005a007c013000e000400c800f0cfa1a1472d8e61005b009c6f882751c59009e01f86fb06060b8cac6400f800a000400c8ae304ce004c00386650e4633e472d8e4f27ca0d3429595871f6e37c401f91ef0ef21dec41a87d32b7e) (ReplayFast.packedGroup 4 0x8600183848037000c64f401980062d42007c00318ed002e0018c368013000c7824007937e015a002c0d30899000656a849f00021d64002800f16e10016000899500ae1d645a380050042001c63740058002291c0028c9c800f001c4614001800234fc36189c91a790006004800100363272000cd3f00020064543400980ae00040378bef18de00245a38131001641e409c91e71a0900266378057000234ac0378bef1932071c46182df004a3414004819f1465009605c81c705be055c606400191860004523802b19390086037802517dd00060108001093d00860378bef18de0fd43ad805700422d1c24f8915004b030c6824021893e10a464e401d827e56aa00dc09916e1002605c8009047e42bc9c887f90ff60a9c803882105ea40ac19294288033006431586cf1712006c00e89c908d500765a3806f17de05cc682813f0092015c00582c11fca484c1f2871b04a1006e5a3806f17de326400c86cf171205cc682813f0c5604c4200843908d620844e487fb00ae405400584271861006669586cf1712012400a846a802f0fbc00a4001800234da00ac00119a9004e0008806801f00047de400d800239ba005cb4702622fbca7d8c6e80132aac397400780023222002c59d0ca600c401085f30eb22f2c0b6815d0372009407a40038006))) (q (ReplayFast.packedGroup 3 0x1403a40038006001a006c039001a04141e2800d246e1ce405f944d0d3e004a006c00d01d6261409d801f0eae58640ad401f930a03ac037800d28ba46cc0b787392a05004e8f3923b00460036037800d0e72253c00685f70041003691b803b2366017c0b0857f129e54f41d79003269a4b64624801f224a00f45c2814f00be05842bf877514860034009403da7de290c5c2402182c2008201dc161004d00e60b98026806f183402b401f80be007a006c059001900d606580338d960002018c7290e1d000e30f80568003000c000402f8006332a016c003123d00ae0018a5e8053000c24f40278006230a012c00320a1) (q (ReplayFast.packedGroup 2 0xa40e88027000a00cc005801100021b14004806f006a000cb0e857b005a4f5c32487f900622f7400c4005800a009c02483ab005d001603780330036009c00880010d8a002401a8005003219e44108007087200942b280170c7a003c01b81a70039001e00c80490802129c00780150006009483c40058056) (ReplayFast.packedGroup 0 0x100060742000d3650001000e3518001801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38979 : (runProg 6 (evenMask 217) (s38979,get4 s38979 0) p38979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h36 h44 h46 h54 h64 h80 h84 h107 h108 h114 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38979 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z722 7),(R Z4544 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,(R Z5440 u120 120),Z1553,Z1553⟩,⟨(R (R Z2422 u43 43) u63 63),Z6430,(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩⟩,⟨⟨(R u84 Z181 84),Z3776,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1004 84),(R Z4785 u12 12),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1751,(R Z5605 u120 120),Z1751,Z1751⟩,⟨Z2652,Z6818,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R Z4074 u36 36),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1137 7),(R Z4960 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,(R Z5775 u114 114),Z1928,Z1928⟩,⟨(R u54 Z2894 54),(R Z7076 u80 80),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z525,Z4316,Z525,Z525⟩,⟨Z1359,(R Z5292 u114 114),Z1359,Z1359⟩,⟨(R u121 Z2115 121),Z6082,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,(R Z7595 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3615,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z783 u12 12),Z4632,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 Z1589 127),Z5486,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u107 Z2440 107),(R Z6534 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z267,Z3858,Z267,Z267⟩,⟨(R u84 Z1020 84),(R (R Z4832 u12 12) u114 114),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u107 Z1793 107),(R Z5655 u36 36),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u84 Z2702 84),Z6896,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u1 Z396 1),Z4191,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R Z4995 u36 36),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1974 u118 118),(R Z5832 u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7296 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z602,Z4364,Z602,Z602⟩,⟨(R Z1393 u123 123),Z5327,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2186 u108 108),Z6182,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3415,Z7809,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z873,(R (R Z4684 u114 114) u120 120),Z873,Z873⟩,⟨Z1637,Z5519,Z1637,Z1637⟩,⟨(R Z2504 u80 80),Z6610,(R Z2504 u80 80),(R Z2504 u80 80)⟩⟩,⟨⟨Z297,(R Z3985 u12 12),Z297,Z297⟩,⟨Z1058,(R Z4864 u12 12),Z1058,Z1058⟩,⟨Z1860,(R Z5698 u36 36),Z1860,Z1860⟩,⟨(R Z2771 u125 125),(R (R Z6936 u28 28) u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4231 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1225 84),(R Z5042 u114 114),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2012 71),(R Z5866 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3209 126),(R Z7353 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z649,Z4414,Z649,Z649⟩,⟨(R u84 Z1438 84),(R Z5353 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),Z6282,(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z943,(R Z4734 u12 12),Z943,Z943⟩,⟨(R u65 Z1698 65),(R Z5566 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2579 54),Z6710,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4027 u12 12) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1088,(R Z4925 u36 36),Z1088,Z1088⟩,⟨Z1899,Z5736,Z1899,Z1899⟩,⟨Z2848,(R Z6993 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z484,Z4274,Z484,Z484⟩,⟨Z1288,(R Z5232 u120 120),Z1288,Z1288⟩,⟨Z2058,Z6010,Z2058,Z2058⟩,⟨(R u126 Z3306 126),(R Z7491 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z695,Z4464,Z695,Z695⟩,⟨(R Z1495 u125 125),Z5395,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2344 u125 125),Z6358,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3579,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z4564,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1558,(R (R Z5448 u36 36) u114 114),Z1558,Z1558⟩,⟨(R (R Z2426 u43 43) u63 63),Z6450,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨(R u84 Z187 84),Z3806,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1008 84),(R Z4791 u12 12),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1760,Z5615,Z1760,Z1760⟩,⟨(R Z2661 u123 123),Z6884,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z343 7),Z4083,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1145 7),Z4968,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R u57 Z2945 57),Z7112,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4327,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1365 u28 28),(R Z5301 u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6114,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3375,(R Z7643 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z823 1),(R Z4650 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1594 127),Z5492,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 (R u107 Z2446 107) 127),(R Z6550 u28 28),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩⟩,⟨⟨Z271,Z3863,Z271,Z271⟩,⟨Z1025,(R (R Z4842 u12 12) u36 36),Z1025,Z1025⟩,⟨(R u107 Z1799 107),(R (R Z5666 u36 36) u114 114),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u54 Z2726 54),Z6901,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u65 Z421 65),Z4199,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1191,(R Z5006 u114 114),Z1191,Z1191⟩,⟨(R u7 Z1981 7),(R (R Z5840 u114 114) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3033 57),(R Z7310 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z620,Z4379,Z620,Z620⟩,⟨(R u84 Z1425 84),Z5333,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2228 107),Z6202,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z891 84),(R Z4698 u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1656 u80 80),(R (R Z5529 u36 36) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u57 Z2509 57),Z6630,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z3996 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1067,(R Z4884 u12 12),Z1067,Z1067⟩,⟨Z1867,(R (R Z5705 u36 36) u120 120),Z1867,Z1867⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6950,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z469,(R Z4244 u120 120),Z469,Z469⟩,⟨(R u57 Z1242 57),(R Z5048 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2019 71),Z5962,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 Z3247 127),Z7385,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z653,Z4428,Z653,Z653⟩,⟨Z1447,(R (R Z5360 u36 36) u120 120),Z1447,Z1447⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6298 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),(R Z4741 u12 12),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1704 65),(R Z5572 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6720,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z325 71),(R Z4042 u12 12),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1107,(R Z4940 u36 36),Z1107,Z1107⟩,⟨Z1905,(R Z5741 u114 114),Z1905,Z1905⟩,⟨(R u127 Z2862 127),Z7025,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z488,Z4284,Z488,Z488⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5251 u36 36),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2071,Z6030,Z2071,Z2071⟩,⟨Z3321,Z7520,Z3321,Z3321⟩⟩,⟨⟨(R Z701 u80 80),(R Z4485 u36 36),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1499 u125 125),(R Z5403 u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2377 126),Z6374,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3595,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4572,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1577 u63 63),(R Z5461 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2430 127),(R Z6494 u28 28),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3823,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1012 84),(R Z4797 u12 12),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1764 u114 114),(R Z5635 u120 120),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2666,Z6888,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z364 71),Z4096,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1158 71),(R Z4976 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1954,(R Z5817 u114 114),Z1954,Z1954⟩,⟨(R u121 Z2951 121),Z7176,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z580,Z4340,Z580,Z580⟩,⟨Z1373,Z5308,Z1373,Z1373⟩,⟨Z2136,(R Z6130 u28 28),Z2136,Z2136⟩,⟨Z3382,(R Z7735 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z847 65),(R Z4664 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1600,(R Z5497 u114 114),Z1600,Z1600⟩,⟨Z2463,Z6570,Z2463,Z2463⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨Z1044,(R Z4849 u12 12),Z1044,Z1044⟩,⟨Z1845,(R (R Z5681 u36 36) u114 114),Z1845,Z1845⟩,⟨Z2757,Z6919,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z428 65),Z4211,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),(R Z5015 u114 114),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5847 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7332,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z629,Z4391,Z629,Z629⟩,⟨Z1430,(R Z5340 u36 36),Z1430,Z1430⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6242,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R Z4710 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1663 1),(R Z5539 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2550 121),Z6650,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4008 u12 12),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1074,(R (R Z4890 u12 12) u114 114),Z1074,Z1074⟩,⟨Z1871,Z5715,Z1871,Z1871⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6961 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z476,Z4259,Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5054 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R (R Z7444 u28 28) u80 80),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4440,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5370 u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2323,(R Z6318 u80 80),Z2323,Z2323⟩,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3753,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R Z4748 u12 12) u120 120),Z969,Z969⟩,⟨(R Z1734 u36 36),(R Z5578 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2632,Z6767,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z331 71),Z4059,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u118 118),(R Z4946 u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1914,(R Z5750 u120 120),Z1914,Z1914⟩,⟨(R u127 Z2868 127),Z7056,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z492,(R Z4292 u114 114),Z492,Z492⟩,⟨Z1328,(R Z5265 u120 120),Z1328,Z1328⟩,⟨(R Z2079 u120 120),Z6050,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3328,(R Z7578 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z705,(R (R Z4504 u36 36) u120 120),Z705,Z705⟩,⟨(R u126 Z1536 126),(R Z5409 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2386 126),Z6394,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,Z4584,Z774,Z774⟩,⟨(R u127 Z1583 127),(R Z5470 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2435 127),Z6510,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3833,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1016 84),(R Z4815 u12 12),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z5641 u114 114),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2677,Z6892,Z2677,Z2677⟩⟩,⟨⟨(R Z386 u80 80),Z4107,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1167 71),(R Z4985 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1965,Z5821,Z1965,Z1965⟩,⟨(R u121 Z2962 121),(R Z7193 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4348 u114 114),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1389 u123 123),Z5317,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6146,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3388,(R Z7754 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3645,Z35,Z35⟩,⟨(R u65 Z854 65),(R Z4679 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5509 u36 36),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2488,Z6594,Z2488,Z2488⟩⟩,⟨⟨Z293,(R Z3975 u12 12),Z293,Z293⟩,⟨Z1051,(R (R Z4856 u12 12) u120 120),Z1051,Z1051⟩,⟨Z1851,(R (R Z5693 u36 36) u114 114),Z1851,Z1851⟩,⟨(R (R Z2766 u118 118) u125 125),Z6925,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z440,Z4223,Z440,Z440⟩,⟨(R u84 Z1213 84),(R Z5033 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1996 7),(R Z5855 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3202 126),Z7337,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z641,(R Z4400 u114 114),Z641,Z641⟩,⟨(R u84 Z1434 84),(R Z5346 u114 114),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2254 44),Z6262,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,(R Z4721 u120 120),Z935,Z935⟩,⟨(R u65 Z1689 65),(R Z5548 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u54 Z2567 54),Z6678,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4019 u12 12),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R Z4896 u12 12),Z1079,Z1079⟩,⟨Z1894,(R Z5729 u120 120),Z1894,Z1894⟩,⟨Z2828,Z6980,Z2828,Z2828⟩⟩,⟨⟨Z480,Z4264,Z480,Z480⟩,⟨(R u121 Z1277 121),(R Z5205 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2054,Z5994,Z2054,Z2054⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7451 u28 28) u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z683,(R Z4447 u114 114),Z683,Z683⟩,⟨Z1484,(R Z5379 u120 120),Z1484,Z1484⟩,⟨Z2334,(R Z6338 u80 80),Z2334,Z2334⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3760,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z1000 84),(R Z4777 u12 12),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1739,(R Z5590 u36 36),Z1739,Z1739⟩,⟨Z2645,(R Z6788 u80 80),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z335 7),Z4067,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u118 118),(R Z4954 u36 36),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1923,(R Z5768 u114 114),Z1923,Z1923⟩,⟨Z2885,Z7062,Z2885,Z2885⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4303 u120 120),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1339,(R Z5274 u120 120),Z1339,Z1339⟩,⟨Z2083,Z6066,Z2083,Z2083⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),(R Z4532 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1544 126),Z5421,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2393 126),Z6414,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z723 7),Z4548,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,(R Z5444 u36 36),Z1554,Z1554⟩,⟨(R Z2423 u43 43),Z6438,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u84 Z183 84),Z3784,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1005 84),(R Z4786 u12 12),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1753,Z5606,Z1753,Z1753⟩,⟨Z2655,(R Z6819 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),(R Z4076 u36 36),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1139 7),(R Z4963 u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,(R (R Z5776 u114 114) u120 120),Z1931,Z1931⟩,⟨Z2897,(R Z7077 u80 80),Z2897,Z2897⟩⟩,⟨⟨(R u107 Z526 107),Z4319,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1361,(R Z5295 u120 120),Z1361,Z1361⟩,⟨(R u121 Z2117 121),Z6094,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R Z7596 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3616,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,Z4636,Z811,Z811⟩,⟨Z1590,(R Z5488 u114 114),Z1590,Z1590⟩,⟨(R u127 Z2441 127),(R Z6538 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨Z268,Z3859,Z268,Z268⟩,⟨(R u84 Z1021 84),(R Z4836 u12 12),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1794,(R (R Z5657 u36 36) u114 114),Z1794,Z1794⟩,⟨(R u84 Z2712 84),Z6898,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4192,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z4996 u36 36) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1975 u118 118),(R Z5835 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7297 u28 28) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z603,Z4371,Z603,Z603⟩,⟨Z1421,(R Z5328 u36 36),Z1421,Z1421⟩,⟨Z2187,Z6190,Z2187,Z2187⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R Z4686 u114 114),Z882,Z882⟩,⟨(R Z1653 u80 80),(R Z5522 u36 36),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2505 u80 80) u108 108),Z6618,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩⟩,⟨⟨Z298,(R Z3987 u12 12),Z298,Z298⟩,⟨Z1060,(R (R Z4865 u12 12) u120 120),Z1060,Z1060⟩,⟨Z1863,(R (R Z5699 u36 36) u120 120),Z1863,Z1863⟩,⟨(R u62 (R u54 Z2774 54) 62),(R Z6937 u80 80),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4232 u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1232 u120 120),(R Z5043 u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2013 71),(R Z5869 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7356 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z650,Z4416,Z650,Z650⟩,⟨Z1439,(R Z5355 u36 36),Z1439,Z1439⟩,⟨Z2295,Z6286,Z2295,Z2295⟩,Z3455⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨(R u84 Z944 84),(R Z4737 u12 12),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1700 65),Z5568,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2584 u58 58),Z6713,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4028 u12 12) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1089 54),(R Z4931 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1900,(R Z5738 u114 114),Z1900,Z1900⟩,⟨(R Z2849 u63 63),(R Z6995 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z485,Z4275,Z485,Z485⟩,⟨Z1296,(R Z5241 u114 114),Z1296,Z1296⟩,⟨Z2061,Z6018,Z2061,Z2061⟩,⟨Z3317,(R Z7502 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z696,(R Z4473 u36 36),Z696,Z696⟩,⟨(R Z1496 u125 125),(R Z5397 u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2345 u125 125),(R Z6362 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z746 71),(R Z4566 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1559,(R (R Z5451 u36 36) u120 120),Z1559,Z1559⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6454 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨Z189,Z3818,Z189,Z189⟩,⟨(R u84 Z1009 84),(R Z4792 u12 12),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1761 u114 114),(R Z5626 u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2663 u123 123),Z6885,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z344 7),Z4084,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1146 7),Z4969,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u54 Z1940 54),(R Z5783 u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z2946 57),Z7158,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z540,Z4328,Z540,Z540⟩,⟨Z1368,(R Z5304 u120 120),Z1368,Z1368⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6118,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3376,(R Z7650 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z840 65),(R Z4651 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u127 Z1595 127),(R Z5494 u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2454,(R Z6558 u28 28),Z2454,Z2454⟩⟩,⟨⟨Z284,Z3864,Z284,Z284⟩,⟨Z1028,(R (R (R Z4843 u12 12) u36 36) u114 114),Z1028,Z1028⟩,⟨(R u107 Z1805 107),(R (R Z5669 u36 36) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u54 Z2729 54),Z6905,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u65 Z422 65),Z4200,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1197,(R Z5009 u120 120),Z1197,Z1197⟩,⟨(R u7 Z1984 7),(R Z5841 u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7314,Z3071,Z3071⟩⟩,⟨⟨Z621,Z4380,Z621,Z621⟩,⟨Z1426,(R Z5334 u114 114),Z1426,Z1426⟩,⟨(R u107 Z2230 107),Z6226,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R Z4699 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1657 u80 80),(R Z5530 u36 36),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2544 121),Z6634,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z3997 u12 12),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R (R Z4886 u12 12) u120 120),Z1070,Z1070⟩,⟨(R Z1868 u108 108),Z5709,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6953,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z470,Z4248,Z470,Z470⟩,⟨(R u57 Z1248 57),Z5049,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2021 71),Z5966,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 Z3257 127),(R (R Z7413 u28 28) u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z654,Z4431,Z654,Z654⟩,⟨Z1461,(R Z5361 u36 36),Z1461,Z1461⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6306 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3741,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),(R Z4744 u12 12),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1706,(R Z5573 u114 114),Z1706,Z1706⟩,⟨Z2620,Z6748,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z326 71),(R Z4044 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,Z4941,Z1108,Z1108⟩,⟨Z1908,(R Z5744 u120 120),Z1908,Z1908⟩,⟨Z2863,Z7026,Z2863,Z2863⟩⟩,⟨⟨Z489,Z4288,Z489,Z489⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5252 u36 36) u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2074,Z6038,Z2074,Z2074⟩,⟨Z3322,(R Z7522 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4490 u36 36) u114 114),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u126 Z1530 126),(R Z5404 u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2380 126),Z6378,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3596,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z761,Z4575,Z761,Z761⟩,⟨(R Z1578 u63 63),Z5462,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u107 Z2432 107),Z6498,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3824,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z4801 u12 12) u36 36),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1765,(R Z5638 u114 114),Z1765,Z1765⟩,⟨Z2667,Z6889,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z366 71),(R Z4099 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1161 71),Z4977,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1955,Z5818,Z1955,Z1955⟩,⟨(R u121 Z2952 121),Z7179,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z586,Z4344,Z586,Z586⟩,⟨Z1375,(R Z5310 u120 120),Z1375,Z1375⟩,⟨(R u44 Z2138 44),Z6134,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3384,(R Z7742 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4668,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1606,(R Z5500 u120 120),Z1606,Z1606⟩,⟨(R u44 Z2472 44),Z6574,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨Z1046,(R Z4852 u12 12),Z1046,Z1046⟩,⟨Z1847,(R (R Z5684 u36 36) u120 120),Z1847,Z1847⟩,⟨Z2758,Z6920,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z430 65),Z4212,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1208 u20 20),Z5017,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1992 7),(R Z5850 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3121 u108 108) u123 123),(R Z7333 u28 28),(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨Z631,Z4392,Z631,Z631⟩,⟨(R u84 Z1431 84),Z5341,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6250,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z907,(R Z4711 u120 120),Z907,Z907⟩,⟨(R u1 Z1666 1),Z5540,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2551 121),Z6654,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4010 u12 12),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1075,(R (R (R Z4891 u12 12) u114 114) u120 120),Z1075,Z1075⟩,⟨Z1873,(R Z5726 u114 114),Z1873,Z1873⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6965,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z477,Z4260,Z477,Z477⟩,⟨(R u121 Z1271 121),Z5195,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2044,Z5982,Z2044,Z2044⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R Z7446 u28 28) u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4441,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5371,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2325,(R Z6322 u80 80),Z2325,Z2325⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),(R Z4749 u12 12),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1735 u36 36),(R Z5581 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2635,(R Z6769 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z332 71),Z4060,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),(R Z4949 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1919,(R Z5762 u114 114),Z1919,Z1919⟩,⟨(R u127 Z2869 127),Z7057,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z493,Z4296,Z493,Z493⟩,⟨Z1336,Z5266,Z1336,Z1336⟩,⟨(R Z2080 u120 120),Z6054,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3333,Z7587,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z707 7),Z4515,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),Z5410,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2388 126),Z6398,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3612,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z779 u12 12),Z4624,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1584,Z5471,Z1584,Z1584⟩,⟨(R u127 Z2437 127),Z6514,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3835,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),(R Z4816 u12 12),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5644 u120 120),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6893,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨Z387,Z4108,Z387,Z387⟩,⟨(R u71 Z1169 71),(R Z4988 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1968,(R (R Z5825 u114 114) u120 120),Z1968,Z1968⟩,⟨(R u121 Z2963 121),(R Z7217 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),Z4355,(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R Z1390 u123 123),Z5320,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2180,Z6162,Z2180,Z2180⟩,⟨Z3390,(R Z7757 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3647,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),(R Z4680 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5510,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2501 u108 108),Z6598,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z294,(R Z3976 u12 12),Z294,Z294⟩,⟨Z1053,(R Z4857 u12 12),Z1053,Z1053⟩,⟨Z1854,(R (R Z5694 u36 36) u114 114),Z1854,Z1854⟩,⟨(R (R Z2767 u118 118) u125 125),Z6926,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z450,Z4224,Z450,Z450⟩,⟨(R u84 Z1219 84),(R Z5036 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1997 7),(R (R Z5857 u114 114) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3203 126),Z7338,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z644,Z4407,Z644,Z644⟩,⟨(R u84 Z1435 84),Z5347,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 (R (R (R Z2264 u12 12) u36 36) u43 43) 44),Z6266,(R u44 (R (R (R Z2264 u12 12) u36 36) u43 43) 44),(R u44 (R (R (R Z2264 u12 12) u36 36) u43 43) 44)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R Z4722 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1692 65),Z5549,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2572 54),Z6682,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4020 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u54 Z1080 54),(R (R Z4898 u12 12) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1895,Z5730,Z1895,Z1895⟩,⟨Z2832,Z6981,Z2832,Z2832⟩⟩,⟨⟨Z481,(R Z4268 u36 36),Z481,Z481⟩,⟨(R u121 Z1279 121),Z5206,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2055 u36 36),Z5998,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7463 u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z684,Z4455,Z684,Z684⟩,⟨Z1485,Z5390,Z1485,Z1485⟩,⟨Z2336,(R Z6342 u80 80),Z2336,Z2336⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3762,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1001 84),(R (R Z4778 u12 12) u114 114),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1740,(R (R Z5592 u36 36) u114 114),Z1740,Z1740⟩,⟨Z2646,Z6794,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z336 7),Z4068,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z4955,Z1129,Z1129⟩,⟨Z1924,(R Z5771 u120 120),Z1924,Z1924⟩,⟨Z2888,(R Z7070 u80 80),Z2888,Z2888⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4304 u120 120),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1340,Z5275,Z1340,Z1340⟩,⟨(R u57 Z2089 57),Z6070,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),Z4540,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1545 126),(R Z5425 u114 114),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2394 126),Z6418,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z725 7),Z4559,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1555,(R Z5446 u36 36),Z1555,Z1555⟩,⟨(R (R Z2424 u43 43) u63 63),Z6442,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩⟩,⟨⟨Z185,Z3795,Z185,Z185⟩,⟨(R u84 Z1006 84),(R (R Z4787 u12 12) u36 36),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1756,(R Z5611 u114 114),Z1756,Z1756⟩,⟨Z2658,(R Z6846 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z341 7),Z4079,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1141 7),Z4966,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1934 54),(R Z5777 u114 114),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u57 Z2940 57),(R Z7079 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4320,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1363 u28 28),(R Z5299 u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),Z6098,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,(R Z7633 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3618,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z814 1),(R Z4640 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1591,Z5489,Z1591,Z1591⟩,⟨(R u127 Z2443 127),(R Z6542 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z269,Z3860,Z269,Z269⟩,⟨(R u84 Z1022 84),(R (R Z4839 u12 12) u36 36),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u107 Z1796 107),(R (R Z5660 u36 36) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6899,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4195,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R (R Z4999 u36 36) u120 120),Z1182,Z1182⟩,⟨(R Z1976 u118 118),(R Z5838 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3020 57),(R Z7298 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z605,Z4372,Z605,Z605⟩,⟨(R u84 Z1422 84),Z5329,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2188 u108 108),(R Z6194 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3670,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z885 u20 20),(R Z4687 u114 114),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1654,(R Z5525 u36 36),Z1654,Z1654⟩,⟨(R (R Z2506 u80 80) u108 108),Z6622,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩⟩,⟨⟨(R u7 Z302 7),(R Z3988 u12 12),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1062,(R Z4866 u12 12),Z1062,Z1062⟩,⟨(R Z1865 u108 108),(R Z5700 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6940 u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z464 u12 12),Z4240,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1235,(R (R Z5044 u114 114) u120 120),Z1235,Z1235⟩,⟨(R u71 Z2016 71),Z5954,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3245 127),(R Z7360 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z651,(R Z4421 u36 36),Z651,Z651⟩,⟨(R u84 Z1440 84),(R Z5356 u36 36),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2310,Z6290,Z2310,Z2310⟩,Z3456⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z4739 u12 12) u36 36),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1701 65),(R Z5569 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6717,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4038 u12 12) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,(R Z4934 u120 120),Z1103,Z1103⟩,⟨Z1902,(R Z5739 u114 114),Z1902,Z1902⟩,⟨(R Z2850 u63 63),(R Z6996 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z486,Z4276,Z486,Z486⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5244 u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2067,Z6022,Z2067,Z2067⟩,⟨Z3318,Z7506,Z3318,Z3318⟩⟩,⟨⟨(R Z699 u80 80),(R Z4482 u36 36),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1497 u125 125),(R Z5400 u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2346 u125 125),Z6366,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z4567 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1565,(R Z5452 u36 36),Z1565,Z1565⟩,⟨(R u107 Z2428 107),Z6474,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z194,Z3821,Z194,Z194⟩,⟨(R u84 Z1010 84),(R (R Z4793 u12 12) u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1762 u114 114),Z5630,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R Z2664 u123 123),(R Z6886 u80 80),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z361 71),Z4091,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z4972,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1951,Z5784,Z1951,Z1951⟩,⟨(R u57 Z2947 57),Z7164,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z574,Z4332,Z574,Z574⟩,⟨Z1370,Z5305,Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z6122,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,(R Z7691 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z843 65),(R Z4662 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1597 127),(R Z5495 u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u44 Z2459 44),(R Z6562 u28 28),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z285,Z3866,Z285,Z285⟩,⟨Z1032,(R (R (R Z4846 u12 12) u36 36) u120 120),Z1032,Z1032⟩,⟨(R u107 Z1808 107),(R Z5670 u36 36),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2735,(R Z6917 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z424 65),Z4203,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),Z5010,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1986 7),(R Z5844 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7320,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4383,Z625,Z625⟩,⟨(R u84 Z1428 84),(R Z5337 u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2233 107),(R Z6234 u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z901 84),(R Z4700 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1658 u80 80),(R Z5536 u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u121 Z2547 121),Z6642,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4004 u12 12) u36 36),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,(R Z4887 u12 12),Z1072,Z1072⟩,⟨(R Z1869 u108 108),(R Z5711 u114 114),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6957,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z472,Z4255,Z472,Z472⟩,⟨(R u121 Z1265 121),(R Z5051 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2022 71),(R Z5970 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7418 u80 80),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z657,Z4432,Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),Z5365,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6310 u28 28) u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z4745 u12 12) u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1712,(R (R Z5574 u114 114) u120 120),Z1712,Z1712⟩,⟨Z2623,(R Z6749 u80 80),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z329 71),Z4055,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z4942,Z1114,Z1114⟩,⟨Z1909,Z5745,Z1909,Z1909⟩,⟨(R u127 Z2865 127),(R Z7053 u80 80),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z490,(R Z4290 u114 114),Z490,Z490⟩,⟨Z1317,(R (R Z5255 u36 36) u120 120),Z1317,Z1317⟩,⟨(R Z2077 u120 120),(R Z6042 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3323,(R Z7529 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z703,(R (R Z4492 u36 36) u114 114),Z703,Z703⟩,⟨(R u126 Z1533 126),(R (R Z5405 u114 114) u120 120),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2382 126),Z6382,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3606,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z768,(R Z4578 u120 120),Z768,Z768⟩,⟨(R Z1579 u63 63),(R Z5467 u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6502,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3825,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1014 84),(R (R Z4810 u12 12) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z5639 u114 114),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2668,Z6890,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z367 71),(R Z4100 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1163 71),(R Z4979 u36 36),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1957,Z5819,Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z7182,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4346 u114 114),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1379,Z5313,Z1379,Z1379⟩,⟨(R u44 Z2140 44),Z6138,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3385,(R Z7743 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4675 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1614,(R Z5503 u120 120),Z1614,Z1614⟩,⟨(R (R Z2478 u46 46) u64 64),Z6578,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z290,Z3898,Z290,Z290⟩,⟨Z1047,(R (R Z4853 u12 12) u114 114),Z1047,Z1047⟩,⟨Z1848,(R (R Z5687 u36 36) u114 114),Z1848,Z1848⟩,⟨Z2761,(R Z6922 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z431 65),Z4215,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R Z5018 u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1993 7),(R Z5853 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3123 u108 108),Z7334,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z632,Z4396,Z632,Z632⟩,⟨Z1432,Z5342,Z1432,Z1432⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6254 u28 28),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u114 114),(R Z4712 u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u1 Z1672 1),Z5544,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2556 u114 114),Z6666,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4011 u12 12),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,(R (R Z4892 u12 12) u114 114),Z1076,Z1076⟩,⟨Z1876,Z5727,Z1876,Z1876⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6972 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z478,Z4262,Z478,Z478⟩,⟨(R u121 Z1274 121),Z5201,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2052 u36 36),Z5986,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7447 u28 28) u80 80),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4443,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,Z5374,Z1475,Z1475⟩,⟨Z2330,(R Z6326 u80 80),Z2330,Z2330⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3756,Z141,Z141⟩,⟨(R u84 Z998 84),(R Z4768 u12 12),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1736 u36 36),Z5582,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2637,Z6773,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z333 71),Z4063,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1126 u118 118),Z4950,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1920,(R Z5765 u120 120),Z1920,Z1920⟩,⟨(R Z2874 u120 120),(R Z7058 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4301 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1337,(R Z5271 u114 114),Z1337,Z1337⟩,⟨(R Z2081 u120 120),Z6058,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),Z4523,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1541 126),(R Z5412 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2390 126),Z6406,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z780 u12 12),(R Z4627 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 Z1586 127),(R Z5482 u114 114),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u107 Z2438 107),Z6526,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3841,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1018 84),(R (R Z4820 u12 12) u114 114),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1791 u43 43),(R Z5647 u120 120),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6894,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4111 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1171 71),Z4989,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1971 u118 118),(R Z5826 u114 114),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7293 u80 80),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4358 u120 120),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1391 u123 123),(R Z5321 u114 114),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2183 u108 108),Z6166,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3412,(R Z7768 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3649,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z859,(R (R Z4682 u114 114) u120 120),Z859,Z859⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5511,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6602,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩⟩,⟨⟨Z295,(R Z3983 u12 12),Z295,Z295⟩,⟨Z1054,(R Z4861 u12 12),Z1054,Z1054⟩,⟨Z1856,(R (R (R Z5695 u36 36) u114 114) u120 120),Z1856,Z1856⟩,⟨(R (R Z2769 u118 118) u125 125),Z6931,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z457,Z4227,Z457,Z457⟩,⟨(R u84 Z1220 84),Z5038,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2007 71),(R Z5858 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3205 126),Z7340,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z646,(R Z4411 u120 120),Z646,Z646⟩,⟨Z1436,(R Z5349 u120 120),Z1436,Z1436⟩,⟨(R u44 (R (R (R Z2266 u12 12) u36 36) u43 43) 44),Z6270,(R u44 (R (R (R Z2266 u12 12) u36 36) u43 43) 44),(R u44 (R (R (R Z2266 u12 12) u36 36) u43 43) 44)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3727,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R Z4723 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5563 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u54 Z2573 54),Z6686,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4024 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R (R Z4901 u12 12) u120 120),Z1082,Z1082⟩,⟨Z1897,(R Z5732 u114 114),Z1897,Z1897⟩,⟨Z2838,Z6990,Z2838,Z2838⟩⟩,⟨⟨Z482,Z4271,Z482,Z482⟩,⟨(R u121 Z1280 121),(R Z5219 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2056 u36 36),Z6002,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z3302 126),(R Z7465 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z686,(R Z4459 u120 120),Z686,Z686⟩,⟨Z1487,(R Z5391 u114 114),Z1487,Z1487⟩,⟨Z2339,(R Z6346 u80 80),Z2339,Z2339⟩,Z3503⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3763,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1002 84),(R (R Z4781 u12 12) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1743,(R (R Z5595 u36 36) u120 120),Z1743,Z1743⟩,⟨Z2649,Z6795,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z337 7),Z4071,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),Z4956,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1925,Z5772,Z1925,Z1925⟩,⟨(R u54 Z2890 54),(R (R Z7072 u28 28) u80 80),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z522,Z4308,Z522,Z522⟩,⟨Z1341,(R Z5286 u114 114),Z1341,Z1341⟩,⟨(R u57 Z2100 57),Z6074,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,(R Z7592 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R Z4542 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1546 126),(R Z5428 u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2396,Z6422,Z2396,Z2396⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z4560,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1556,(R Z5447 u36 36),Z1556,Z1556⟩,⟨(R Z2425 u63 63),Z6446,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u84 Z186 84),Z3799,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1007 84),(R Z4789 u12 12),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1759 u114 114),(R Z5614 u120 120),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R Z2660 u123 123),(R Z6847 u28 28),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z342 7),Z4080,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1143 7),(R Z4967 u36 36),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u54 Z1936 54),(R Z5780 u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4324 u36 36),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1364 u28 28),(R (R Z5300 u114 114) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6110 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1592 127),(R Z5491 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6546 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩⟩,⟨⟨Z270,Z3861,Z270,Z270⟩,⟨Z1023,(R (R Z4841 u12 12) u36 36),Z1023,Z1023⟩,⟨Z1797,(R Z5665 u36 36),Z1797,Z1797⟩,⟨Z2719,Z6900,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),Z4196,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1184,(R Z5000 u36 36),Z1184,Z1184⟩,⟨Z1977,(R Z5839 u114 114),Z1977,Z1977⟩,⟨(R u57 Z3022 57),(R Z7301 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z609,(R Z4376 u36 36),Z609,Z609⟩,⟨Z1423,Z5330,Z1423,Z1423⟩,⟨(R u107 Z2226 107),Z6198,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z887 u20 20),(R Z4688 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z5526 u36 36) u114 114),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2507,Z6626,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z304 7),(R Z3995 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1064,(R (R Z4883 u12 12) u114 114),Z1064,Z1064⟩,⟨(R Z1866 u108 108),(R (R Z5702 u36 36) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6947,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z467,(R Z4243 u120 120),Z467,Z467⟩,⟨(R u57 Z1239 57),(R Z5045 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2018 71),Z5958,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3246 127),Z7364,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z652,(R Z4424 u36 36),Z652,Z652⟩,⟨Z1443,(R (R Z5357 u36 36) u114 114),Z1443,Z1443⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6294 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z4740 u12 12),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1703 65),Z5570,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2617,Z6719,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4039 u12 12) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨Z1903,(R (R Z5740 u114 114) u120 120),Z1903,Z1903⟩,⟨(R Z2851 u63 63),Z7016,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z487,Z4283,Z487,Z487⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5245,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2069,Z6026,Z2069,Z2069⟩,⟨Z3319,Z7510,Z3319,Z3319⟩⟩,⟨⟨(R Z700 u80 80),(R Z4484 u36 36),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1498 u125 125),Z5401,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2347 u125 125),Z6370,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3593,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R Z4568 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1574,(R Z5458 u114 114),Z1574,Z1574⟩,⟨Z2429,Z6486,Z2429,Z2429⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3822,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1011 84),(R (R Z4796 u12 12) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1763 u114 114),(R Z5632 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2665 u123 123),Z6887,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z363 71),Z4092,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1149 7),(R Z4973 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1952,(R Z5786 u120 120),Z1952,Z1952⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7173 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z575,Z4339,Z575,Z575⟩,⟨Z1372,(R Z5307 u120 120),Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z6126,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,Z7721,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4663 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1598 127),(R (R Z5496 u114 114) u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u44 Z2461 44),(R Z6566 u28 28),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨Z1038,(R (R Z4847 u12 12) u36 36),Z1038,Z1038⟩,⟨Z1814,(R Z5680 u36 36),Z1814,Z1814⟩,⟨(R Z2745 u61 61),Z6918,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4208 u36 36),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5013,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1987 7),Z5845,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3118 u108 108) u123 123),(R Z7322 u28 28),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z628,Z4384,Z628,Z628⟩,⟨(R u84 Z1429 84),Z5338,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6238,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),Z4704,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1659,Z5538,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6646,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4007 u12 12),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1073,(R (R Z4889 u12 12) u114 114),Z1073,Z1073⟩,⟨(R Z1870 u108 108),(R Z5714 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6958,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z473,Z4256,Z473,Z473⟩,⟨(R u121 Z1268 121),Z5052,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),(R (R Z7424 u28 28) u80 80),(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z663,Z4439,Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5367 u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),(R Z6314 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3752,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R Z4747 u12 12),Z958,Z958⟩,⟨Z1729,(R Z5575 u114 114),Z1729,Z1729⟩,⟨Z2630,(R Z6764 u80 80),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z330 71),Z4056,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1116,Z4945,Z1116,Z1116⟩,⟨Z1911,(R Z5747 u120 120),Z1911,Z1911⟩,⟨(R u127 Z2866 127),Z7054,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z491,(R Z4291 u114 114),Z491,Z491⟩,⟨Z1322,(R Z5262 u114 114),Z1322,Z1322⟩,⟨Z2078,Z6046,Z2078,Z2078⟩,⟨Z3326,(R Z7568 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4502 u36 36) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u126 Z1535 126),(R Z5406 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2384 126),Z6390,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3609,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,(R Z4580 u120 120),Z773,Z773⟩,⟨Z1580,Z5468,Z1580,Z1580⟩,⟨(R u107 Z2434 107),Z6506,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3830,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1015 84),(R (R Z4814 u12 12) u36 36),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1788 u36 36),(R (R Z5640 u114 114) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2671,(R Z6891 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z370 71),Z4104,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1165 71),Z4984,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1963,(R Z5820 u120 120),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7186,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4347 u114 114),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1384,Z5314,Z1384,Z1384⟩,⟨(R u44 Z2151 44),Z6142,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3386,(R Z7753 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z4676 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5506 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2482,Z6582,Z2482,Z2482⟩⟩,⟨⟨Z292,Z3918,Z292,Z292⟩,⟨Z1049,(R Z4854 u12 12),Z1049,Z1049⟩,⟨Z1850,(R (R Z5690 u36 36) u120 120),Z1850,Z1850⟩,⟨Z2764,Z6923,Z2764,Z2764⟩⟩,⟨⟨Z436,Z4216,Z436,Z436⟩,⟨Z1210,Z5019,Z1210,Z1210⟩,⟨(R u7 Z1995 7),(R (R Z5854 u114 114) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3200 126),Z7335,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z635,(R Z4399 u114 114),Z635,Z635⟩,⟨Z1433,Z5345,Z1433,Z1433⟩,⟨(R (R u107 Z2241 107) u123 123),Z6258,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z4716,Z917,Z917⟩,⟨(R u1 Z1674 1),(R Z5545 u114 114),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2561 54),Z6670,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4012 u12 12),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R (R Z4895 u12 12) u120 120),Z1077,Z1077⟩,⟨Z1893,Z5728,Z1893,Z1893⟩,⟨Z2825,Z6976,Z2825,Z2825⟩⟩,⟨⟨Z479,Z4263,Z479,Z479⟩,⟨(R u121 Z1276 121),(R Z5202 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u36 36),(R Z5990 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7450 u28 28) u80 80),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4444,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1481,(R Z5376 u114 114),Z1481,Z1481⟩,⟨Z2332,(R Z6330 u80 80),Z2332,Z2332⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3757,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z999 84),(R Z4774 u12 12),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1738 u36 36),(R Z5584 u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2642,(R (R Z6783 u28 28) u80 80),Z2642,Z2642⟩⟩,⟨⟨Z334,Z4064,Z334,Z334⟩,⟨(R Z1127 u118 118),Z4952,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1921,Z5766,Z1921,Z1921⟩,⟨Z2884,Z7059,Z2884,Z2884⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4302 u120 120),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1338,Z5273,Z1338,Z1338⟩,⟨(R Z2082 u120 120),(R Z6062 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),(R Z4530 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1542 126),(R Z5415 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2391 126),(R Z6410 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z782,Z4630,Z782,Z782⟩,⟨(R u127 Z1588 127),Z5483,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6530,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨(R u84 Z1019 84),(R Z4824 u12 12),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1792,(R Z5650 u120 120),Z1792,Z1792⟩,⟨(R u84 Z2701 84),Z6895,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z392 1),Z4116,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1172 71),(R Z4992 u36 36),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1973 u118 118),(R Z5829 u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7295 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,(R Z4360 u120 120),Z599,Z599⟩,⟨(R Z1392 u123 123),(R Z5324 u120 120),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R Z2185 u108 108),(R Z6174 u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3413,Z7785,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3651,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z864,(R (R Z4683 u114 114) u120 120),Z864,Z864⟩,⟨Z1633,(R Z5515 u114 114),Z1633,Z1633⟩,⟨(R (R Z2503 u80 80) u108 108),Z6606,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩⟩,⟨⟨Z296,(R Z3984 u12 12),Z296,Z296⟩,⟨Z1056,(R (R Z4862 u12 12) u114 114),Z1056,Z1056⟩,⟨Z1857,(R (R Z5696 u36 36) u114 114),Z1857,Z1857⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6934 u80 80),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4228,Z459,Z459⟩,⟨Z1222,(R Z5039 u120 120),Z1222,Z1222⟩,⟨(R u71 Z2010 71),(R (R Z5860 u114 114) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3206 126),Z7347,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z647,(R Z4412 u120 120),Z647,Z647⟩,⟨(R u84 Z1437 84),Z5350,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 (R (R (R Z2267 u12 12) u36 36) u43 43) 44),Z6274,(R u44 (R (R (R Z2267 u12 12) u36 36) u43 43) 44),(R u44 (R (R (R Z2267 u12 12) u36 36) u43 43) 44)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R Z4724 u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1695 65),Z5564,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2576,Z6702,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4026 u12 12) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u54 Z1086 54),Z4921,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1898,(R Z5735 u120 120),Z1898,Z1898⟩,⟨(R Z2847 u63 63),(R Z6992 u28 28),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z483,Z4272,Z483,Z483⟩,⟨Z1282,(R Z5229 u114 114),Z1282,Z1282⟩,⟨Z2057,Z6006,Z2057,Z2057⟩,⟨(R u126 Z3303 126),(R Z7477 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z687,(R Z4460 u120 120),Z687,Z687⟩,⟨Z1490,(R Z5394 u120 120),Z1490,Z1490⟩,⟨(R Z2342 u125 125),Z6354,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3764,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1003 84),(R Z4782 u12 12),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1749,(R Z5602 u114 114),Z1749,Z1749⟩,⟨Z2651,(R Z6808 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),Z4072,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),Z4959,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u54 Z1927 54),(R Z5774 u114 114),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u54 Z2891 54),(R Z7073 u80 80),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u107 Z523 107),Z4315,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1358,(R Z5289 u120 120),Z1358,Z1358⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6078,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3355,(R Z7594 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R Z4543 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1547,Z5429,Z1547,Z1547⟩,⟨Z2401,Z6426,Z2401,Z2401⟩,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38979 ok38979)
